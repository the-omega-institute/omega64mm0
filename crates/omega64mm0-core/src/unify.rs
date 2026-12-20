//! Ordered MM0 applications and prefix unification. All storage is caller-owned.
use crate::conversion::{arity, App, Entry, VAR};
#[cfg(verus_keep_ghost)]
use crate::reader::{canonical, operand, width};
use crate::reader::{Cursor, CODE};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const LIMIT: &str = "resource limit: MM0 proof work";
pub const MATCH: &str = "MMB expression mismatch";
pub const CAP: usize = 262144;
type Check<T> = Result<T, &'static str>;

#[cfg(verus_keep_ghost)]
verus! {
pub proof fn slot_limit()
    ensures CAP==262144,
{}

// Ref is the only dispatch that may report an expired local index.
pub(crate) proof fn distinct_errors()
    ensures CODE!="MMB stale reference", crate::reader::BOUNDS!="MMB stale reference",
        LIMIT!="MMB stale reference", MATCH!="MMB stale reference",
{
    crate::reader::encoding_errors();
}

pub open spec fn ordered(a: Seq<App>, stack: Seq<Entry>, base: int, args: Seq<usize>, n: int) -> bool {
    forall |j:int| 0<=j<n ==> {
        let e = #[trigger] args[j];
        &&& stack[base+j] == Entry::Expr(e)
        &&& e < a.len()
        &&& a[e as int].id != 2
    }
}
}

// The stack remains immutable until the entire suffix is accepted.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
        r.is_ok() ==> term < prior && final(args)@.len() == (
            if term < 2 {0int} else if term == 2 || 25<=term<89 {64int}
            else if 113<=term<129 {4int} else {2int})
        && r.unwrap() + final(args)@.len() == stack@.len()
        && ordered(arena@,stack@,r.unwrap() as int,final(args)@,final(args)@.len() as int),
))]
pub fn arguments(
    arena: &[App],
    stack: &[Entry],
    term: usize,
    prior: usize,
    args: &mut [usize],
) -> Check<usize> {
    #[cfg(verus_keep_ghost)]
    proof! {distinct_errors();}
    let n = arity(term, prior).ok_or("MMB forward reference")?;
    if args.len() != n {
        return Err(CODE);
    }
    if stack.len() < n {
        return Err("MMB stack underflow");
    }
    let base = stack.len() - n;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=n, args.len()==n, base+n==stack.len(),
            ordered(arena@,stack@,base as int,args@,j as int),
        decreases n-j,
    ))]
    while j < n {
        let Entry::Expr(e) = stack[base + j] else {
            return Err("expected expression");
        };
        if e >= arena.len() || arena[e].id == 2 {
            return Err("expected bit");
        }
        args[j] = e;
        j += 1;
    }
    Ok(base)
}

// The heap grows from the left. The pending queue starts at first and
// grows towards the heap. Bytes between both ends are never inspected.
#[derive(Clone, Copy)]
struct Ends {
    heap: usize,
    first: usize,
    hyp: Option<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
// Count command tags in the consumed prefix, including the terminator.
// A multi-byte operand belongs to the same command as its tag.
pub open spec fn commands(b: Seq<u8>, used: int) -> int
    decreases used,
{
    if used<=0 || b.len()==0 {0} else {
        let n=1+width(b[0]);
        if used<n {0} else if used==n {1}
        else {1+commands(b.skip(n),used-n)}
    }
}

pub open spec fn boundary(b:Seq<u8>,used:int)->bool
    decreases used,
{
    used==0 || (0<used<=b.len() && canonical(b) && 1+width(b[0])<=used
        && boundary(b.skip(1+width(b[0])),used-1-width(b[0])))
}

proof fn next_boundary(b:Seq<u8>,used:int)
    requires 0<=used<=b.len(),boundary(b,used),canonical(b.skip(used)),
    ensures {
        let end=used+1+width(b[used]);
        &&& used<end<=b.len()
        &&& boundary(b,end)
        &&& commands(b,end)==commands(b,used)+1
    },
    decreases used,
{
    assert(b.skip(used)[0]==b[used]);
    let end=used+1+width(b[used]);
    if used==0 {
        assert(ext_equal(b.skip(0),b));
        assert(boundary(b.skip(end),0));
        assert(boundary(b,end));
        assert(commands(b,end)==1);
    } else {
        let n=1+width(b[0]);
        assert(ext_equal(b.skip(n).skip(used-n),b.skip(used)));
        next_boundary(b.skip(n),used-n);
        assert(b.skip(n)[used-n]==b[used]);
        assert(boundary(b.skip(n),end-n));
        assert(boundary(b,end));
        if n==used {assert(commands(b.skip(n),0)==0);}
        assert(commands(b,used)==1+commands(b.skip(n),used-n));
        assert(commands(b,end)==1+commands(b.skip(n),end-n));
        assert(commands(b,end)==commands(b,used)+1);
    }
}

// A failed read leaves the cursor unchanged. A failed dispatch has read
// the whole canonical record, even if the error is a work-space limit.
pub open spec fn step_error(b:Seq<u8>,err:&str)->bool {
    if canonical(b) {err==LIMIT || err==MATCH || err==CODE}
    else {err==if b.len()==0 || b.len()<1+width(b[0]) {crate::reader::BOUNDS} else {CODE}}
}

pub open spec fn failure_at(b:Seq<u8>,before:int,after:int,err:&str,used:int)->bool {
    let rest=b.skip(used);
    &&& 0<=used<=b.len()
    &&& boundary(b,used)
    &&& if before-after==commands(b,used) {
        err==LIMIT && (after==0 || (used==0 && before==after))
    } else {
        &&& before-after==commands(b,used)+1
        &&& step_error(rest,err)
        &&& canonical(rest) ==> {
            let end=used+1+width(b[used]);
            &&& used<end<=b.len()
            &&& boundary(b,end)
            &&& before-after==commands(b,end)
        }
    }
}

pub open spec fn failed_charge(b:Seq<u8>,before:int,after:int,err:&str)->bool {
    exists |used:int| #[trigger] failure_at(b,before,after,err,used)
}

pub(crate) proof fn at_most_bytes(b:Seq<u8>,used:int)
    requires 0<=used<=b.len(),
    ensures commands(b,used)<=used,
    decreases used,
{
    if used>0 {
        let n=1+width(b[0]);
        if used>n {at_most_bytes(b.skip(n),used-n);}
    }
}

pub(crate) proof fn nonnegative(b:Seq<u8>,used:int)
    ensures commands(b,used)>=0,
    decreases used,
{
    if used>0 && b.len()>0 {
        let n=1+width(b[0]);
        if used>n {nonnegative(b.skip(n),used-n);}
    }
}

// A declarative relation on the input prefix. A reference names a particular
// allocation, not merely a term with an equal value.
pub open spec fn accepts(a: Seq<App>, b: Seq<u8>, heap: Seq<usize>,
    todo: Seq<usize>, hyp: Option<usize>, used: int) -> bool
    decreases b.len(),
{
    if !canonical(b) {false} else {
        let op = b[0] % 64;
        let x = operand(b);
        let n = 1 + width(b[0]);
        let rest = b.skip(n);
        if op == 0 {
            x==0 && todo.len()==0 && hyp.is_none() && used==n
        } else if op==0x36 {
            x==0 && todo.len()==0 && hyp.is_some()
                && accepts(a,rest,heap,seq![hyp.unwrap()],None,used-n)
        } else if todo.len()==0 || todo[0]>=a.len() {
            false
        } else {
            let e=todo[0];
            let node=a[e as int];
            if op==0x32 {
                0<=x<heap.len() && heap[x]==e
                    && accepts(a,rest,heap,todo.skip(1),hyp,used-n)
            } else {
                (op==0x30 || op==0x31) && node.id==x && node.id!=VAR
                    && accepts(a,rest,if op==0x31 {heap.push(e)} else {heap},
                        node.args@ + todo.skip(1),hyp,used-n)
            }
        }
    }
}

// Append-only data past the terminator cannot change a match or its cost.
pub(crate) proof fn prefix(a:Seq<App>,b:Seq<u8>,c:Seq<u8>,heap:Seq<usize>,
    todo:Seq<usize>,hyp:Option<usize>,used:int)
    requires accepts(a,b,heap,todo,hyp,used),
    ensures canonical(b),1+width(b[0])<=used<=b.len(),
        used<=c.len() && b.take(used)==c.take(used) ==>
            accepts(a,c,heap,todo,hyp,used) && commands(b,used)==commands(c,used),
    decreases b.len(),
{
    let op=b[0]%64;
    let n=1+width(b[0]);
    if op!=0 {
        let e=todo[0];
        let next=if op==0x36 {seq![hyp.unwrap()]} else if op==0x32 {todo.skip(1)}
            else {a[e as int].args@ + todo.skip(1)};
        let entries=if op==0x31 {heap.push(e)} else {heap};
        let pending_hyp=if op==0x36 {None} else {hyp};
        prefix(a,b.skip(n),c.skip(n),entries,next,pending_hyp,used-n);
        assert(n<used);
        if used<=c.len() && b.take(used)==c.take(used) {
            crate::reader::command_prefix(b,c,used);
            assert(accepts(a,c.skip(n),entries,next,pending_hyp,used-n));
        }
    } else if used<=c.len() && b.take(used)==c.take(used) {
        crate::reader::command_prefix(b,c,used);
    }
}

spec fn pending(a: Seq<App>, b: Seq<u8>, work: Seq<usize>, s: Ends, used: int) -> bool {
    accepts(a,b,work.take(s.heap as int),work.skip(s.first as int),s.hyp,used)
}
}

// Replace the next goal by the children in their original order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires heap <= next <= old(work).len(),
    ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
        r.is_err() ==> r.unwrap_err()==LIMIT,
        r.is_ok() ==> heap <= r.unwrap() <= final(work).len()
        && final(work).len() == old(work).len()
        && final(work)@.take(heap as int) == old(work)@.take(heap as int)
        && final(work)@.skip(r.unwrap() as int) == args@ + old(work)@.skip(next as int),
))]
pub(crate) fn prepend(
    work: &mut [usize],
    heap: usize,
    next: usize,
    args: &[usize],
) -> Check<usize> {
    if next - heap < args.len() {
        return Err(LIMIT);
    }
    let first = next - args.len();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant heap <= first, first + args.len() == next, next <= work.len(),
            j <= args.len(), work.len()==old(work).len(),
            work@.take(heap as int) == old(work)@.take(heap as int),
            work@.skip(next as int) == old(work)@.skip(next as int),
            forall |i:int| 0<=i<j ==> #[trigger] work@[first+i] == args@[i],
        decreases args.len()-j,
    ))]
    while j < args.len() {
        work[first + j] = args[j];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(work@.take(heap as int),old(work)@.take(heap as int)));
            assert(ext_equal(work@.skip(next as int),old(work)@.skip(next as int)));
        }
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let tail=old(work)@.skip(next as int);
        let result=work@.skip(first as int);
        assert forall |k:int| 0<=k<result.len() implies
            #[trigger] result[k] == (args@ + tail)[k] by {
            assert(result[k] == work@[first+k]);
            if k < args.len() {
                assert(work@[first+k] == args@[k]);
            } else {
                assert(work@.skip(next as int)[k-args.len()] == work@[first+k]);
            }
        }
        assert(ext_equal(work@.skip(first as int),args@ + old(work)@.skip(next as int)));
    }
    Ok(first)
}

// A step discharges the current prefix if the residual problem is solved.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.heap <= s.first <= old(work).len(),
    ensures r!=Err::<Option<Ends>,&'static str>("MMB stale reference"),
        match r { Err(err) => step_error(old(input).0@,err), Ok(_) => true },
        r.is_err() ==> final(input).0@==if canonical(old(input).0@) {
            old(input).0@.skip(1+width(old(input).0@[0]))
        } else {old(input).0@},
        r.is_ok() ==> {
        let b=old(input).0@;
        let n=b.len()-final(input).0@.len();
        &&& canonical(b) && n==1+width(b[0]) && b.len()>0 && n>0
        &&& final(input).0@==b.skip(n)
        &&& match r.unwrap() {
            None => pending(arena@,b,old(work)@,s,n),
            Some(t) => t.heap <= t.first <= final(work).len()
                && forall |k:int| #[trigger] pending(arena@,final(input).0@,final(work)@,t,k)
                    ==> pending(arena@,b,old(work)@,s,k+n)
        }
    },
))]
fn step(arena: &[App], input: &mut Cursor, work: &mut [usize], s: Ends) -> Check<Option<Ends>> {
    #[cfg(verus_keep_ghost)]
    proof! {distinct_errors();}
    let (op, x) = input.command()?;
    match (op, x) {
        (0, 0) if s.first == work.len() && s.hyp.is_none() => Ok(None),
        (0x36, 0) if s.first == work.len() => {
            let e = s.hyp.ok_or(MATCH)?;
            if s.first == s.heap {
                return Err(LIMIT);
            }
            let first = s.first - 1;
            work[first] = e;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(old(work)@.skip(s.first as int),Seq::<usize>::empty()));
                assert(ext_equal(work@.skip(first as int),seq![e]));
                assert(ext_equal(work@.take(s.heap as int),old(work)@.take(s.heap as int)));
            }
            Ok(Some(Ends {
                heap: s.heap,
                first,
                hyp: None,
            }))
        }
        (0x30 | 0x31 | 0x32, _) => {
            if s.first == work.len() {
                return Err(MATCH);
            }
            let e = work[s.first];
            if e >= arena.len() {
                return Err(MATCH);
            }
            let next = s.first + 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(work@.skip(next as int),old(work)@.skip(s.first as int).skip(1)));
            }
            if op == 0x32 {
                if x >= s.heap || work[x] != e {
                    return Err(MATCH);
                }
                return Ok(Some(Ends {
                    heap: s.heap,
                    first: next,
                    hyp: s.hyp,
                }));
            }
            let node = &arena[e];
            if node.id != x || node.id == VAR {
                return Err(MATCH);
            }
            let mut heap = s.heap;
            if op == 0x31 {
                work[heap] = e;
                heap += 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(work@.take(heap as int),old(work)@.take(s.heap as int).push(e)));
                    assert(ext_equal(work@.skip(next as int),old(work)@.skip(next as int)));
                }
            }
            let first = prepend(work, heap, next, &node.args)?;
            Ok(Some(Ends {
                heap,
                first,
                hyp: s.hyp,
            }))
        }
        _ => Err(CODE),
    }
}

// Only the two live ranges are visible across steps. Every call starts
// with exactly the supplied parameters and one pending allocation.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
        r.is_err() ==> failed_charge(input.0@,*old(fuel) as int,*final(fuel) as int,r.unwrap_err()),
        *final(fuel) <= *old(fuel),
        *old(fuel)<=*final(fuel)+commands(input.0@,input.0.len() as int)+1,
        r.is_ok() ==> *final(fuel)+commands(input.0@,r.unwrap() as int)==*old(fuel),
        r.is_ok() ==> 0 < r.unwrap() <= input.0@.len()
            && *final(fuel) < *old(fuel)
            && accepts(arena@,input.0@,params@,seq![root],hyp,r.unwrap() as int),
))]
pub fn unify(
    arena: &[App],
    input: Cursor,
    params: &[usize],
    root: usize,
    hyp: Option<usize>,
    fuel: &mut usize,
    work: &mut [usize],
) -> Check<usize> {
    #[cfg(verus_keep_ghost)]
    proof! {nonnegative(input.0@,input.0.len() as int);}
    if work.len() > CAP || params.len() >= work.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(failure_at(input.0@,*old(fuel) as int,*fuel as int,LIMIT,0));}
        return Err(LIMIT);
    }
    let first = work.len() - 1;
    work[first] = root;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=params.len(), params.len()<=first, first+1==work.len(),
            work@[first as int]==root,
            forall |j:int| 0<=j<i ==> #[trigger] work@[j]==params@[j],
        decreases params.len()-i,
    ))]
    while i < params.len() {
        work[i] = params[i];
        i += 1;
    }
    let mut s = Ends {
        heap: params.len(),
        first,
        hyp,
    };
    let mut u = input;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(work@.take(params.len() as int),params@));
        assert(ext_equal(work@.skip(first as int),seq![root]));
        assert(ext_equal(input.0@.skip(0),input.0@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s.heap<=s.first<=work.len(),
            u.0@==input.0@.skip(input.0.len()-u.0.len()),
            boundary(input.0@,input.0.len()-u.0.len()),
            *old(fuel)==*fuel+commands(input.0@,input.0.len()-u.0.len()),
            *old(fuel)+commands(u.0@,u.0.len() as int)
                ==*fuel+commands(input.0@,input.0.len() as int),
            u.0.len()<=input.0.len(), *fuel<=*old(fuel),
            forall |k:int| 0<k<=u.0.len() ==>
                *old(fuel)+ (#[trigger] commands(u.0@,k)) ==
                *fuel+commands(input.0@,k+input.0.len()-u.0.len()),
            forall |k:int| #[trigger] pending(arena@,u.0@,work@,s,k)
                ==> accepts(arena@,input.0@,params@,seq![root],hyp,k+input.0.len()-u.0.len()),
        decreases *fuel,
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {nonnegative(u.0@,u.0.len() as int);}
        if *fuel == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(failure_at(input.0@,*old(fuel) as int,*fuel as int,LIMIT,input.0.len()-u.0.len()));
            }
            return Err(LIMIT);
        }
        *fuel -= 1;
        #[cfg(verus_keep_ghost)]
        let previous = u;
        #[cfg(verus_keep_ghost)]
        proof! {
            let b=input.0@;
            let k=b.len()-u.0.len();
            if canonical(u.0@) {next_boundary(b,k);}
            assert forall |err:&str| #[trigger] step_error(u.0@,err)
                implies failed_charge(b,*old(fuel) as int,*fuel as int,err) by {
                assert(failure_at(b,*old(fuel) as int,*fuel as int,err,k));
            }
        }
        match step(arena, &mut u, work, s)? {
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(commands(previous.0@,previous.0.len()-u.0.len())==1);
                }
                return Ok(input.0.len() - u.0.len());
            }
            Some(t) => s = t,
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let k=input.0.len()-previous.0.len();
            assert(previous.0@[0]==input.0@[k]);
            assert(ext_equal(u.0@,input.0@.skip(input.0.len()-u.0.len())));
            assert(commands(previous.0@,previous.0.len() as int)
                ==1+commands(u.0@,u.0.len() as int));
            assert forall |k:int| 0<k<=u.0.len() implies
                *old(fuel)+ (#[trigger] commands(u.0@,k)) ==
                *fuel+commands(input.0@,k+input.0.len()-u.0.len()) by {
                let n=previous.0.len()-u.0.len();
                assert(commands(previous.0@,n+k)==1+commands(u.0@,k));
            }
        }
    }
}
