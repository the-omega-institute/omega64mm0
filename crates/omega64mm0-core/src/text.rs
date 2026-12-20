//! Canonical byte spelling of one selector expression, using the same
//! application handles as the stripped proof. No expansion into a string.
use crate::conversion::{arity, App, VAR};
use crate::machine::State;
use crate::reader::Cursor;
use crate::unify::{prepend, LIMIT, MATCH};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Check<T> = Result<T, &'static str>;

pub const GENESIS: &[u8; 25993] = include_bytes!("../../../spec/genesis.mm0");

// Expose the literal bytes of the three primitive names to the proof.
const OK: [u8; 2] = [b'o', b'k'];
const BAD: [u8; 3] = [b'b', b'a', b'd'];
const BOARD: [u8; 5] = [b'b', b'o', b'a', b'r', b'd'];

#[derive(Clone, Copy)]
pub struct Expected<'a> {
    pub source: Cursor<'a>,
    pub names: &'a [Cursor<'a>],
    pub bodies: &'a [Cursor<'a>],
    pub rows: &'a [Cursor<'a>],
    pub labels: &'a [Cursor<'a>],
    pub hyp: Cursor<'a>,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn spelling(i:usize,vars:usize)->Seq<u8> {
    if vars==2 {
        if i==0 {seq![102u8]} else {seq![116u8]}
    } else if i<10 {
        seq![98u8,(48+i) as u8]
    } else {
        seq![98u8,(48+i/10) as u8,(48+i%10) as u8]
    }
}

spec fn followed(b:Seq<u8>,token:Seq<u8>,tail:Seq<usize>,rest:Seq<u8>)->bool{
    b==token + (if tail.len()==0 {rest} else {seq![32u8]+rest})
}

// The pending list is in reading order. VAR in the list closes a group,
// while VAR in the arena identifies a formal parameter.
spec fn token(a:Seq<App>,names:Seq<Cursor>,vars:usize,b:Seq<u8>,todo:Seq<usize>,
    rest:Seq<u8>,tail:Seq<usize>)->bool {
    let i=todo[0];
    let more=todo.skip(1);
    &&& todo.len()>0 && rest.len()<b.len()
    &&& if i==VAR {
        tail==more && followed(b,seq![41u8],tail,rest)
    }else if i>=a.len(){
        false
    }else{
        let x=a[i as int];
        let args=x.args@;
        if x.id==VAR {
            i<vars<=64 && args.len()==0 && tail==more && followed(b,spelling(i,vars),tail,rest)
        }else if x.id>=names.len(){
            false
        }else{
            let name=names[x.id as int].0@;
            &&& name.len()>0
            &&& if args.len()==0 {
                tail==more && followed(b,name,tail,rest)
            } else {
                &&& forall |j:int| 0<=j<args.len() ==> args[j]<i
                &&& tail==args+seq![VAR]+more
                &&& followed(b,seq![40u8,32u8]+name,tail,rest)
            }
        }
    }
}

pub closed spec fn spells(a:Seq<App>,names:Seq<Cursor>,vars:usize,b:Seq<u8>,todo:Seq<usize>)->bool
    decreases b.len(),
{
    if todo.len()==0 {b.len()==0} else {
        exists |rest:Seq<u8>,tail:Seq<usize>|
            rest.len()<b.len() && #[trigger] token(a,names,vars,b,todo,rest,tail)
                && spells(a,names,vars,rest,tail)
    }
}

proof fn join(a:Seq<App>,names:Seq<Cursor>,vars:usize,b:Seq<u8>,todo:Seq<usize>,
    rest:Seq<u8>,tail:Seq<usize>)
    requires token(a,names,vars,b,todo,rest,tail),
    ensures spells(a,names,vars,rest,tail) ==> spells(a,names,vars,b,todo),
{
    if spells(a,names,vars,rest,tail) {
        assert(exists |r:Seq<u8>,t:Seq<usize>| r.len()<b.len()
            && #[trigger] token(a,names,vars,b,todo,r,t) && spells(a,names,vars,r,t));
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==expected@+final(b).0@,
))]
pub(crate) fn eat(b: &mut Cursor, expected: &[u8]) -> Check<()> {
    if b.0.len() < expected.len() {
        return Err(MATCH);
    }
    let bytes = b.take(expected.len())?;
    if !crate::same(bytes, expected) {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(bytes@,expected@));
        assert(ext_equal(old(b).0@,expected@+b.0@));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> i<vars<=64 && old(b).0@==spelling(i,vars)+final(b).0@,
))]
pub(crate) fn variable(b: &mut Cursor, i: usize, vars: usize) -> Check<()> {
    if vars > 64 || i >= vars {
        return Err(MATCH);
    }
    if vars == 2 {
        if i == 0 {
            eat(b, &[b'f'])
        } else {
            eat(b, &[b't'])
        }
    } else if i < 10 {
        eat(b, &[b'b', b'0' + i as u8])
    } else {
        eat(b, &[b'b', b'0' + (i / 10) as u8, b'0' + (i % 10) as u8])
    }
}

// A non-final prefix includes the space after its last token. The proof
// can be reused with any nonempty pending suffix, including a closing ')'.
#[cfg(verus_keep_ghost)]
verus! {
spec fn prefix_ok(a: Seq<App>, names: Seq<Cursor>, vars: usize,
    bytes: Seq<u8>, todo: Seq<usize>, pending: Seq<usize>) -> bool {
    forall |tail:Seq<usize>, r:Seq<u8>| tail.len()>0 &&
        #[trigger] spells(a,names,vars,r,pending+tail)
        ==> spells(a,names,vars,bytes+r,todo+tail)
}

proof fn prefix_step(a:Seq<App>, names:Seq<Cursor>, vars:usize,
    b:Seq<u8>, before:Seq<usize>, rest:Seq<u8>, after:Seq<usize>, k:int)
    requires token(a,names,vars,b,before,rest,after), 0<k<before.len(),
    ensures after.len()>=k, after.skip(after.len()-k)==before.skip(before.len()-k),
        prefix_ok(a,names,vars,b.take(b.len()-rest.len()),
            before.take(before.len()-k),after.take(after.len()-k)),
{
    let x=before.take(before.len()-k);
    let y=after.take(after.len()-k);
    let data=b.take(b.len()-rest.len());
    let suffix=before.skip(before.len()-k);
    let more=before.skip(1);
    assert(ext_equal(more,x.skip(1)+suffix));
    let i=before[0];
    if i==VAR || a[i as int].id==VAR || a[i as int].args@.len()==0 {
        assert(after==more);
        assert(ext_equal(y,x.skip(1)));
    } else {
        let args=a[i as int].args@;
        assert(after==args+seq![VAR]+more);
        assert(ext_equal(y,args+seq![VAR]+x.skip(1)));
    }
    assert(ext_equal(after.skip(after.len()-k),suffix));
    assert(after.len()>=k);
    assert forall |tail:Seq<usize>, r:Seq<u8>| tail.len()>0 &&
        #[trigger] spells(a,names,vars,r,y+tail)
        implies spells(a,names,vars,data+r,x+tail) by {
        assert(ext_equal((x+tail).skip(1),x.skip(1)+tail));
        assert((x+tail)[0]==i);
        if y==x.skip(1) {assert(ext_equal(y+tail,(x+tail).skip(1)));}
        if i==VAR {
            assert(ext_equal(data+r,seq![41u8]+(seq![32u8]+r)));
        } else if a[i as int].id==VAR {
            assert(ext_equal(data+r,spelling(i,vars)+(seq![32u8]+r)));
        } else {
            let entry=a[i as int];
            let name=names[entry.id as int].0@;
            if entry.args@.len()==0 {
                assert(ext_equal(data+r,name+(seq![32u8]+r)));
            } else {
                assert(ext_equal(data+r,(seq![40u8,32u8]+name)+(seq![32u8]+r)));
                assert(ext_equal(y+tail,entry.args@+seq![VAR]+(x+tail).skip(1)));
            }
        }
        join(a,names,vars,data+r,x+tail,r,y+tail);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first<old(work).len(),
    ensures r.is_ok() ==> r.unwrap()<=final(work).len() && final(b).0@.len()<old(b).0@.len()
        && r.unwrap()<=first+1
        && final(work).len()==old(work).len()
        && old(b).0@.skip(old(b).0@.len()-final(b).0@.len())==final(b).0@
        && token(a@,names@,vars,old(b).0@,old(work)@.skip(first as int),
            final(b).0@,final(work)@.skip(r.unwrap() as int))
        && (spells(a@,names@,vars,final(b).0@,final(work)@.skip(r.unwrap() as int))
            ==> spells(a@,names@,vars,old(b).0@,old(work)@.skip(first as int))),
))]
fn step(
    a: &[App],
    names: &[Cursor],
    vars: usize,
    b: &mut Cursor,
    work: &mut [usize],
    first: usize,
) -> Check<usize> {
    let i = work[first];
    let mut next = first + 1;
    if i == VAR {
        eat(b, &[b')'])?;
    } else {
        if i >= a.len() {
            return Err(MATCH);
        }
        let x = &a[i];
        if x.id == VAR {
            if !x.args.is_empty() {
                return Err(MATCH);
            }
            variable(b, i, vars)?;
        } else {
            if x.id >= names.len() || names[x.id].0.is_empty() {
                return Err(MATCH);
            }
            if !x.args.is_empty() {
                eat(b, &[b'(', b' '])?;
                let mut j = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant j<=x.args.len(),forall |k:int| 0<=k<j ==> x.args@[k]<i,
                    decreases x.args.len()-j,
                ))]
                while j < x.args.len() {
                    if x.args[j] >= i {
                        return Err(MATCH);
                    }
                    j += 1;
                }
                work[first] = VAR;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(work@.skip(first as int),seq![VAR]+old(work)@.skip(first+1)));
                }
                next = prepend(work, 0, first, &x.args)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(work@.skip(next as int),x.args@+seq![VAR]+old(work)@.skip(first+1)));
                }
            }
            eat(b, names[x.id].0)?;
        }
    }
    if next < work.len() {
        eat(b, &[b' '])?;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let todo=old(work)@.skip(first as int);
        let tail=work@.skip(next as int);
        assert(ext_equal(todo.skip(1),old(work)@.skip(first+1)));
        let rest=if tail.len()==0 {b.0@} else {seq![32u8]+b.0@};
        assert(i==todo[0]);
        if i==VAR {
            assert(old(b).0@==seq![41u8]+rest);
        }else if a@[i as int].id==VAR {
            assert(old(b).0@==spelling(i,vars)+rest);
        }else{
            let x=a@[i as int];
            let name=names@[x.id as int].0@;
            if x.args@.len()==0 {
                assert(old(b).0@==name+rest);
            } else {
                assert(old(b).0@==seq![40u8,32u8]+(name+rest));
                assert(ext_equal(old(b).0@,seq![40u8,32u8]+name+rest));
                assert(tail==x.args@+seq![VAR]+todo.skip(1));
            }
        }
        join(a@,names@,vars,old(b).0@,todo,b.0@,tail);
        assert(ext_equal(old(b).0@.skip(old(b).0@.len()-b.0@.len()),b.0@));
    }
    Ok(next)
}

// Expand the first occurrence normally. Each subsequent sibling has the
// same spelling and more stack space. Include its trailing separator.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start+1<old(work).len(),
    ensures r.is_ok() ==> r.unwrap()<final(work).len() && final(b).0@.len()<old(b).0@.len()
        && (spells(a@,names@,vars,final(b).0@,final(work)@.skip(r.unwrap() as int))
            ==> spells(a@,names@,vars,old(b).0@,old(work)@.skip(start as int))),
))]
fn siblings(
    a: &[App],
    names: &[Cursor],
    vars: usize,
    b: &mut Cursor,
    work: &mut [usize],
    start: usize,
) -> Check<usize> {
    let root = work[start];
    let mut source = *b;
    let mut first = start;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(work@.subrange(start as int,start+1),seq![root]));
        assert(ext_equal(source.0@.take(0),seq![]));
        assert(ext_equal(source.0@.skip(0),b.0@));
        assert forall |t:Seq<usize>, r:Seq<u8>| t.len()>0 &&
            #[trigger] spells(a@,names@,vars,r,seq![root]+t)
            implies spells(a@,names@,vars,seq![]+r,seq![root]+t) by {
                assert(ext_equal(seq![]+r,r));
            }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<=start+1<work.len(),work.len()==old(work).len(),
            source.0@==old(b).0@,root==old(work)@[start as int],
            work@.skip(start+1)==old(work)@.skip(start+1),
            b.0.len()<=source.0.len(),first>start ==> b.0.len()<source.0.len(),
            source.0@.skip(source.0@.len()-b.0@.len())==b.0@,
            prefix_ok(a@,names@,vars,source.0@.take(source.0@.len()-b.0@.len()),
                seq![root],work@.subrange(first as int,start+1)),
        decreases b.0.len(),
    ))]
    while first <= start {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost p=first as int;
            let ghost pre=work@;
            let ghost bytes=b.0@;
        }
        first = step(a, names, vars, b, work, first)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let n=first as int;
            let end=start+1;
            let left=pre.skip(p);
            let right=work@.skip(n);
            let k=pre.len()-end;
            prefix_step(a@,names@,vars,bytes,left,b.0@,right,k);
            assert(ext_equal(left.skip(left.len()-k),pre.skip(end)));
            assert(ext_equal(right.skip(right.len()-k),work@.skip(end)));
            let x=pre.subrange(p,end);
            let y=work@.subrange(n,end);
            assert(ext_equal(x,left.take(left.len()-k)));
            assert(ext_equal(y,right.take(right.len()-k)));
            let l=source.0@.take(source.0@.len()-bytes.len());
            let m=bytes.take(bytes.len()-b.0@.len());
            assert(ext_equal(bytes,m+b.0@));
            assert(ext_equal(source.0@.skip(source.0@.len()-b.0@.len()),b.0@));
            assert(ext_equal(source.0@.take(source.0@.len()-b.0@.len()),l+m));
            assert forall |t:Seq<usize>, r:Seq<u8>| t.len()>0 &&
                #[trigger] spells(a@,names@,vars,r,y+t)
                implies spells(a@,names@,vars,(l+m)+r,seq![root]+t) by {
                    assert(spells(a@,names@,vars,m+r,x+t));
                    assert(spells(a@,names@,vars,l+(m+r),seq![root]+t));
                    assert(ext_equal((l+m)+r,l+(m+r)));
                }
        }
    }
    let word = source.take(source.0.len() - b.0.len())?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(work@.subrange(first as int,start+1),seq![]));
        let tail=work@.skip(first as int);
        assert(ext_equal(seq![]+tail,tail));
        assert(ext_equal(seq![root]+tail,old(work)@.skip(start as int)));
        assert(ext_equal(word@+b.0@,old(b).0@));
        if spells(a@,names@,vars,b.0@,tail) {
            assert(spells(a@,names@,vars,b.0@,seq![]+tail));
            assert(spells(a@,names@,vars,word@+b.0@,seq![root]+tail));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<work.len(),b.0.len()<old(b).0.len(),
            prefix_ok(a@,names@,vars,word@,seq![root],seq![]),
            spells(a@,names@,vars,b.0@,work@.skip(first as int))
                ==> spells(a@,names@,vars,old(b).0@,old(work)@.skip(start as int)),
        decreases work.len()-first,
    ))]
    while first + 1 < work.len() && work[first] == root {
        eat(b, word)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=work@.skip(first+1);
            assert(ext_equal(seq![]+tail,tail));
            assert(ext_equal(seq![root]+tail,work@.skip(first as int)));
            if spells(a@,names@,vars,b.0@,tail) {
                assert(spells(a@,names@,vars,b.0@,seq![]+tail));
                assert(spells(a@,names@,vars,word@+b.0@,seq![root]+tail));
            }
        }
        first += 1;
    }
    Ok(first)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> root<a.len() && spells(a@,names@,vars,input.0@,seq![root]),
))]
pub fn matches(
    a: &[App],
    root: usize,
    input: Cursor,
    names: &[Cursor],
    vars: usize,
    work: &mut [usize],
) -> Check<()> {
    if root >= a.len() || root == VAR {
        return Err(MATCH);
    }
    if work.is_empty() {
        return Err(LIMIT);
    }
    let mut first = work.len() - 1;
    work[first] = root;
    let mut b = input;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(work@.skip(first as int),seq![root]));}
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant first<=work.len(),root<a.len(),
            spells(a@,names@,vars,b.0@,work@.skip(first as int))
                ==> spells(a@,names@,vars,input.0@,seq![root]),
        decreases b.0.len(),
    ))]
    while first < work.len() {
        if work.len() - first >= 3 && work[first] != VAR && work[first] == work[first + 1] {
            first = siblings(a, names, vars, &mut b, work, first)?;
        } else {
            first = step(a, names, vars, &mut b, work, first)?;
        }
    }
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(spells(a@,names@,vars,b.0@,work@.skip(first as int)));}
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn corresponds(t:Expected,i:usize,thm:bool,st:State,e:usize,vars:usize)->bool{
    let a=st.arena@;
    let nt=t.names@.len() as int;
    if thm {
        &&& nt<=i<nt+t.rows@.len() && vars==0 && st.hyp.is_some()
        &&& spells(a,t.names@,0,t.hyp.0@,seq![st.hyp.unwrap()])
        &&& spells(a,t.names@,0,t.rows@[i-nt].0@,seq![e])
    }else{
        &&& 3<=i<nt && i-3<t.bodies@.len() && st.hyp.is_none()
        &&& spells(a,t.names@,vars,t.bodies@[i-3].0@,seq![e])
    }
}

pub(crate) proof fn moved_theorem(t:Expected,i:usize,u:Expected,j:usize,st:State,e:usize)
    requires corresponds(t,i,true,st,e,0),
        t.names@==u.names@,t.hyp.0@==u.hyp.0@,
        u.names@.len()<=j<u.names@.len()+u.rows@.len(),
        t.rows@[i-t.names@.len()].0@==u.rows@[j-u.names@.len()].0@,
    ensures corresponds(u,j,true,st,e,0),
{}

pub(crate) proof fn result_spelling(t:Expected,i:usize,thm:bool,st:State,e:usize,n:usize)
    requires corresponds(t,i,thm,st,e,n),
    ensures if thm {
        &&& t.names@.len()<=i<t.names@.len()+t.rows@.len()
        &&& spells(st.arena@,t.names@,0,t.rows@[i-t.names@.len()].0@,seq![e])
    } else {
        &&& 3<=i<t.names@.len() && i-3<t.bodies@.len()
        &&& spells(st.arena@,t.names@,n,t.bodies@[i-3].0@,seq![e])
    },
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==unused(id,k),
))]
fn unused_formal(id: usize, k: usize) -> bool {
    (id == 3 && k != 0)
        || (id == 4 && k != 1)
        || (id >= 25 && id < 89 && k != 8 * ((id - 25) % 8) + (id - 25) / 8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 2<=id<usize::MAX,
    ensures r.is_ok() ==> old(b).0@==formals(id,crate::machine::arity(id) as usize,crate::machine::arity(id))+final(b).0@,
))]
fn parameters(b: &mut Cursor, id: usize) -> Check<()> {
    let n = arity(id, usize::MAX).ok_or(MATCH)?;
    eat(b, &[b'('])?;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=n<=64,n==crate::machine::arity(id),
            old(b).0@==formals(id,n,k as int)+b.0@,
        decreases n-k,
    ))]
    while k < n {
        if k != 0 {
            eat(b, &[b' '])?;
        }
        if unused_formal(id, k) {
            eat(b, &[b'_'])?;
        }
        variable(b, k, n)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(old(b).0@,formals(id,n,k+1)+b.0@));}
        k += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 3<=id<usize::MAX,
    ensures r.is_ok() ==> old(b).0@==signature(id)+final(b).0@,
))]
fn definition(b: &mut Cursor, id: usize) -> Check<()> {
    parameters(b, id)?;
    eat(
        b,
        &[
            b':', b' ', b'b', b'i', b't', b')', b':', b' ', b'b', b'i', b't', b' ', b'=', b' ',
        ],
    )?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,signature(id)+b.0@));}
    Ok(())
}

impl Expected<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> field(*self,i as int,r.unwrap()@) && old(b).0@==r.unwrap()@+final(b).0@,
    ))]
    fn label<'a>(&self, b: &mut Cursor<'a>, i: usize) -> Check<&'a [u8]> {
        let input = b.0;
        let n = self.bodies.len();
        if i < n {
            definition(b, i + 3)?;
            #[cfg(verus_keep_ghost)]
            proof! {assert(field(*self,i as int,signature((i+3) as usize)));}
        } else {
            let name = self.labels.get(i - n).ok_or(MATCH)?.0;
            eat(b, name)?;
            eat(b, &[b':', b' '])?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(input@,(name@+seq![58u8,32u8])+b.0@));
                assert(field(*self,i as int,name@+seq![58u8,32u8]));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(exists |x:Seq<u8>| #[trigger] field(*self,i as int,x) && input@==x+b.0@);
            let x=choose |x:Seq<u8>| #[trigger] field(*self,i as int,x) && input@==x+b.0@;
            assert(ext_equal(input@.take(input@.len()-b.0@.len()),x));
        }
        let mut prefix = Cursor(input);
        prefix.take(input.len() - b.0.len())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> corresponds(*self,i,thm,*st,e,vars),
    ))]
    pub fn compare(
        &self,
        i: usize,
        thm: bool,
        st: &State,
        e: usize,
        vars: usize,
        work: &mut [usize],
    ) -> Check<()> {
        let nt = self.names.len();
        if thm {
            if i < nt || i - nt >= self.rows.len() || vars != 0 {
                return Err(MATCH);
            }
            matches(
                &st.arena,
                st.hyp.ok_or(MATCH)?,
                self.hyp,
                self.names,
                0,
                work,
            )?;
            matches(&st.arena, e, self.rows[i - nt], self.names, 0, work)
        } else {
            if i < 3 || i >= nt || i - 3 >= self.bodies.len() || st.hyp.is_some() {
                return Err(MATCH);
            }
            matches(&st.arena, e, self.bodies[i - 3], self.names, vars, work)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
// Term numbers 3 and 4 select f and t. Transpose terms 25..89 use
// exactly one formal. Unused formals have an underscore in MM0.
spec fn unused(id:usize,k:usize)->bool {
    if id==3 {k!=0} else if id==4 {k!=1}
    else {25<=id<89 && k!=8*((id-25)%8)+(id-25)/8}
}

spec fn formals(id:usize,n:usize,k:int)->Seq<u8>
    decreases k,
{
    if k<=0 {seq![40u8]} else {
        formals(id,n,k-1)+(if k==1 {seq![]} else {seq![32u8]})
            +(if unused(id,(k-1) as usize) {seq![95u8]} else {seq![]})
            +spelling((k-1) as usize,n)
    }
}

spec fn signature(id:usize)->Seq<u8> {
    let n=crate::machine::arity(id);
    formals(id,n as usize,n)+seq![58u8,32u8,98u8,105u8,116u8,41u8,58u8,32u8,98u8,105u8,116u8,32u8,61u8,32u8]
}

spec fn field(t:Expected,i:int,label:Seq<u8>)->bool {
    let j=i-t.bodies@.len();
    if j<0 {label==signature((i+3) as usize)}
    else {0<=j<t.labels@.len() && label==t.labels@[j].0@+seq![58u8,32u8]}
}

pub open spec fn interior(x:Seq<u8>)->Seq<u8> {
    if x.len()>=5 && x[0]==40 {x.subrange(2,x.len()-2)} else {x}
}
spec fn start(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len() {
        seq![100u8,101u8,102u8,32u8]+t.names@[i+3].0@+seq![32u8]
    } else {
        seq![116u8,104u8,101u8,111u8,114u8,101u8,109u8,32u8]
    }
}
spec fn content(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len() {interior(t.bodies@[i].0@)}
    else {interior(t.hyp.0@)+seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]
        +interior(t.rows@[i-t.bodies@.len()].0@)}
}
spec fn plain(s:Seq<u8>)->bool {
    &&& s.len()>0
    &&& s.len()>=5 && s[0]==40 ==> s[1]==32 && s[s.len()-2]==32 && s[s.len()-1]==41
    &&& forall |i:int| 0<=i<s.len() ==> 32<=#[trigger] s[i]<=126 && s[i]!=36 && s[i]!=59
}
spec fn separate(t:Expected,i:int)->bool {
    if i<t.bodies@.len() {plain(t.bodies@[i].0@)}
    else {plain(t.hyp.0@) && plain(t.rows@[i-t.bodies@.len()].0@)}
}
spec fn line(t:Expected,i:int,b:Seq<u8>,label:Seq<u8>,rest:Seq<u8>)->bool {
    &&& i==125 ==> rest.len()+GENESIS@.len()==t.source.0@.len()
    &&& entry(t,i,b,label,rest)
}

spec fn entry(t:Expected,i:int,b:Seq<u8>,label:Seq<u8>,rest:Seq<u8>)->bool {
    &&& field(t,i,label) && separate(t,i)
    &&& b==start(t,i)+(label+(seq![36u8,32u8]+(content(t,i)+(seq![32u8,36u8,59u8,10u8]+rest))))
}
spec fn lines(t:Expected,i:int,b:Seq<u8>)->bool
    decreases t.bodies@.len()+t.rows@.len()-i,
{
    if i>=t.bodies@.len()+t.rows@.len() {b.len()==0}
    else {exists |label:Seq<u8>,rest:Seq<u8>| #[trigger] line(t,i,b,label,rest) && lines(t,i+1,rest)}
}
spec fn preamble()->Seq<u8> {
    b"provable sort prop;\nsort bit;\nterm ok: bit;\nterm bad: bit;\nterm board "@
        +formals(2,64,64)+b": bit): prop;\n"@
}
spec fn primitives(names:Seq<Cursor>)->bool {
    &&& names.len()>=3
    &&& names[0].0@==OK@
    &&& names[1].0@==BAD@
    &&& names[2].0@==BOARD@
}
spec fn letter(c:u8)->bool {
    65<=c<=90 || 97<=c<=122 || c==95
}
spec fn identifier(s:Seq<u8>)->bool {
    &&& s.len()>0 && letter(s[0]) && s!=b"_"@
    &&& forall |j:int| 1<=j<s.len() ==> letter(#[trigger] s[j]) || 48<=s[j]<=57
    &&& s!=OK@ && s!=BAD@ && s!=BOARD@ && s!=b"prop"@ && s!=b"bit"@
    &&& s!=b"f"@ && s!=b"t"@
    &&& s[0]==98 ==> exists |j:int| 1<=j<s.len() && letter(#[trigger] s[j])
}
// The witness is an untrusted list of term IDs in byte order.
spec fn first_difference(a:Seq<u8>,b:Seq<u8>,k:int)->bool {
    &&& 0<=k<=a.len() && k<b.len()
    &&& forall |i:int| 0<=i<k ==> #[trigger] a[i]==b[i]
    &&& k==a.len() || a[k]<b[k]
}
spec fn before(a:Seq<u8>,b:Seq<u8>)->bool {
    exists |k:int| first_difference(a,b,k)
}
proof fn transitive(a:Seq<u8>,b:Seq<u8>,c:Seq<u8>)
    requires before(a,b),before(b,c),
    ensures before(a,c),
{
    let i=choose |i:int| first_difference(a,b,i);
    let j=choose |j:int| first_difference(b,c,j);
    let k=if i<=j {i} else {j};
    assert forall |h:int| 0<=h<k implies #[trigger] a[h]==c[h] by {
        assert(a[h]==b[h] && b[h]==c[h]);
    }
    assert(first_difference(a,c,k));
}
spec fn ordered(n:Seq<Cursor>,o:Seq<usize>,k:int)->bool {
    &&& 0<=k<=o.len()
    &&& forall |i:int| 0<=i<k ==> #[trigger] o[i]<n.len()
    &&& forall |i:int| 0<i<k ==> #[trigger] before(n[o[i-1] as int].0@,n[o[i] as int].0@)
}
proof fn different(n:Seq<Cursor>,o:Seq<usize>,i:int,j:int)
    requires ordered(n,o,o.len() as int),0<=i<j<o.len(),
    ensures before(n[o[i] as int].0@,n[o[j] as int].0@),
        n[o[i] as int].0@!=n[o[j] as int].0@,
    decreases j-i,
{
    let a=n[o[i] as int].0@;
    let b=n[o[j-1] as int].0@;
    let c=n[o[j] as int].0@;
    assert(before(b,c));
    if i<j-1 {
        different(n,o,i,j-1);
        transitive(a,b,c);
    }
    let k=choose |k:int| first_difference(a,c,k);
}
pub open spec fn unique_names(n:Seq<Cursor>)->bool {
    forall |i:int,j:int| 0<=i<j<n.len() ==> #[trigger] n[i].0@!=#[trigger] n[j].0@
}
proof fn complete_order(n:Seq<Cursor>,o:Seq<usize>)
    requires ordered(n,o,o.len() as int),o.len()==n.len()<=usize::MAX,
    ensures unique_names(n),
{
    assert forall |i:int,j:int| 0<=i<o.len() && 0<=j<o.len() && i!=j implies
        #[trigger] o[i]!=#[trigger] o[j] by {
        if i<j { different(n,o,i,j); } else { different(n,o,j,i); }
    }
    o.unique_seq_to_set();
    o.to_set_ensures();
    let end=n.len() as usize;
    let ids=Set::<usize>::range(0,end);
    vstd::set_lib::range_set_properties(0usize,end);
    assert forall |x:usize| #[trigger] o.to_set().contains(x) implies ids.contains(x) by {
        let j=choose |j:int| 0<=j<o.len() && o[j]==x;
    }
    vstd::set_lib::lemma_subset_equality(o.to_set(),ids);
    assert forall |i:int,j:int| 0<=i<j<n.len() implies
        #[trigger] n[i].0@!=#[trigger] n[j].0@ by {
        assert(ids.contains(i as usize) && ids.contains(j as usize));
        assert(o.contains(i as usize) && o.contains(j as usize));
        let u=choose |u:int| 0<=u<o.len() && o[u]==i;
        let v=choose |v:int| 0<=v<o.len() && o[v]==j;
        if u<v { different(n,o,u,v); } else { different(n,o,v,u); }
    }
}
spec fn premise(k:int)->Seq<u8>
    decreases k,
{
    if k<=0 {seq![40u8,32u8]+BOARD@} else {premise(k-1)+seq![32u8]+OK@}
}

proof fn next_ok(k:int,n:int)
    requires 0<=k<n,
    ensures premise(k).len()+3<=premise(n).len(),
        premise(n)[premise(k).len() as int+1]==111u8,
    decreases n-k,
{
    assert(OK@[0]==111u8);
    assert(premise(n)==premise(n-1)+seq![32u8]+OK@);
    if k+1<n {next_ok(k,n-1);}
}

// Follow the pending arguments of the actual hypothesis. Its next token
// starts with 'o', excluding both a parenthesized application and bad.
proof fn premise_bits(a:Seq<App>,names:Seq<Cursor>,xs:Seq<usize>,b:Seq<u8>,k:int)
    requires primitives(names), crate::machine::formed(a,names.len() as int,0),
        0<=k<=64, xs.len()+k==64,
        forall |j:int| 0<=j<xs.len() ==> #[trigger] xs[j]<a.len(),
        premise(k)+seq![32u8]+b==premise(64)+seq![32u8,41u8],
        spells(a,names,0,b,xs+seq![VAR]),
    ensures forall |j:int| 0<=j<xs.len() ==> a[#[trigger] xs[j] as int].id==0,
    decreases 64-k,
{
    if k==64 {return;}
    let todo=xs+seq![VAR];
    let (rest,tail)=choose |r:Seq<u8>,t:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,names,0,b,todo,r,t) && spells(a,names,0,r,t);
    let i=xs[0];
    assert(todo[0]==i && i<a.len());
    next_ok(k,64);
    assert((premise(k)+seq![32u8]+b)[premise(k).len() as int+1]==111u8);
    assert(b[0]==111u8);
    assert(a[i as int].args@.len()==0);
    assert(BAD@[0]==98u8);
    assert(a[i as int].id==0);
    assert(ext_equal(tail,xs.skip(1)+seq![VAR]));
    assert(ext_equal(premise(k+1)+seq![32u8]+rest,premise(k)+seq![32u8]+b));
    premise_bits(a,names,xs.skip(1),rest,k+1);
    assert forall |j:int| 0<=j<xs.len() implies a[#[trigger] xs[j] as int].id==0 by {
        if j>0 {assert(xs.skip(1)[j-1]==xs[j]);}
    }
}

pub(crate) proof fn premise_shape(t:Expected,i:usize,st:State,e:usize)
    requires source(t), corresponds(t,i,true,st,e,0),
        crate::machine::formed(st.arena@,t.names@.len() as int,0),
        crate::machine::finished(st,true,e),
    ensures ({
        let a=st.arena@;
        let h=st.hyp.unwrap();
        &&& spells(a,t.names@,0,t.hyp.0@,seq![h])
        &&& forall |w:int| 0<=w<64 ==> ({
            let x=#[trigger] a[h as int].args@[w];
            x<h && a[x as int].id==0 && a[x as int].args@.len()==0
        })
    }),
{
    let a=st.arena@;
    let h=st.hyp.unwrap();
    let xs=a[h as int].args@;
    let b=t.hyp.0@;
    assert(xs.len()==64);
    let (rest,tail)=choose |r:Seq<u8>,v:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,t.names@,0,b,seq![h],r,v) && spells(a,t.names@,0,r,v);
    assert(ext_equal(tail,xs+seq![VAR]));
    assert(ext_equal(premise(0)+seq![32u8]+rest,b));
    premise_bits(a,t.names@,xs,rest,0);
}

pub open spec fn fixed(t:Expected)->bool {
    &&& t.names@.len()>=129
    &&& t.source.0@.len()>=GENESIS@.len()
    &&& t.source.0@.take(GENESIS@.len() as int)==GENESIS@
}
pub closed spec fn source(t:Expected)->bool {
    let src=t.source.0@;
    let n=preamble().len() as int;
    &&& fixed(t) && t.names@.len()==t.bodies@.len()+3
    &&& t.rows@.len()>0 && t.rows@.len()==t.labels@.len()
    &&& unique_names(t.names@+t.labels@)
    &&& forall |j:int| 0<=j<t.labels@.len() ==> identifier(#[trigger] t.labels@[j].0@)
    &&& primitives(t.names@) && t.hyp.0@==premise(64)+seq![32u8,41u8]
    &&& unique_names(t.names@)
    &&& forall |j:int| 3<=j<t.names@.len() ==> identifier(#[trigger] t.names@[j].0@)
    &&& n<=src.len() && src.take(n)==preamble()
    &&& lines(t,0,src.skip(n))
}
// Invert the spelling judgment one token at a time. A name is consumed
// through the following space, including when one name prefixes another.
pub(crate) closed spec fn clean_names(n:Seq<Cursor>)->bool {
    &&& primitives(n) && unique_names(n)
    &&& forall |i:int| 0<=i<n.len() ==> ({
        let s=(#[trigger] n[i]).0@;
        s.len()>0 && s[0]!=40 && forall |j:int| 0<=j<s.len() ==> #[trigger] s[j]!=32
    })
}

pub(crate) proof fn names_clean(t:Expected)
    requires source(t),
    ensures clean_names(t.names@),
{
    let n=t.names@;
    assert forall |i:int| 0<=i<n.len() implies ({
        let s=(#[trigger] n[i]).0@;
        s.len()>0 && s[0]!=40 && forall |j:int| 0<=j<s.len() ==> #[trigger] s[j]!=32
    }) by {
        let s=n[i].0@;
        if i<3 {
            assert(OK@==seq![111u8,107u8]);
            assert(BAD@==seq![98u8,97u8,100u8]);
            assert(BOARD@==seq![98u8,111u8,97u8,114u8,100u8]);
        } else {assert(identifier(s));}
        assert forall |j:int| 0<=j<s.len() implies #[trigger] s[j]!=32 by {
            if i<3 { if j==0 {} else if j==1 {} else if j==2 {} else if j==3 {} }
            else if j>0 {assert(letter(s[j]) || 48<=s[j]<=57);}
        }
    }
}

proof fn split_name(n:Seq<Cursor>,h:int,i:int,r:Seq<u8>,s:Seq<u8>)
    requires clean_names(n),0<=h<n.len(),0<=i<n.len(),
        n[h].0@+seq![32u8]+r==n[i].0@+seq![32u8]+s,
    ensures h==i,r==s,
{
    let x=n[h].0@;
    let y=n[i].0@;
    let b=x+seq![32u8]+r;
    assert(b==y+seq![32u8]+s);
    assert(b[x.len() as int]==32);
    assert(b[y.len() as int]==32);
    if x.len()<y.len(){
        assert(b[x.len() as int]==32 && y[x.len() as int]==32);
    } else if y.len()<x.len(){
        assert(b[y.len() as int]==32 && x[y.len() as int]==32);
    }
    assert(x.len()==y.len());
    assert(ext_equal(b.take(x.len() as int),x));
    assert(ext_equal(b.take(y.len() as int),y));
    assert(ext_equal(b.skip(x.len() as int+1),r));
    assert(ext_equal(b.skip(y.len() as int+1),s));
}

pub open spec fn formal_text(vars:usize,x:int)->Seq<u8> {
    if vars==2 {if x==0 {seq![102u8]} else {seq![116u8]}}
    else {seq![98u8,(48+x) as u8]}
}

// A direct 64-way projection is a complete token, so b1 cannot match b10.
pub(crate) proof fn read_projection(a:Seq<App>,n:Seq<Cursor>,j:usize,x:usize,prior:int)
    requires clean_names(n),x<64,j<a.len()<=usize::MAX,
        crate::machine::formed(a,prior,64),prior<=n.len(),
        spells(a,n,64,spelling(x,64),seq![j]),
    ensures j==x,a[j as int].id==VAR,a[j as int].args@.len()==0,
{
    crate::conversion::formal_marker();
    let text=spelling(x,64);
    let todo=seq![j];
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<text.len()
        && #[trigger] token(a,n,64,text,todo,r,u) && spells(a,n,64,r,u);
    let h=a[j as int].id;
    if h!=VAR {
        assert(text[0]!=40);
        assert(a[j as int].args@.len()==0);
        assert(h<2);
        assert(text[0]==n[h as int].0@[0]);
        if h==0 {assert(OK@[0]==111);}
        else {assert(BAD@[1]==97);assert(text[1]==97);}
    }
    assert(u.len()==0);
    assert(r.len()==0);
    assert(ext_equal(text,spelling(j,64)));
    if x>=10 {assert(x/10==j/10 && x%10==j%10);}
}

// Fixed column definitions only use arities two and four. The tokens for
// their formals cannot be confused with an application or either literal.
pub(crate) proof fn read_formal(a:Seq<App>,n:Seq<Cursor>,vars:usize,prior:int,
    j:usize,rest:Seq<usize>,x:int,b:Seq<u8>)
    requires clean_names(n),0<=x<vars,vars==2 || vars==4,
        crate::machine::formed(a,prior,vars as int),prior<=n.len(),prior<129,
        j<a.len()<=usize::MAX,rest.len()>0 || b.len()==0,
        spells(a,n,vars,formal_text(vars,x)+(if rest.len()==0 {b} else {seq![32u8]+b}),seq![j]+rest),
    ensures j==x, a[j as int].id==VAR, a[j as int].args@.len()==0,spells(a,n,vars,b,rest),
{
    crate::conversion::formal_marker();
    let text=formal_text(vars,x)+(if rest.len()==0 {b} else {seq![32u8]+b});
    let todo=seq![j]+rest;
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<text.len()
        && #[trigger] token(a,n,vars,text,todo,r,u) && spells(a,n,vars,r,u);
    let h=a[j as int].id;
    assert(text[0]!=40);
    if h!=VAR {
        assert(a[j as int].args@.len()==0);
        assert(h<2);
        assert(text[0]==n[h as int].0@[0]);
        if h==0 {assert(OK@[0]==111);}
        else {assert(BAD@[1]==97);assert(text[1]==97);}
    }
    assert(ext_equal(todo.skip(1),rest));
    assert(j<vars);
    if vars==2 {assert(text[0]==spelling(j,vars)[0]);}
    else {assert(text[1]==spelling(j,vars)[1]);}
    assert(j==x);
    assert(ext_equal(formal_text(vars,x),spelling(j,vars)));
    let off=if vars==2 {1int} else {2int};
    let end=if rest.len()==0 {off} else {off+1};
    assert(ext_equal(text.skip(end),b));
    assert(ext_equal(text.skip(end),r));
}

pub(crate) proof fn read_application(a:Seq<App>,n:Seq<Cursor>,vars:usize,j:usize,rest:Seq<usize>,
    id:int,b:Seq<u8>)
    requires clean_names(n),0<=id<n.len(),j<a.len(),j!=VAR,
        spells(a,n,vars,seq![40u8,32u8]+n[id].0@+seq![32u8]+b,seq![j]+rest),
    ensures a[j as int].id==id,
        spells(a,n,vars,b,a[j as int].args@+seq![VAR]+rest),
{
    let text=seq![40u8,32u8]+n[id].0@+seq![32u8]+b;
    let todo=seq![j]+rest;
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<text.len()
        && #[trigger] token(a,n,vars,text,todo,r,u) && spells(a,n,vars,r,u);
    let x=a[j as int];
    assert(text[0]==40);
    if x.id==VAR {
        assert(spelling(j,vars)[0]!=40);
    }
    let i=x.id as int;
    assert(n[i].0@[0]!=40);
    assert(ext_equal(todo.skip(1),rest));
    assert(x.args@.len()>0);
    assert(text==seq![40u8,32u8]+n[i].0@+(seq![32u8]+r));
    assert(ext_equal(text.skip(2),n[id].0@+seq![32u8]+b));
    assert(ext_equal(text.skip(2),n[i].0@+seq![32u8]+r));
    split_name(n,id,i,b,r);
}

pub(crate) proof fn read_leaf(a:Seq<App>,n:Seq<Cursor>,j:usize,rest:Seq<usize>,id:int,b:Seq<u8>)
    requires clean_names(n),0<=id<2,j<a.len(),j!=VAR,rest.len()>0,
        spells(a,n,0,n[id].0@+seq![32u8]+b,seq![j]+rest),
    ensures a[j as int].id==id,a[j as int].args@.len()==0,spells(a,n,0,b,rest),
{
    let text=n[id].0@+seq![32u8]+b;
    let todo=seq![j]+rest;
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<text.len()
        && #[trigger] token(a,n,0,text,todo,r,u) && spells(a,n,0,r,u);
    assert(ext_equal(todo.skip(1),rest));
    assert(text[0]!=40);
    let i=a[j as int].id as int;
    assert(ext_equal(n[id].0@+seq![32u8]+b,n[i].0@+seq![32u8]+r));
    split_name(n,id,i,b,r);
}

pub(crate) proof fn read_close(a:Seq<App>,n:Seq<Cursor>,vars:usize,rest:Seq<usize>,b:Seq<u8>)
    requires rest.len()>0,spells(a,n,vars,seq![41u8,32u8]+b,seq![VAR]+rest),
    ensures spells(a,n,vars,b,rest),
{
    let text=seq![41u8,32u8]+b;
    let todo=seq![VAR]+rest;
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<text.len()
        && #[trigger] token(a,n,vars,text,todo,r,u) && spells(a,n,vars,r,u);
    assert(ext_equal(todo.skip(1),rest));
    assert(text==seq![41u8]+(seq![32u8]+r));
    assert(ext_equal(text.skip(2),b));
    assert(ext_equal(text.skip(2),r));
}

// Build expressions against the same token relation used by the reader.
// The suffix is already spelled, so a missing separator cannot be hidden.
pub(crate) proof fn write_application(a:Seq<App>,n:Seq<Cursor>,j:usize,rest:Seq<usize>,b:Seq<u8>)
    requires clean_names(n),j<a.len()<=usize::MAX,crate::machine::formed(a,n.len() as int,0),
        a[j as int].args@.len()>0,a[j as int].id!=VAR,
        spells(a,n,0,b,a[j as int].args@+seq![VAR]+rest),
    ensures spells(a,n,0,seq![40u8,32u8]+n[a[j as int].id as int].0@+seq![32u8]+b,seq![j]+rest),
{
    let x=a[j as int];
    let name=n[x.id as int].0@;
    let text=seq![40u8,32u8]+name+seq![32u8]+b;
    let todo=seq![j]+rest;
    crate::conversion::formal_marker();
    assert(x.id<n.len() && name.len()>0);
    assert(ext_equal(todo.skip(1),rest));
    assert(ext_equal(text,seq![40u8,32u8]+name+(seq![32u8]+b)));
    join(a,n,0,text,todo,b,x.args@+seq![VAR]+rest);
}

pub(crate) proof fn write_leaf(a:Seq<App>,n:Seq<Cursor>,j:usize,rest:Seq<usize>,b:Seq<u8>)
    requires clean_names(n),j<a.len()<=usize::MAX,a[j as int].id<2,
        a[j as int].args@.len()==0,rest.len()>0,spells(a,n,0,b,rest),
    ensures spells(a,n,0,n[a[j as int].id as int].0@+seq![32u8]+b,seq![j]+rest),
{
    let name=n[a[j as int].id as int].0@;
    let todo=seq![j]+rest;
    crate::conversion::formal_marker();
    assert(name.len()>0);
    assert(ext_equal(todo.skip(1),rest));
    assert(ext_equal(name+seq![32u8]+b,name+(seq![32u8]+b)));
    join(a,n,0,name+seq![32u8]+b,todo,b,rest);
}

pub(crate) proof fn write_close(a:Seq<App>,n:Seq<Cursor>,rest:Seq<usize>,b:Seq<u8>)
    requires spells(a,n,0,b,rest),
    ensures spells(a,n,0,if rest.len()==0 {seq![41u8]} else {seq![41u8,32u8]+b},seq![VAR]+rest),
{
    let todo=seq![VAR]+rest;
    let text=if rest.len()==0 {seq![41u8]} else {seq![41u8,32u8]+b};
    assert(ext_equal(todo.skip(1),rest));
    assert(ext_equal(text,seq![41u8]+(if rest.len()==0 {b} else {seq![32u8]+b})));
    join(a,n,0,text,todo,b,rest);
}

pub(crate) proof fn write_end(a:Seq<App>,n:Seq<Cursor>)
    ensures spells(a,n,0,seq![41u8],seq![VAR]),
{
    write_close(a,n,seq![],seq![]);
    assert(ext_equal(seq![VAR]+Seq::<usize>::empty(),seq![VAR]));
}

proof fn write_premise_bits(t:Expected,a:Seq<App>,xs:Seq<usize>,k:int)
    requires source(t),clean_names(t.names@),a.len()<=usize::MAX,0<=k<=64,xs.len()==64,
        forall |i:int| 0<=i<64 ==> (#[trigger] xs[i])<a.len() &&
            a[xs[i] as int].id==0 && a[xs[i] as int].args@.len()==0,
    ensures exists |b:Seq<u8>| t.hyp.0@==premise(k)+seq![32u8]+b &&
        #[trigger] spells(a,t.names@,0,b,xs.skip(k)+seq![VAR]),
    decreases 64-k,
{
    let n=t.names@;
    if k==64 {
        write_end(a,n);
        assert(ext_equal(t.hyp.0@,premise(k)+seq![32u8]+seq![41u8]));
        assert(ext_equal(xs.skip(k)+seq![VAR],seq![VAR]));
        assert(spells(a,n,0,seq![41u8],xs.skip(k)+seq![VAR]));
    } else {
        write_premise_bits(t,a,xs,k+1);
        let rest=xs.skip(k+1)+seq![VAR];
        let tail=choose |b:Seq<u8>| t.hyp.0@==premise(k+1)+seq![32u8]+b &&
            #[trigger] spells(a,n,0,b,rest);
        write_leaf(a,n,xs[k],rest,tail);
        assert(ext_equal(xs.skip(k)+seq![VAR],seq![xs[k]]+rest));
        let body=n[0].0@+seq![32u8]+tail;
        assert(premise(k+1)==premise(k)+seq![32u8]+OK@);
        assert(ext_equal(t.hyp.0@,premise(k)+seq![32u8]+body));
        assert(spells(a,n,0,body,xs.skip(k)+seq![VAR]));
    }
}

pub(crate) proof fn write_premise(t:Expected,a:Seq<App>,h:usize)
    requires source(t),h<a.len()<=usize::MAX,crate::machine::formed(a,t.names@.len() as int,0),
        a[h as int].id==2,a[h as int].args@.len()==64,
        forall |i:int| 0<=i<64 ==> ({
            let x=#[trigger] a[h as int].args@[i];
            x<a.len() && a[x as int].id==0 && a[x as int].args@.len()==0
        }),
    ensures spells(a,t.names@,0,t.hyp.0@,seq![h]),
{
    names_clean(t);
    let xs=a[h as int].args@;
    write_premise_bits(t,a,xs,0);
    let tail=choose |b:Seq<u8>| t.hyp.0@==premise(0)+seq![32u8]+b &&
        #[trigger] spells(a,t.names@,0,b,xs.skip(0)+seq![VAR]);
    crate::conversion::formal_marker();
    assert(ext_equal(xs.skip(0)+seq![VAR],xs+seq![VAR]+Seq::<usize>::empty()));
    write_application(a,t.names@,h,seq![],tail);
    assert(ext_equal(t.hyp.0@,seq![40u8,32u8]+t.names@[2].0@+seq![32u8]+tail));
    assert(ext_equal(seq![h]+Seq::<usize>::empty(),seq![h]));
}

// A dollar-delimited expression omits the outer parentheses. The first
// space in the interior distinguishes an application from an atom.
spec fn spaced(b:Seq<u8>)->bool {
    exists |k:int| 0<=k<b.len() && b[k]==32
}

spec fn restore(b:Seq<u8>)->Seq<u8> {
    if spaced(b) {seq![40u8,32u8]+b+seq![32u8,41u8]} else {b}
}

proof fn restore_application(b:Seq<u8>,name:Seq<u8>,r:Seq<u8>)
    requires plain(b),name.len()>0,r.len()>=2,b==seq![40u8,32u8]+name+(seq![32u8]+r),
    ensures restore(interior(b))==b,
{
    assert(interior(b)[name.len() as int]==32);
    assert(spaced(interior(b)));
    assert(ext_equal(seq![40u8,32u8]+interior(b)+seq![32u8,41u8],b));
}

proof fn restore_formal(j:usize,vars:usize)
    requires j<vars<=64,
    ensures spelling(j,vars)[0]!=40,!spaced(spelling(j,vars)),
{
    let b=spelling(j,vars);
    assert forall |i:int| 0<=i<b.len() implies #[trigger] b[i]!=32 by {
        if i==0 {} else if i==1 {} else {assert(i==2);}
    }
}

proof fn restore_expression(a:Seq<App>,names:Seq<Cursor>,vars:usize,j:usize,b:Seq<u8>)
    requires plain(b),clean_names(names),j<a.len()<=usize::MAX,spells(a,names,vars,b,seq![j]),
    ensures restore(interior(b))==b,
{
    crate::conversion::formal_marker();
    let (r,t)=choose |r:Seq<u8>,t:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,names,vars,b,seq![j],r,t) && spells(a,names,vars,r,t);
    let h=a[j as int].id;
    let xs=a[j as int].args@;
    assert(seq![j].skip(1).len()==0);
    if xs.len()==0 {
        assert(t.len()==0 && r.len()==0);
        if h==VAR {
            assert(ext_equal(b,spelling(j,vars)));
            restore_formal(j,vars);
        } else {
            assert(ext_equal(b,names[h as int].0@));
            assert(!spaced(b));
        }
        assert(b[0]!=40);
    } else {
        let name=names[h as int].0@;
        assert(b==seq![40u8,32u8]+name+(seq![32u8]+r));
        assert(t.len()>=2);
        let (s,u)=choose |s:Seq<u8>,u:Seq<usize>| s.len()<r.len()
            && #[trigger] token(a,names,vars,r,t,s,u) && spells(a,names,vars,s,u);
        assert(u.len()>0);
        assert(s.len()>0);
        assert(r.len()>=2);
        restore_application(b,name,r);
    }
}

// A receiver may supply a canonical text layout as evidence. It need
// not supply an arena, an expansion witness or a proof of its own.
pub closed spec fn canonical_text(t:Expected)->bool {
    &&& source(t)
    &&& forall |j:int| 0<=j<t.bodies@.len() ==> ({
        let b=(#[trigger] t.bodies@[j]).0@;
        restore(interior(b))==b
    })
    &&& forall |j:int| 0<=j<t.rows@.len() ==> ({
        let b=(#[trigger] t.rows@[j]).0@;
        restore(interior(b))==b
    })
}

spec fn free(x:Seq<u8>,c:u8)->bool {
    forall |i:int| 0<=i<x.len() ==> #[trigger] x[i]!=c
}

proof fn split(x:Seq<u8>,y:Seq<u8>,c:u8,r:Seq<u8>,s:Seq<u8>)
    requires free(x,c),free(y,c),x+(seq![c]+r)==y+(seq![c]+s),
    ensures x==y,r==s,
{
    let b=x+(seq![c]+r);
    assert(b[x.len() as int]==c && b[y.len() as int]==c);
    if x.len()<y.len() {assert(y[x.len() as int]==c);}
    if y.len()<x.len() {assert(x[y.len() as int]==c);}
    assert(ext_equal(b.take(x.len() as int),x));
    assert(ext_equal(b.take(y.len() as int),y));
    assert(ext_equal(b.skip(x.len() as int+1),r));
    assert(ext_equal(b.skip(y.len() as int+1),s));
}

proof fn no_delimiters(s:Seq<u8>)
    requires identifier(s),
    ensures free(s,32),free(s,58),
{
    assert forall |i:int| 0<=i<s.len() implies #[trigger] s[i]!=32 && s[i]!=58 by {
        if i>0 {assert(letter(s[i]) || 48<=s[i]<=57);}
    }
}

proof fn body_delimiter(s:Seq<u8>)
    requires plain(s),
    ensures free(interior(s),36),
{
    assert forall |i:int| 0<=i<interior(s).len() implies #[trigger] interior(s)[i]!=36 by {
        if s.len()>=5 && s[0]==40 {assert(interior(s)[i]==s[i+2]);}
    }
}

proof fn split_terminator(x:Seq<u8>,y:Seq<u8>,r:Seq<u8>,s:Seq<u8>)
    requires free(x,36),free(y,36),
        x+(seq![32u8,36u8,59u8,10u8]+r)==y+(seq![32u8,36u8,59u8,10u8]+s),
    ensures x==y,r==s,
{
    let t=seq![59u8,10u8]+r;
    let u=seq![59u8,10u8]+s;
    assert(ext_equal(x+(seq![32u8,36u8]+t),x+(seq![32u8,36u8,59u8,10u8]+r)));
    assert(ext_equal(y+(seq![32u8,36u8]+u),y+(seq![32u8,36u8,59u8,10u8]+s)));
    split_dollar(x,y,t,u);
    assert(ext_equal(t.skip(2),r));
    assert(ext_equal(u.skip(2),s));
}

proof fn same_expression(x:Seq<u8>,y:Seq<u8>,r:Seq<u8>,s:Seq<u8>)
    requires plain(x),plain(y),restore(interior(x))==x,restore(interior(y))==y,
        interior(x)+(seq![32u8,36u8,59u8,10u8]+r)==interior(y)+(seq![32u8,36u8,59u8,10u8]+s),
    ensures x==y,r==s,
{
    body_delimiter(x);
    body_delimiter(y);
    split_terminator(interior(x),interior(y),r,s);
}

spec fn body_at(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len(){t.bodies@[i].0@}else{t.rows@[i-t.bodies@.len()].0@}
}

spec fn key_at(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len(){t.names@[i+3].0@}else{t.labels@[i-t.bodies@.len()].0@}
}

spec fn tag(t:Expected,i:int)->Seq<u8> {
    if i<t.bodies@.len(){signature((i+3) as usize)+seq![36u8,32u8]}
    else {seq![32u8,36u8,32u8]+interior(t.hyp.0@)+seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]}
}

spec fn tail(t:Expected,i:int,r:Seq<u8>)->Seq<u8> {
    tag(t,i)+(interior(body_at(t,i))+(seq![32u8,36u8,59u8,10u8]+r))
}

proof fn split_line(t:Expected,i:int,b:Seq<u8>,l:Seq<u8>,r:Seq<u8>)
    requires canonical_text(t),0<=i<t.bodies@.len()+t.rows@.len(),entry(t,i,b,l,r),
    ensures ({
        let d=i<t.bodies@.len();
        let off=if d {4int} else {8int};
        let sep=if d {32u8} else {58u8};
        let x=body_at(t,i);
        &&& b.len()>off && b[0]==if d {100u8} else {116u8}
        &&& plain(x) && x==restore(interior(x))
        &&& free(key_at(t,i),sep)
        &&& b.skip(off)==key_at(t,i)+(seq![sep]+tail(t,i,r))
    }),
{
    if i<t.bodies@.len() {
        no_delimiters(t.names@[i+3].0@);
        assert(ext_equal(b.skip(4),key_at(t,i)+(seq![32u8]+tail(t,i,r))));
    } else {
        no_delimiters(t.labels@[i-t.bodies@.len()].0@);
        assert(ext_equal(b.skip(8),key_at(t,i)+(seq![58u8]+tail(t,i,r))));
    }
}

proof fn same_line(t:Expected,u:Expected,i:int,b:Seq<u8>,l:Seq<u8>,m:Seq<u8>,r:Seq<u8>,s:Seq<u8>)
    requires canonical_text(t),canonical_text(u),0<=i,
        i<t.bodies@.len()+t.rows@.len(),i<u.bodies@.len()+u.rows@.len(),
        entry(t,i,b,l,r),entry(u,i,b,m,s),
    ensures (i<t.bodies@.len())==(i<u.bodies@.len()),
        key_at(t,i)==key_at(u,i),body_at(t,i)==body_at(u,i),r==s,
{
    split_line(t,i,b,l,r);
    split_line(u,i,b,m,s);
    let d=i<t.bodies@.len();
    assert(d==(i<u.bodies@.len()));
    split(key_at(t,i),key_at(u,i),if d {32u8} else {58u8},tail(t,i,r),tail(u,i,s));
    assert(tag(t,i)==tag(u,i));
    let k=tag(t,i).len() as int;
    assert(ext_equal(tail(t,i,r).skip(k),interior(body_at(t,i))+(seq![32u8,36u8,59u8,10u8]+r)));
    assert(ext_equal(tail(u,i,s).skip(k),interior(body_at(u,i))+(seq![32u8,36u8,59u8,10u8]+s)));
    same_expression(body_at(t,i),body_at(u,i),r,s);
}

proof fn same_lines(t:Expected,u:Expected,i:int,b:Seq<u8>,j:int)
    requires canonical_text(t),canonical_text(u),0<=i,
        i<=t.bodies@.len()+t.rows@.len(),i<=u.bodies@.len()+u.rows@.len(),
        lines(t,i,b),lines(u,i,b),
    ensures t.bodies@.len()+t.rows@.len()==u.bodies@.len()+u.rows@.len(),
        i<=j<t.bodies@.len()+t.rows@.len() ==> ({
            &&& (j<t.bodies@.len())==(j<u.bodies@.len())
            &&& key_at(t,j)==key_at(u,j) && body_at(t,j)==body_at(u,j)
        }),
    decreases t.bodies@.len()+t.rows@.len()-i,
{
    if i==t.bodies@.len()+t.rows@.len() {
        assert(b.len()==0);
        if i<u.bodies@.len()+u.rows@.len() {
            let (m,s)=choose |m:Seq<u8>,s:Seq<u8>| #[trigger] line(u,i,b,m,s) && lines(u,i+1,s);
            split_line(u,i,b,m,s);
        }
        return;
    }
    let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
    split_line(t,i,b,l,r);
    assert(i<u.bodies@.len()+u.rows@.len());
    let (m,s)=choose |m:Seq<u8>,s:Seq<u8>| #[trigger] line(u,i,b,m,s) && lines(u,i+1,s);
    same_line(t,u,i,b,l,m,r,s);
    same_lines(t,u,i+1,r,j);
}

proof fn plain_at(t:Expected,i:int,j:int,b:Seq<u8>)
    requires lines(t,i,b),0<=i<=j<t.bodies@.len()+t.rows@.len(),
    ensures plain(body_at(t,j)),j>=t.bodies@.len() ==> plain(t.hyp.0@),
    decreases j-i,
{
    let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
    if i<j {plain_at(t,i+1,j,r);}
}

pub proof fn checked_layout(t:Expected)
    requires source(t),crate::file::expanded(t),
    ensures canonical_text(t),
{
    names_clean(t);
    crate::file::inspect_expansion(t);
    let d=choose |d:Seq<crate::conversion::Definition>| #[trigger] crate::file::complete_library(t,d);
    assert forall |i:int| 0<=i<t.bodies@.len() implies ({
        let b=(#[trigger] t.bodies@[i]).0@;
        restore(interior(b))==b
    }) by {
        assert(crate::file::definition_at(t,d,i));
        let v=d[i];
        plain_at(t,0,i,t.source.0@.skip(preamble().len() as int));
        restore_expression(v.arena,t.names@,v.vars,v.root,t.bodies@[i].0@);
    }
    assert forall |i:int| 0<=i<t.rows@.len() implies ({
        let b=(#[trigger] t.rows@[i]).0@;
        restore(interior(b))==b
    }) by {
        assert(crate::file::conclusion(t,d,i));
        let (a,h,e)=choose |a:Seq<App>,h:usize,e:usize| #[trigger] crate::file::conclusion_at(t,d,i,a,h,e);
        plain_at(t,0,i+t.bodies@.len(),t.source.0@.skip(preamble().len() as int));
        restore_expression(a,t.names@,0,e,t.rows@[i].0@);
    }
}

// Slice addresses may differ. All names, labels, bodies, their order
// and the premise are uniquely determined by the source bytes.
pub proof fn same_text(t:Expected,u:Expected)
    requires canonical_text(t),canonical_text(u),t.source.0@==u.source.0@,
    ensures t.bodies@.len()==u.bodies@.len(),t.rows@.len()==u.rows@.len(),
        t.names@.len()==u.names@.len(),t.labels@.len()==u.labels@.len(),t.hyp.0@==u.hyp.0@,
        forall |i:int| 0<=i<t.names@.len() ==> (#[trigger] t.names@[i]).0@==u.names@[i].0@,
        forall |i:int| 0<=i<t.bodies@.len() ==> (#[trigger] t.bodies@[i]).0@==u.bodies@[i].0@,
        forall |i:int| 0<=i<t.rows@.len() ==> (#[trigger] t.rows@[i]).0@==u.rows@[i].0@,
        forall |i:int| 0<=i<t.labels@.len() ==> (#[trigger] t.labels@[i]).0@==u.labels@[i].0@,
{
    let b=t.source.0@.skip(preamble().len() as int);
    let n=t.bodies@.len() as int;
    let m=u.bodies@.len() as int;
    same_lines(t,u,0,b,n);
    same_lines(t,u,0,b,m);
    assert(n==m);
    assert forall |i:int| 0<=i<t.names@.len() implies (#[trigger] t.names@[i]).0@==u.names@[i].0@ by {
        if i>=3 {same_lines(t,u,0,b,i-3);}
        else if i==0 {} else if i==1 {} else {assert(i==2);}
    }
    assert forall |i:int| 0<=i<n implies (#[trigger] t.bodies@[i]).0@==u.bodies@[i].0@ by {
        same_lines(t,u,0,b,i);
    }
    assert forall |i:int| 0<=i<t.rows@.len() implies (#[trigger] t.rows@[i]).0@==u.rows@[i].0@ by {
        same_lines(t,u,0,b,i+n);
    }
    assert forall |i:int| 0<=i<t.labels@.len() implies (#[trigger] t.labels@[i]).0@==u.labels@[i].0@ by {
        same_lines(t,u,0,b,i+n);
    }
}

// At the last fixed definition the source checker compares the exact
// offset. Strip only the suffix after that offset before comparing files.
spec fn prefix_lines(t:Expected,i:int,b:Seq<u8>)->bool
    decreases 126-i,
{
    if i>=126 {b.len()==0}
    else {exists |l:Seq<u8>,r:Seq<u8>| #[trigger] entry(t,i,b,l,r) && prefix_lines(t,i+1,r)}
}

proof fn cut_prefix(t:Expected,i:int,b:Seq<u8>)
    requires canonical_text(t),0<=i<=125,lines(t,i,b),
    ensures ({
        let k=b.len()+GENESIS@.len()-t.source.0@.len();
        &&& 0<=k<=b.len() && prefix_lines(t,i,b.take(k))
    }),
    decreases 125-i,
{
    let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
    let k=b.len()+GENESIS@.len()-t.source.0@.len();
    let a=r.len()+GENESIS@.len()-t.source.0@.len();
    if i<125 {cut_prefix(t,i+1,r);}
    else {assert(a==0 && prefix_lines(t,126,r.take(a)));}
    let p=r.take(a);
    assert(ext_equal(b.take(k),start(t,i)+(l+(seq![36u8,32u8]+(content(t,i)+(seq![32u8,36u8,59u8,10u8]+p))))));
    assert(entry(t,i,b.take(k),l,p));
    assert(exists |label:Seq<u8>,remaining:Seq<u8>|
        #[trigger] entry(t,i,b.take(k),label,remaining) && prefix_lines(t,i+1,remaining));
}

proof fn fixed_part(t:Expected)
    requires canonical_text(t),
    ensures prefix_lines(t,0,GENESIS@.skip(preamble().len() as int)),
{
    let n=preamble().len() as int;
    let b=t.source.0@.skip(n);
    cut_prefix(t,0,b);
    assert(ext_equal(b.take(GENESIS@.len()-n),t.source.0@.take(GENESIS@.len() as int).skip(n)));
}

proof fn same_prefix(t:Expected,u:Expected,i:int,b:Seq<u8>,j:int)
    requires canonical_text(t),canonical_text(u),0<=i<=126,prefix_lines(t,i,b),prefix_lines(u,i,b),i<=j<126,
    ensures t.names@[j+3].0@==u.names@[j+3].0@,t.bodies@[j].0@==u.bodies@[j].0@,
    decreases 126-i,
{
    if i<126 {
        let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] entry(t,i,b,l,r) && prefix_lines(t,i+1,r);
        let (m,s)=choose |m:Seq<u8>,s:Seq<u8>| #[trigger] entry(u,i,b,m,s) && prefix_lines(u,i+1,s);
        same_line(t,u,i,b,l,m,r,s);
        if i<j {same_prefix(t,u,i+1,r,j);}
    }
}

pub proof fn same_genesis(t:Expected,u:Expected)
    requires canonical_text(t),canonical_text(u),
    ensures t.names@.len()>=129,u.names@.len()>=129,t.bodies@.len()>=126,u.bodies@.len()>=126,
        forall |i:int| 0<=i<129 ==> (#[trigger] t.names@[i]).0@==u.names@[i].0@,
        forall |i:int| 0<=i<126 ==> (#[trigger] t.bodies@[i]).0@==u.bodies@[i].0@,
{
    fixed_part(t);
    fixed_part(u);
    let b=GENESIS@.skip(preamble().len() as int);
    assert forall |i:int| 0<=i<129 implies (#[trigger] t.names@[i]).0@==u.names@[i].0@ by {
        if i>=3 {
            same_prefix(t,u,0,b,i-3);
        }
        else if i==0 {} else if i==1 {} else {assert(i==2);}
    }
    assert forall |i:int| 0<=i<126 implies (#[trigger] t.bodies@[i]).0@==u.bodies@[i].0@ by {
        same_prefix(t,u,0,b,i);
    }
}

// A receiver can consume the same suffix as the checker without supplying
// an arena, a second Expected or a derivation of the selected statements.
pub closed spec fn remaining(t:Expected,k:int,b:Seq<u8>)->bool {
    lines(t,126+k,b)
}

proof fn after_prefix(t:Expected,i:int,b:Seq<u8>)
    requires canonical_text(t),0<=i<=125,lines(t,i,b),
    ensures ({
        let k=b.len()+GENESIS@.len()-t.source.0@.len();
        &&& 0<=k<=b.len() && lines(t,126,b.skip(k))
    }),
    decreases 125-i,
{
    let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
    let k=b.len()+GENESIS@.len()-t.source.0@.len();
    let a=r.len()+GENESIS@.len()-t.source.0@.len();
    if i<125 {after_prefix(t,i+1,r);}
    else {assert(a==0);assert(ext_equal(r.skip(a),r));}
    assert(ext_equal(b.skip(k),r.skip(a)));
}

pub proof fn primitive_names(t:Expected)
    requires canonical_text(t),
    ensures t.names@.len()>=129,t.names@[0].0@==seq![111u8,107u8],
        t.names@[1].0@==seq![98u8,97u8,100u8],t.names@[2].0@==seq![98u8,111u8,97u8,114u8,100u8],
{
    assert(ext_equal(OK@,seq![111u8,107u8]));
    assert(ext_equal(BAD@,seq![98u8,97u8,100u8]));
    assert(ext_equal(BOARD@,seq![98u8,111u8,97u8,114u8,100u8]));
}

pub proof fn begin_rows(t:Expected)
    requires canonical_text(t),
    ensures remaining(t,0,t.source.0@.skip(GENESIS@.len() as int)),
        GENESIS@.len()<=t.source.0@.len(),
{
    let n=preamble().len() as int;
    let b=t.source.0@.skip(n);
    after_prefix(t,0,b);
    assert(ext_equal(b.skip(GENESIS@.len()-n),t.source.0@.skip(GENESIS@.len() as int)));
}

pub open spec fn statement(name:Seq<u8>,hyp:Seq<u8>,body:Seq<u8>)->Seq<u8> {
    seq![116u8,104u8,101u8,111u8,114u8,101u8,109u8,32u8]+name
        +seq![58u8,32u8,36u8,32u8]+hyp+seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]
        +body+seq![32u8,36u8,59u8,10u8]
}

// The wire spelling omits the outer parentheses used in Expected.
pub open spec fn literal_board(k:int)->Seq<u8>
    decreases k,
{
    if k<=0 {seq![98u8,111u8,97u8,114u8,100u8]}
    else {literal_board(k-1)+seq![32u8,111u8,107u8]}
}

proof fn premise_text(k:int)
    requires 0<=k,
    ensures premise(k)==seq![40u8,32u8]+literal_board(k),literal_board(k).len()==5+3*k,
    decreases k,
{
    if k==0 {
        assert(ext_equal(BOARD@,literal_board(0)));
    } else {
        premise_text(k-1);
        assert(ext_equal(OK@,seq![111u8,107u8]));
        assert(ext_equal(premise(k),seq![40u8,32u8]+literal_board(k)));
    }
}

pub open spec fn theorems(t:Expected,k:int)->Seq<u8>
    decreases t.rows@.len()-k,
{
    if k<0 || k>=t.rows@.len() {seq![]}
    else {
        statement(t.labels@[k].0@,literal_board(64),interior(t.rows@[k].0@))+theorems(t,k+1)
    }
}

proof fn all_statements(t:Expected,k:int,b:Seq<u8>)
    requires canonical_text(t),t.bodies@.len()==126,0<=k<=t.rows@.len(),remaining(t,k,b),
        interior(t.hyp.0@)==literal_board(64),
    ensures b==theorems(t,k),
    decreases t.rows@.len()-k,
{
    if k==t.rows@.len() {
        assert(b.len()==0);
        assert(ext_equal(b,seq![]));
    } else {
        let i=126+k;
        assert(lines(t,i,b));
        let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
        all_statements(t,k+1,r);
        let s=statement(t.labels@[k].0@,literal_board(64),interior(t.rows@[k].0@));
        assert(ext_equal(b,s+r));
    }
}

// Logical elements only. In the 64-bit accounting a borrowed slice has
// two words and an index has one. The four input views are already live.
pub open spec fn declaration_space(t:Expected)->bool {
    let n=t.names@.len()+t.labels@.len();
    let views=n+t.bodies@.len()+t.rows@.len();
    &&& t.names@.len()==t.bodies@.len()+3 && t.rows@.len()==t.labels@.len()
    &&& views+3==2*n
    &&& payload(t,0)+21*n+195*t.rows@.len()<=t.source.0@.len()+63
    &&& t.source.0@.len()<=16777216 ==> n<=798908 && 32*n<=25565056
        && 16*views+32*n<=51130064
}

spec fn sort_space(n:nat,names:nat,ids:nat,next:nat)->bool {
    &&& names<=n && ids<=n && next<=n
    &&& 16*names+8*(ids+next)<=32*n
}

// Count the names and restored expressions of all declarations after the
// primitives. Each theorem spells the common premise again on the wire.
pub open spec fn payload(t:Expected,i:int)->nat
    recommends 0<=i,t.names@.len()==t.bodies@.len()+3,t.labels@.len()==t.rows@.len(),
    decreases t.bodies@.len()+t.rows@.len()-i,
{
    if i<0 || i>=t.bodies@.len()+t.rows@.len() {0}
    else {
        let j=i-t.bodies@.len();
        let size=if j<0 {t.names@[i+3].0@.len()+t.bodies@[i].0@.len()}
            else {t.labels@[j].0@.len()+t.rows@[j].0@.len()};
        size+payload(t,i+1)
    }
}

proof fn line_bytes(t:Expected,i:int,b:Seq<u8>)
    requires 0<=i<=t.bodies@.len()+t.rows@.len(),lines(t,i,b),
        t.names@.len()==t.bodies@.len()+3,t.labels@.len()==t.rows@.len(),
        interior(t.hyp.0@).len()==197,
    ensures payload(t,i)+21*(t.bodies@.len()+t.rows@.len()-i)
        +195*(if i<t.bodies@.len() {t.rows@.len() as int}
            else {t.bodies@.len()+t.rows@.len()-i})<=b.len(),
    decreases t.bodies@.len()+t.rows@.len()-i,
{
    if i<t.bodies@.len()+t.rows@.len() {
        let (label,rest)=choose |l:Seq<u8>,r:Seq<u8>|
            #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
        line_bytes(t,i+1,rest);
        let x=body_at(t,i);
        assert(x.len()<=interior(x).len()+4);
        if i<t.bodies@.len() {
            assert(label.len()>=14);
            assert(b.len()>=rest.len()+key_at(t,i).len()+x.len()+21);
        } else {
            assert(b.len()>=rest.len()+key_at(t,i).len()+x.len()+216);
        }
    }
}

pub proof fn source_bytes(t:Expected)
    requires source(t),
    ensures t.names@.len()==t.bodies@.len()+3,t.labels@.len()==t.rows@.len(),
        t.hyp.0@.len()==201,
        payload(t,0)+21*t.bodies@.len()+216*t.rows@.len()<=t.source.0@.len(),
{
    premise_text(64);
    assert(ext_equal(interior(t.hyp.0@),literal_board(64)));
    line_bytes(t,0,t.source.0@.skip(preamble().len() as int));
}

// For the unextended profile, the statements exhaust the actual target.
pub proof fn fixed_theorems(t:Expected)
    requires canonical_text(t),t.bodies@.len()==126,
    ensures source(t),t.source.0@==GENESIS@+theorems(t,0),
        t.hyp.0@==seq![40u8,32u8]+literal_board(64)+seq![32u8,41u8],
        t.labels@.len()==t.rows@.len(),t.rows@.len()>0,
{
    premise_text(64);
    assert(ext_equal(interior(t.hyp.0@),literal_board(64)));
    begin_rows(t);
    all_statements(t,0,t.source.0@.skip(GENESIS@.len() as int));
    assert(ext_equal(t.source.0@,GENESIS@+theorems(t,0)));
}

proof fn split_dollar(x:Seq<u8>,y:Seq<u8>,u:Seq<u8>,v:Seq<u8>)
    requires free(x,36),free(y,36),x+(seq![32u8,36u8]+u)==y+(seq![32u8,36u8]+v),
    ensures x==y,u==v,
{
    let sp=seq![32u8];
    assert(free(x+sp,36) && free(y+sp,36));
    assert(ext_equal(x+(seq![32u8,36u8]+u),(x+sp)+(seq![36u8]+u)));
    assert(ext_equal(y+(seq![32u8,36u8]+v),(y+sp)+(seq![36u8]+v)));
    split(x+sp,y+sp,36,u,v);
    assert(ext_equal((x+sp).take(x.len() as int),x));
    assert(ext_equal((y+sp).take(y.len() as int),y));
}

proof fn read_content(x:Seq<u8>,y:Seq<u8>,hyp:Seq<u8>,body:Seq<u8>,r:Seq<u8>,rest:Seq<u8>)
    requires free(x,36),free(y,36),free(hyp,36),free(body,36),
        x+(seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]+(y+(seq![32u8,36u8,59u8,10u8]+r)))
        ==hyp+(seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]+(body+(seq![32u8,36u8,59u8,10u8]+rest))),
    ensures x==hyp,y==body,r==rest,
{
    let sep=seq![32u8,62u8,32u8,36u8,32u8];
    let e=seq![59u8,10u8];
    let u=sep+(y+(seq![32u8,36u8]+(e+r)));
    let v=sep+(body+(seq![32u8,36u8]+(e+rest)));
    assert(ext_equal(x+(seq![32u8,36u8]+u),
        x+(seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]+(y+(seq![32u8,36u8,59u8,10u8]+r)))));
    assert(ext_equal(hyp+(seq![32u8,36u8]+v),
        hyp+(seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8]+(body+(seq![32u8,36u8,59u8,10u8]+rest)))));
    split_dollar(x,hyp,u,v);
    assert(ext_equal(u.skip(5),y+(seq![32u8,36u8]+(e+r))));
    assert(ext_equal(v.skip(5),body+(seq![32u8,36u8]+(e+rest))));
    split_dollar(y,body,e+r,e+rest);
    assert(ext_equal((e+r).skip(2),r));
    assert(ext_equal((e+rest).skip(2),rest));
}

// Separate the eight-byte keyword from the label before inspecting the layout.
proof fn statement_label(name:Seq<u8>,hyp:Seq<u8>,body:Seq<u8>,rest:Seq<u8>)
    ensures ({
        let b=statement(name,hyp,body)+rest;
        let sep=seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8];
        let e=seq![32u8,36u8,59u8,10u8];
        &&& b[0]==116
        &&& b.skip(8)==name+(seq![58u8]+(seq![32u8,36u8,32u8]+(hyp+(sep+(body+(e+rest))))))
    }),
{
    let b=statement(name,hyp,body)+rest;
    let sep=seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8];
    let e=seq![32u8,36u8,59u8,10u8];
    let a=seq![32u8,36u8,32u8]+(hyp+(sep+(body+(e+rest))));
    assert(ext_equal(b.skip(8),name+(seq![58u8]+a)));
}

// The terminal close of a board lies outside the on-disk dollar field.
// Recover it, and exclude delimiters, from the token stream alone.
spec fn printable(b:Seq<u8>)->bool {
    forall |i:int| 0<=i<b.len() ==> 32<=#[trigger] b[i]<=126 && b[i]!=36 && b[i]!=59
}

proof fn name_bytes(t:Expected,id:int)
    requires source(t),0<=id<t.names@.len(),
    ensures printable(t.names@[id].0@),t.names@[id].0@.len()>0,
{
    let b=t.names@[id].0@;
    if id==0 {assert(b==seq![111u8,107u8]);}
    else if id==1 {assert(b==seq![98u8,97u8,100u8]);}
    else if id==2 {assert(b==seq![98u8,111u8,97u8,114u8,100u8]);}
    else {assert(identifier(b));}
    assert forall |i:int| 0<=i<b.len() implies
        32<=#[trigger] b[i]<=126 && b[i]!=36 && b[i]!=59 by {
        if id<3 {
            if i==0 {} else if i==1 {} else if i==2 {} else if i==3 {}
        } else if i>0 {
            assert(letter(b[i]) || 48<=b[i]<=57);
        }
    }
}

proof fn token_suffix(t:Expected,a:Seq<App>,todo:Seq<usize>,b:Seq<u8>)
    requires source(t),spells(a,t.names@,0,b,todo),todo.len()>0,todo.last()==VAR,
    ensures printable(b),b.len()>0,b.last()==41,
        todo.len()>1 ==> b.len()>=3 && b[b.len()-2]==32,
    decreases b.len(),
{
    let n=t.names@;
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,n,0,b,todo,r,u) && spells(a,n,0,r,u);
    let j=todo[0];
    let more=todo.skip(1);
    let name=if j==VAR {seq![]} else {n[a[j as int].id as int].0@};
    let call=j!=VAR && a[j as int].args@.len()>0;
    let front=if j==VAR {seq![41u8]} else if call {seq![40u8,32u8]+name} else {name};
    if j!=VAR {
        name_bytes(t,a[j as int].id as int);
        if call {
            assert forall |i:int| 0<=i<front.len() implies
                32<=#[trigger] front[i]<=126 && front[i]!=36 && front[i]!=59 by {
                if i>=2 {assert(front[i]==name[i-2]);}
                else if i==0 {} else {}
            }
        }
    } else {assert(printable(front));}
    assert(printable(front) && front.len()>0);
    if todo.len()==1 {
        assert(j==VAR);
        assert(u.len()==0 && r.len()==0);
        assert(ext_equal(b,seq![41u8]));
        return;
    }
    assert(more.last()==VAR && more.len()>0);
    assert(u.len()>0 && u.last()==VAR);
    token_suffix(t,a,u,r);
    assert(b==front+(seq![32u8]+r));
    assert(b.last()==r.last());
    if u.len()==1 {
        assert(u[0]==VAR);
        let (v,w)=choose |v:Seq<u8>,w:Seq<usize>| v.len()<r.len()
            && #[trigger] token(a,n,0,r,u,v,w) && spells(a,n,0,v,w);
        assert(w.len()==0 && v.len()==0 && r.len()==1);
    } else {assert(b[b.len()-2]==r[r.len()-2]);}
    assert forall |i:int| 0<=i<b.len() implies
        32<=#[trigger] b[i]<=126 && b[i]!=36 && b[i]!=59 by {
        if i<front.len() {assert(b[i]==front[i]);}
        else if i>front.len() {assert(b[i]==r[i-front.len()-1]);}
    }
}

pub open spec fn board_field(body:Seq<u8>)->bool {
    let wire=interior(body);
    &&& body==seq![40u8,32u8]+wire+seq![32u8,41u8]
    &&& exists |i:int| 0<=i<wire.len() && #[trigger] wire[i]==32
    &&& forall |i:int| 0<=i<wire.len() ==> 32<=#[trigger] wire[i]<=126 && wire[i]!=36 && wire[i]!=59
}

pub proof fn board_bytes(t:Expected,a:Seq<App>,e:usize,b:Seq<u8>)
    requires source(t),e<a.len()<=usize::MAX,a[e as int].id==2,a[e as int].args@.len()==64,
        spells(a,t.names@,0,b,seq![e]),
    ensures board_field(b),interior(t.hyp.0@)==literal_board(64),
        forall |i:int| 0<=i<literal_board(64).len() ==> #[trigger] literal_board(64)[i]!=36,
{
    crate::conversion::formal_marker();
    let (r,u)=choose |r:Seq<u8>,u:Seq<usize>| r.len()<b.len()
        && #[trigger] token(a,t.names@,0,b,seq![e],r,u) && spells(a,t.names@,0,r,u);
    assert(u.len()==65 && u.last()==VAR);
    token_suffix(t,a,u,r);
    assert(b==seq![40u8,32u8]+BOARD@+(seq![32u8]+r));
    assert(b[b.len()-1]==r.last() && b[b.len()-2]==r[r.len()-2]);
    name_bytes(t,2);
    assert(BOARD@.len()==5);
    assert(interior(b)[5]==32);
    assert(ext_equal(b,seq![40u8,32u8]+interior(b)+seq![32u8,41u8]));
    assert forall |i:int| 0<=i<interior(b).len() implies
        32<=#[trigger] interior(b)[i]<=126 && interior(b)[i]!=36 && interior(b)[i]!=59 by {
        if i<5 {assert(interior(b)[i]==BOARD@[i]);}
        else if i>5 {assert(interior(b)[i]==r[i-6]);}
    }
    premise_text(64);
    assert(ext_equal(interior(t.hyp.0@),literal_board(64)));
    plain_at(t,0,t.bodies@.len() as int,t.source.0@.skip(preamble().len() as int));
    body_delimiter(t.hyp.0@);
}

// An application uses only the names at its referenced positions.
// Extra names in the receiving file have no bearing on those positions.
pub(crate) proof fn move_spelling(a:Seq<App>,t:Expected,u:Expected,prior:int,vars:usize,b:Seq<u8>,todo:Seq<usize>)
    requires prior<=129,crate::machine::formed(a,prior,vars as int),canonical_text(t),canonical_text(u),
        spells(a,t.names@,vars,b,todo),
    ensures spells(a,u.names@,vars,b,todo),
    decreases b.len(),
{
    if todo.len()>0 {
        let n=t.names@;
        let (r,v)=choose |r:Seq<u8>,v:Seq<usize>| r.len()<b.len()
            && #[trigger] token(a,n,vars,b,todo,r,v) && spells(a,n,vars,r,v);
        move_spelling(a,t,u,prior,vars,r,v);
        if todo[0]!=VAR && todo[0]>=vars {
            let id=a[todo[0] as int].id as int;
            assert(todo[0]<a.len());
            assert(id<129);
            same_genesis(t,u);
            assert(n[id].0@==u.names@[id].0@);
        }
        join(a,u.names@,vars,b,todo,r,v);
    }
}

pub(crate) proof fn receive_board(t:Expected,u:Expected,k:int,name:Seq<u8>,rest:Seq<u8>,
    a:Seq<App>,e:usize,b:Seq<u8>)
    requires canonical_text(t),canonical_text(u),
        0<=k<u.rows@.len(),k==0 || u.bodies@.len()==126,
        remaining(u,k,statement(name,literal_board(64),interior(b))+rest),
        forall |i:int| 0<=i<name.len() ==> #[trigger] name[i]!=58,
        e<a.len()<=usize::MAX,a[e as int].id==2,a[e as int].args@.len()==64,
        spells(a,t.names@,0,b,seq![e]),
    ensures u.bodies@.len()==126,u.labels@[k].0@==name,
        u.hyp.0@==t.hyp.0@,u.rows@[k].0@==b,remaining(u,k+1,rest),
{
    board_bytes(t,a,e,b);
    read_statement(u,k,name,literal_board(64),interior(b),rest);
}

// Read two complete declarations from the start of the theorem section.
// The source may have been parsed, but no accepted MMB is assumed for it.
pub open spec fn two_statements(first:Seq<u8>,second:Seq<u8>,x:Seq<u8>,y:Seq<u8>)->Seq<u8> {
    GENESIS@+statement(first,literal_board(64),interior(x))
        +statement(second,literal_board(64),interior(y))
}

pub(crate) proof fn read_two(t:Expected,u:Expected,first:Seq<u8>,second:Seq<u8>,
    a:Seq<App>,e:usize,x:Seq<u8>,c:Seq<App>,f:usize,y:Seq<u8>)
    requires canonical_text(t),canonical_text(u),
        u.source.0@==two_statements(first,second,x,y),
        forall |i:int| 0<=i<first.len() ==> #[trigger] first[i]!=58,
        forall |i:int| 0<=i<second.len() ==> #[trigger] second[i]!=58,
        e<a.len()<=usize::MAX,a[e as int].id==2,a[e as int].args@.len()==64,
        f<c.len()<=usize::MAX,c[f as int].id==2,c[f as int].args@.len()==64,
        spells(a,t.names@,0,x,seq![e]),spells(c,t.names@,0,y,seq![f]),
    ensures u.bodies@.len()==126,u.names@.len()==129,u.rows@.len()==2,
        u.labels@[0].0@==first,u.labels@[1].0@==second,
        u.hyp.0@==t.hyp.0@,u.rows@[0].0@==x,u.rows@[1].0@==y,
{
    begin_rows(u);
    let b=statement(first,literal_board(64),interior(x));
    let r=statement(second,literal_board(64),interior(y));
    assert(ext_equal(u.source.0@.skip(GENESIS@.len() as int),b+r));
    receive_board(t,u,0,first,r,a,e,x);
    if u.rows@.len()==1 {
        assert(lines(u,127,r));
        assert(r.len()==0);
    }
    assert(ext_equal(r+Seq::<u8>::empty(),r));
    receive_board(t,u,1,second,seq![],c,f,y);
    if u.rows@.len()>2 {
        assert(lines(u,128,seq![]));
        let (l,w)=choose |l:Seq<u8>,w:Seq<u8>| #[trigger] line(u,128,seq![],l,w) && lines(u,129,w);
        assert(start(u,128).len()==8);
    }
}

// Keep the verified declaration section and labels. The two new bodies
// and the resulting source bytes are the only fields that change.
pub open spec fn replaced(t:Expected,u:Expected,x:Seq<u8>,y:Seq<u8>)->bool {
    &&& t.bodies@.len()==126 && t.labels@.len()==2
    &&& u.names@==t.names@ && u.bodies@==t.bodies@ && u.labels@==t.labels@
    &&& u.hyp.0@==t.hyp.0@ && u.rows@.len()==2
    &&& u.rows@[0].0@==x && u.rows@[1].0@==y
    &&& u.source.0@==two_statements(t.labels@[0].0@,t.labels@[1].0@,x,y)
}

proof fn prepend_definitions(t:Expected,u:Expected,i:int,p:Seq<u8>,b:Seq<u8>)
    requires canonical_text(t),t.bodies@.len()==126,
        u.names@==t.names@,u.bodies@==t.bodies@,
        0<=i<=126,prefix_lines(t,i,p),lines(u,126,b),
        u.source.0@.len()==GENESIS@.len()+b.len(),
    ensures lines(u,i,p+b),
    decreases 126-i,
{
    if i==126 {
        assert(ext_equal(p+b,b));
    } else {
        let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] entry(t,i,p,l,r) && prefix_lines(t,i+1,r);
        prepend_definitions(t,u,i+1,r,b);
        assert(ext_equal(p+b,start(u,i)+(l+(seq![36u8,32u8]+
            (content(u,i)+(seq![32u8,36u8,59u8,10u8]+(r+b)))))));
        if i==125 {assert(r.len()==0);}
        add_line(u,i,p+b,l,r+b);
    }
}

proof fn prepend_statement(u:Expected,j:int,r:Seq<u8>)
    requires u.bodies@.len()==126,0<=j<u.rows@.len()==u.labels@.len(),
        plain(u.hyp.0@),interior(u.hyp.0@)==literal_board(64),
        board_field(u.rows@[j].0@),lines(u,127+j,r),
    ensures lines(u,126+j,statement(u.labels@[j].0@,literal_board(64),interior(u.rows@[j].0@))+r),
{
    let i=126+j;
    let s=u.rows@[j].0@;
    let name=u.labels@[j].0@;
    let l=name+seq![58u8,32u8];
    let b=statement(name,literal_board(64),interior(s))+r;
    assert forall |k:int| 0<=k<s.len() implies
        32<=#[trigger] s[k]<=126 && s[k]!=36 && s[k]!=59 by {
        if k<2 {if k==0 {}}
        else if k<s.len()-2 {assert(s[k]==interior(s)[k-2]);}
        else if k==s.len()-2 {}
    }
    assert(plain(s));
    assert(ext_equal(b,start(u,i)+(l+(seq![36u8,32u8]+(content(u,i)+(seq![32u8,36u8,59u8,10u8]+r))))));
    add_line(u,i,b,l,r);
}

pub(crate) proof fn write_two(t:Expected,u:Expected,a:Seq<App>,e:usize,x:Seq<u8>,
    c:Seq<App>,f:usize,y:Seq<u8>)
    requires canonical_text(t),replaced(t,u,x,y),
        e<a.len()<=usize::MAX,a[e as int].id==2,a[e as int].args@.len()==64,
        f<c.len()<=usize::MAX,c[f as int].id==2,c[f as int].args@.len()==64,
        spells(a,t.names@,0,x,seq![e]),spells(c,t.names@,0,y,seq![f]),
    ensures canonical_text(u),
        forall |i:int| 0<=i<t.labels@[0].0@.len() ==> #[trigger] t.labels@[0].0@[i]!=58,
        forall |i:int| 0<=i<t.labels@[1].0@.len() ==> #[trigger] t.labels@[1].0@[i]!=58,
{
    board_bytes(t,a,e,x);
    board_bytes(t,c,f,y);
    plain_at(t,0,126,t.source.0@.skip(preamble().len() as int));
    let left=statement(t.labels@[0].0@,literal_board(64),interior(x));
    let right=statement(t.labels@[1].0@,literal_board(64),interior(y));
    let b=left+right;
    prepend_statement(u,1,seq![]);
    assert(ext_equal(right+Seq::<u8>::empty(),right));
    prepend_statement(u,0,right);
    fixed_part(t);
    let n=preamble().len() as int;
    let p=GENESIS@.skip(n);
    prepend_definitions(t,u,0,p,b);
    source_bytes(t);
    cut_prefix(t,0,t.source.0@.skip(n));
    assert(n<=GENESIS@.len());
    assert(ext_equal(u.source.0@.take(GENESIS@.len() as int),GENESIS@));
    assert(ext_equal(u.source.0@.take(n),t.source.0@.take(n)));
    assert(ext_equal(u.source.0@.skip(n),p+b));
    assert(source(u));
    assert forall |j:int| 0<=j<u.rows@.len() implies ({
        let z=(#[trigger] u.rows@[j]).0@;
        restore(interior(z))==z
    }) by {
        if j==0 {assert(spaced(interior(x)));}
        else {assert(j==1 && spaced(interior(y)));}
    }
    no_delimiters(t.labels@[0].0@);
    no_delimiters(t.labels@[1].0@);
}

// A complete file may reuse the fixed definitions, but its labels must
// also be distinct across pairs. Each pair is already a canonical file.
pub open spec fn at_pair(u:Expected,p:Expected,i:int)->bool {
    &&& canonical_text(p) && p.bodies@.len()==126 && p.rows@.len()==2
    &&& 0<=i && 2*i+1<u.rows@.len() && 2*i+1<u.labels@.len()
    &&& u.labels@[2*i].0@==p.labels@[0].0@ && u.labels@[2*i+1].0@==p.labels@[1].0@
    &&& u.rows@[2*i].0@==p.rows@[0].0@ && u.rows@[2*i+1].0@==p.rows@[1].0@
}

proof fn write_tail(u:Expected,j:int)
    requires u.bodies@.len()==126,0<=j<=u.rows@.len()==u.labels@.len(),
        plain(u.hyp.0@),interior(u.hyp.0@)==literal_board(64),
        forall |k:int| 0<=k<u.rows@.len() ==> board_field(#[trigger] u.rows@[k].0@),
    ensures lines(u,126+j,theorems(u,j)),
    decreases u.rows@.len()-j,
{
    if j<u.rows@.len() {
        write_tail(u,j+1);
        prepend_statement(u,j,theorems(u,j+1));
    }
}

// Each pair already separates its labels from the same 129 fixed names.
// Only label-to-label collisions remain for the producer to rule out.
proof fn joined_names(t:Expected,u:Expected,parts:Seq<Expected>)
    requires canonical_text(t),t.bodies@.len()==126,u.names@==t.names@,
        u.labels@.len()==2*parts.len(),unique_names(u.labels@),
        forall |i:int| 0<=i<parts.len() ==> at_pair(u,#[trigger] parts[i],i),
    ensures unique_names(u.names@+u.labels@),
{
    let n=u.names@.len() as int;
    let all=u.names@+u.labels@;
    assert(n==129);
    assert forall |i:int,j:int| 0<=i<j<all.len() implies
        #[trigger] all[i].0@!=#[trigger] all[j].0@ by {
        if j<n {
            assert(t.names@[i].0@!=t.names@[j].0@);
        } else if i>=n {
            assert(u.labels@[i-n].0@!=u.labels@[j-n].0@);
        } else {
            let k=j-n;
            let p=parts[k/2];
            assert(at_pair(u,p,k/2));
            same_genesis(t,p);
            assert(p.names@.len()==n && p.labels@.len()==2);
            assert(all[i].0@==p.names@[i].0@);
            assert(all[j].0@==p.labels@[k%2].0@);
            let local=p.names@+p.labels@;
            assert(local[i].0@!=local[n+k%2].0@);
        }
    }
}

pub(crate) proof fn write_many(t:Expected,u:Expected,parts:Seq<Expected>)
    requires canonical_text(t),t.bodies@.len()==126,
        u.names@==t.names@,u.bodies@==t.bodies@,u.hyp.0@==t.hyp.0@,
        0<u.rows@.len()==2*parts.len(),u.labels@.len()==u.rows@.len(),
        unique_names(u.labels@),
        u.source.0@==GENESIS@+theorems(u,0),
        forall |i:int| 0<=i<parts.len() ==> at_pair(u,#[trigger] parts[i],i),
        forall |k:int| 0<=k<u.rows@.len() ==> board_field(#[trigger] u.rows@[k].0@),
    ensures canonical_text(u),
{
    joined_names(t,u,parts);
    assert forall |j:int| 0<=j<u.labels@.len() implies identifier(#[trigger] u.labels@[j].0@) by {
        let p=parts[j/2];
        assert(at_pair(u,p,j/2));
        assert(u.labels@[j].0@==p.labels@[j%2].0@);
        assert(identifier(p.labels@[j%2].0@));
    }
    write_named(t,u);
}

proof fn write_named(t:Expected,u:Expected)
    requires canonical_text(t),t.bodies@.len()==126,
        u.names@==t.names@,u.bodies@==t.bodies@,u.hyp.0@==t.hyp.0@,
        0<u.rows@.len()==u.labels@.len(),unique_names(u.names@+u.labels@),
        u.source.0@==GENESIS@+theorems(u,0),
        forall |j:int| 0<=j<u.labels@.len() ==> identifier(#[trigger] u.labels@[j].0@),
        forall |k:int| 0<=k<u.rows@.len() ==> board_field(#[trigger] u.rows@[k].0@),
    ensures canonical_text(u),
{
    fixed_theorems(t);
    plain_at(t,0,126,t.source.0@.skip(preamble().len() as int));
    assert(ext_equal(interior(t.hyp.0@),literal_board(64)));
    write_tail(u,0);
    fixed_part(t);
    let n=preamble().len() as int;
    let p=GENESIS@.skip(n);
    prepend_definitions(t,u,0,p,theorems(u,0));
    cut_prefix(t,0,t.source.0@.skip(n));
    assert(n<=GENESIS@.len());
    assert(ext_equal(u.source.0@.take(GENESIS@.len() as int),GENESIS@));
    assert(ext_equal(u.source.0@.take(n),t.source.0@.take(n)));
    assert(ext_equal(u.source.0@.skip(n),p+theorems(u,0)));
    assert(source(u));
    assert forall |j:int| 0<=j<u.rows@.len() implies ({
        let z=(#[trigger] u.rows@[j]).0@;
        restore(interior(z))==z
    }) by {
        let b=u.rows@[j].0@;
        assert(board_field(b));
        assert(spaced(interior(b)));
    }
}

// Check this once on the fixed library. The shortest generated label
// has 12 bytes, so no row can shadow any of the 129 original names.
pub open spec fn short_names(t:Expected)->bool {
    &&& t.names@.len()==129
    &&& forall |i:int| 0<=i<129 ==> (#[trigger] t.names@[i]).0@.len()<=11
}

pub open spec fn row_stem(s:Seq<u8>)->bool {
    &&& 6<=s.len()<=78 && s[0]==114
    &&& forall |j:int| 0<=j<s.len() ==> 97<=#[trigger] s[j]<=122 || 48<=s[j]<=57
}

proof fn row_label(s:Seq<u8>,tail:Seq<u8>)
    requires row_stem(s),tail==crate::WITNESS@ || tail==crate::SOUND@,
    ensures identifier(s+tail),12<=(s+tail).len()<=86,crate::suffix(s+tail,tail)==Some(s),
{
    let l=s+tail;
    assert(l[0]==s[0]);
    assert forall |j:int| 1<=j<l.len() implies letter(#[trigger] l[j]) || 48<=l[j]<=57 by {
        if j<s.len() {assert(l[j]==s[j]);}
        else {
            let k=j-s.len();
            assert(l[j]==tail[k]);
            if k==0 {} else if k==1 {} else if k==2 {} else if k==3 {}
            else if k==4 {} else if k==5 {} else if k==6 {}
        }
    }
    assert(ext_equal(l.take(s.len() as int),s));
    assert(ext_equal(l.skip(s.len() as int),tail));
}

pub(crate) proof fn write_row(t:Expected,u:Expected,s:Seq<u8>)
    requires canonical_text(t),t.bodies@.len()==126,short_names(t),row_stem(s),
        u.names@==t.names@,u.bodies@==t.bodies@,u.hyp.0@==t.hyp.0@,
        u.rows@.len()==2,u.labels@.len()==2,
        u.labels@[0].0@==s+crate::WITNESS@,u.labels@[1].0@==s+crate::SOUND@,
        u.source.0@==GENESIS@+theorems(u,0),
        board_field(u.rows@[0].0@),board_field(u.rows@[1].0@),
    ensures canonical_text(u),crate::pairing(u.labels@)==Some(None),
{
    row_label(s,crate::WITNESS@);
    row_label(s,crate::SOUND@);
    let labels=u.labels@;
    let all=u.names@+labels;
    assert forall |i:int,j:int| 0<=i<j<all.len() implies
        #[trigger] all[i].0@!=#[trigger] all[j].0@ by {
        if j<129 {assert(t.names@[i].0@!=t.names@[j].0@);}
        else {
            if j==129 {assert(all[j].0@==labels[0].0@);}
            else {assert(all[j].0@==labels[1].0@);}
            if i<129 {assert(t.names@[i].0@.len()<=11);}
            else {assert(i==129 && all[i].0@==labels[0].0@);}
        }
    }
    assert forall |i:int| 0<=i<2 implies identifier(#[trigger] labels[i].0@) by {if i==0 {}}
    assert forall |i:int| 0<=i<2 implies board_field(#[trigger] u.rows@[i].0@) by {if i==0 {}}
    write_named(t,u);
    let last=labels[1].0@;
    assert(last.last()==100);
    assert(last.skip(last.len()-8).last()==100);
    assert(crate::WITNESS@.last()==115);
    assert(crate::suffix(last,crate::WITNESS@)==None::<Seq<u8>>);
    reveal_with_fuel(crate::pairing,3);
    assert(crate::pairing(labels.take(1))==Some(Some(s)));
}

// A definition at this offset would start with 'd'. The initial 't'
// therefore also excludes extra definitions before the very first row.
pub proof fn read_statement(t:Expected,k:int,name:Seq<u8>,hyp:Seq<u8>,body:Seq<u8>,rest:Seq<u8>)
    requires canonical_text(t),0<=k<t.rows@.len(),k==0 || t.bodies@.len()==126,
        remaining(t,k,statement(name,hyp,body)+rest),
        forall |i:int| 0<=i<name.len() ==> #[trigger] name[i]!=58,
        forall |i:int| 0<=i<hyp.len() ==> #[trigger] hyp[i]!=36,
        forall |i:int| 0<=i<body.len() ==> #[trigger] body[i]!=36,
        exists |j:int| 0<=j<body.len() && #[trigger] body[j]==32,
    ensures t.bodies@.len()==126,t.labels@[k].0@==name,
        hyp==literal_board(64),t.hyp.0@==seq![40u8,32u8]+hyp+seq![32u8,41u8],
        t.rows@[k].0@==seq![40u8,32u8]+body+seq![32u8,41u8],
        remaining(t,k+1,rest),
{
    let i=126+k;
    let b=statement(name,hyp,body)+rest;
    assert(lines(t,i,b));
    let (l,r)=choose |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r);
    split_line(t,i,b,l,r);
    statement_label(name,hyp,body,rest);
    assert(t.bodies@.len()==126);
    let x=interior(t.hyp.0@);
    let y=interior(t.rows@[k].0@);
    let sep=seq![32u8,36u8,32u8,62u8,32u8,36u8,32u8];
    let e=seq![32u8,36u8,59u8,10u8];
    let a=seq![32u8,36u8,32u8]+(hyp+(sep+(body+(e+rest))));
    split(key_at(t,i),name,58,tail(t,i,r),a);
    body_delimiter(t.hyp.0@);
    body_delimiter(t.rows@[k].0@);
    assert(ext_equal(tail(t,i,r).skip(3),x+(sep+(y+(e+r)))));
    assert(ext_equal(a.skip(3),hyp+(sep+(body+(e+rest)))));
    read_content(x,y,hyp,body,r,rest);
    premise_text(64);
    assert(ext_equal(interior(t.hyp.0@),literal_board(64)));
    assert(spaced(body));
}

proof fn add_line(t:Expected,i:int,b:Seq<u8>,label:Seq<u8>,rest:Seq<u8>)
    requires i<t.bodies@.len()+t.rows@.len(),line(t,i,b,label,rest),
    ensures lines(t,i+1,rest) ==> lines(t,i,b),
{
    if lines(t,i+1,rest) {
        assert(exists |l:Seq<u8>,r:Seq<u8>| #[trigger] line(t,i,b,l,r) && lines(t,i+1,r));
    }
}
}

// Parentheses surrounding a whole application are internal to the target
// table. The outer pair disappears between the two MM0 dollar delimiters.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> plain(x.0@) && old(b).0@==interior(x.0@)+final(b).0@,
))]
fn expression(b: &mut Cursor, x: Cursor) -> Check<()> {
    let n = x.0.len();
    // At most the outer "( " and " )" can be absent on the wire.
    if n == 0 || (n > 4 && n - 4 > b.0.len()) {
        return Err(MATCH);
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0<n==x.0.len(),j<=n,n<=b.0.len()+4,
            forall |i:int| 0<=i<j ==> 32<=#[trigger] x.0@[i]<=126 && x.0@[i]!=36 && x.0@[i]!=59,
        decreases n-j,
    ))]
    while j < n {
        let c = x.0[j];
        if c < 32 || c > 126 || c == b'$' || c == b';' {
            return Err(MATCH);
        }
        j += 1;
    }
    if n >= 5 && x.0[0] == b'(' {
        if x.0[1] != b' ' || x.0[n - 2] != b' ' || x.0[n - 1] != b')' {
            return Err(MATCH);
        }
        let mut c = x;
        c.take(2)?;
        let data = c.take(n - 4)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(data@,x.0@.subrange(2,n-2)));}
        eat(b, data)
    } else {
        eat(b, x.0)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> old(b).0@==preamble()+final(b).0@,
))]
fn check_header(b: &mut Cursor) -> Check<()> {
    eat(
        b,
        b"provable sort prop;\nsort bit;\nterm ok: bit;\nterm bad: bit;\nterm board ",
    )?;
    parameters(b, 2)?;
    eat(b, b": bit): prop;\n")?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(old(b).0@,preamble()+b.0@));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> primitives(names@),
))]
fn check_primitives(names: &[Cursor]) -> Check<()> {
    if names.len() < 3 {
        return Err(MATCH);
    }
    let mut ok = names[0];
    let mut bad = names[1];
    let mut board = names[2];
    eat(&mut ok, &OK)?;
    eat(&mut bad, &BAD)?;
    eat(&mut board, &BOARD)?;
    if !ok.0.is_empty() || !bad.0.is_empty() || !board.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(names@[0].0@,OK@));
        assert(ext_equal(names@[1].0@,BAD@));
        assert(ext_equal(names@[2].0@,BOARD@));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> s@!=reserved@ && (prefix && s.len()>=reserved.len()
        ==> s@.take(reserved@.len() as int)!=reserved@),
))]
fn distinct(s: &[u8], reserved: &[u8], prefix: bool) -> Check<()> {
    if s.len() < reserved.len() || (!prefix && s.len() != reserved.len()) {
        return Ok(());
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=reserved.len()<=s.len(),
        decreases reserved.len()-j,
    ))]
    while j < reserved.len() {
        if s[j] != reserved[j] {
            #[cfg(verus_keep_ghost)]
            proof! {assert(s@.take(reserved@.len() as int)[j as int]!=reserved@[j as int]);}
            return Ok(());
        }
        j += 1;
    }
    Err(MATCH)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r==letter(c),
))]
fn is_letter(c: u8) -> bool {
    (b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z') || c == b'_'
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> identifier(s@),
))]
fn check_identifier(s: &[u8]) -> Check<()> {
    if s.is_empty() || !is_letter(s[0]) {
        return Err(MATCH);
    }
    // A borrow wire such as b1w0 must remain distinct from a formal b1.
    let mut another_letter = false;
    let mut j = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1<=j<=s.len(),letter(s@[0]),
            forall |k:int| 1<=k<j ==> letter(#[trigger] s@[k]) || 48<=s@[k]<=57,
            another_letter ==> exists |k:int| 1<=k<j && letter(#[trigger] s@[k]),
        decreases s.len()-j,
    ))]
    while j < s.len() {
        let c = s[j];
        if is_letter(c) {
            another_letter = true;
            #[cfg(verus_keep_ghost)]
            proof! {assert(exists |k:int| 1<=k<j+1 && letter(#[trigger] s@[k]));}
        } else if c < b'0' || c > b'9' {
            return Err(MATCH);
        }
        j += 1;
    }
    if s[0] == b'b' && !another_letter {
        return Err(MATCH);
    }
    distinct(s, b"_", false)?;
    distinct(s, &OK, false)?;
    distinct(s, &BAD, false)?;
    distinct(s, &BOARD, false)?;
    distinct(s, b"prop", false)?;
    distinct(s, b"bit", false)?;
    distinct(s, b"f", false)?;
    distinct(s, b"t", false)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> before(a@, b@),
))]
fn check_before(a: &[u8], b: &[u8]) -> Check<()> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=a.len(),i<=b.len(),
            forall |j:int| 0<=j<i ==> #[trigger] a@[j]==b@[j],
        decreases a.len()-i,
    ))]
    while i < a.len() && i < b.len() && a[i] == b[i] {
        i += 1;
    }
    if i == b.len() || (i < a.len() && a[i] >= b[i]) {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(first_difference(a@,b@,i as int));}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> unique_names(names@),
))]
fn check_order(names: &[Cursor], order: &[usize]) -> Check<()> {
    if order.len() != names.len() {
        return Err(MATCH);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant order.len()==names.len()<=usize::MAX,ordered(names@,order@,i as int),
        decreases order.len()-i,
    ))]
    while i < order.len() {
        let id = order[i];
        if id >= names.len() {
            return Err(MATCH);
        }
        if i > 0 {
            check_before(names[order[i - 1]].0, names[id].0)?;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {complete_order(names@,order@);}
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> hyp.0@==premise(64)+seq![32u8,41u8],
))]
fn check_premise(hyp: Cursor) -> Check<()> {
    let mut b = hyp;
    eat(&mut b, &[b'(', b' '])?;
    eat(&mut b, &BOARD)?;
    let mut k = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=64,hyp.0@==premise(k as int)+b.0@,
        decreases 64-k,
    ))]
    while k < 64 {
        eat(&mut b, &[b' '])?;
        eat(&mut b, &OK)?;
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(hyp.0@,premise(k+1)+b.0@));}
        k += 1;
    }
    eat(&mut b, &[b' ', b')'])?;
    if !b.0.is_empty() {
        return Err(MATCH);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(hyp.0@,premise(64)+seq![32u8,41u8]));}
    Ok(())
}

impl Expected<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i<self.bodies@.len()+self.rows@.len(),self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> old(b).0@==start(*self,i as int)+final(b).0@,
    ))]
    fn check_start(&self, b: &mut Cursor, i: usize) -> Check<()> {
        let n = self.bodies.len();
        if i < n {
            eat(b, &[b'd', b'e', b'f', b' '])?;
            eat(b, self.names[i + 3].0)?;
            eat(b, &[b' '])?;
        } else {
            eat(b, &[b't', b'h', b'e', b'o', b'r', b'e', b'm', b' '])?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(old(b).0@,start(*self,i as int)+b.0@));}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i<self.bodies@.len()+self.rows@.len(),self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> separate(*self,i as int) && old(b).0@==content(*self,i as int)+final(b).0@,
    ))]
    fn check_content(&self, b: &mut Cursor, i: usize) -> Check<()> {
        let n = self.bodies.len();
        if i < n {
            expression(b, self.bodies[i])?;
        } else {
            expression(b, self.hyp)?;
            eat(b, &[b' ', b'$', b' ', b'>', b' ', b'$', b' '])?;
            expression(b, self.rows[i - n])?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(old(b).0@,content(*self,i as int)+b.0@));}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i<self.bodies@.len()+self.rows@.len(),self.bodies@.len()+3==self.names@.len()<=usize::MAX,
        ensures r.is_ok() ==> (lines(*self,i+1,final(b).0@) ==> lines(*self,i as int,old(b).0@)),
    ))]
    fn check_line(&self, b: &mut Cursor, i: usize) -> Check<()> {
        self.check_start(b, i)?;
        let _tag = self.label(b, i)?;
        eat(b, &[b'$', b' '])?;
        self.check_content(b, i)?;
        eat(b, &[b' ', b'$', b';', b'\n'])?;
        // Term 128 is the last fixed definition (three primitives precede it).
        if i == 125 && self.source.0.len().checked_sub(b.0.len()) != Some(GENESIS.len()) {
            return Err(MATCH);
        }
        #[cfg(verus_keep_ghost)]
        proof! {add_line(*self,i as int,old(b).0@,_tag@,b.0@);}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> source(*self) && unique_names(self.names@) && fixed(*self)
            && declaration_space(*self)
            && unique_names(self.labels@)
            && self.names.len()==3+self.bodies.len() && self.rows.len()==self.labels.len()
            && r.unwrap().len()==self.names.len()+self.labels.len()
            && payload(*self,0)+21*r.unwrap().len()+195*self.rows.len()<=self.source.0.len()+63
            && (self.source.0.len()<=16777216 ==> r.unwrap().len()<=798908),
    ))]
    pub fn check_source(&self) -> Check<Vec<usize>> {
        let n = self.bodies.len();
        if self.rows.is_empty() || self.rows.len() != self.labels.len() {
            return Err(MATCH);
        }
        if self.names.len() < 3 || n != self.names.len() - 3 || self.rows.len() > usize::MAX - n {
            return Err(MATCH);
        }
        let total = n + self.rows.len();
        if self.names.len() < 129 {
            return Err(MATCH);
        }
        let mut after = self.source;
        eat(&mut after, GENESIS)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.source.0@.take(GENESIS@.len() as int),GENESIS@));
            assert(fixed(*self));
        }
        let mut b = self.source;
        check_primitives(self.names)?;
        check_premise(self.hyp)?;
        check_header(&mut b)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let len=preamble().len() as int;
            assert(ext_equal(self.source.0@.take(len),preamble()));
            assert(ext_equal(self.source.0@.skip(len),b.0@));
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i<=total,total==self.bodies@.len()+self.rows@.len(),
                self.names@.len()==self.bodies@.len()+3,self.names@.len()<=usize::MAX,
                lines(*self,i as int,b.0@) ==>
                    lines(*self,0,self.source.0@.skip(preamble().len() as int)),
            decreases total-i,
        ))]
        while i < total {
            self.check_line(&mut b, i)?;
            i += 1;
        }
        if !b.0.is_empty() {
            return Err(MATCH);
        }
        // External layouts can reuse the same slice in many positions.
        // Bind every occurrence to source bytes before rescanning or sorting.
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(lines(*self,i as int,b.0@));
            premise_text(64);
            assert(ext_equal(interior(self.hyp.0@),literal_board(64)));
            line_bytes(*self,0,self.source.0@.skip(preamble().len() as int));
            assert(payload(*self,0)+21*self.bodies.len()+216*self.rows.len()<=self.source.0.len());
            // No sort storage has been allocated on any earlier rejection.
            assert(declaration_space(*self));
        }
        let ids = declarations(*self)?;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant k<=self.labels.len(),declaration_space(*self),
                sort_space(self.names@.len()+self.labels@.len(),0,ids@.len(),0),
                forall |i:int| 0<=i<k ==> identifier(#[trigger] self.labels@[i].0@),
            decreases self.labels.len()-k,
        ))]
        while k < self.labels.len() {
            check_identifier(self.labels[k].0)?;
            k += 1;
        }
        let mut j = 3usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant 3<=j<=self.names@.len(),declaration_space(*self),
                sort_space(self.names@.len()+self.labels@.len(),0,ids@.len(),0),
                forall |k:int| 3<=k<j ==> identifier(#[trigger] self.names@[k].0@),
            decreases self.names@.len()-j,
        ))]
        while j < self.names.len() {
            check_identifier(self.names[j].0)?;
            j += 1;
        }
        Ok(ids)
    }
}

// A bottom-up merge constructs a candidate order. Only check_order below
// establishes uniqueness, including collisions between defs and theorems.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> unique_names(names@) && r.unwrap().len()==names.len(),
))]
fn order(names: &[Cursor]) -> Check<Vec<usize>> {
    let mut ids = Vec::new();
    let mut next = Vec::new();
    let n = names.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant n==names.len(),next.len()==0,
            sort_space(n as nat,names@.len(),ids@.len(),next@.len()),
        decreases n-ids.len(),
    ))]
    while ids.len() < n {
        let id = ids.len();
        ids.push(id);
    }
    let mut width = 1usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant width>0, n==names.len(),ids.len()==n,width>1 ==> next.len()==n,
            sort_space(n as nat,names@.len(),ids@.len(),next@.len()),
        decreases n-width,
    ))]
    while width < n {
        let mut start = 0;
        next.clear();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant start<=n, width>0, n==names.len(),ids.len()==n,next.len()==start,
                sort_space(n as nat,names@.len(),ids@.len(),next@.len()),
            decreases n-start,
        ))]
        while start < n {
            let mid = start + core::cmp::min(width, n - start);
            let end = mid + core::cmp::min(width, n - mid);
            let mut i = start;
            let mut j = mid;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant i<=mid<=j<=end<=n,n==names.len(),ids.len()==n,next.len()+mid==i+j,
                    sort_space(n as nat,names@.len(),ids@.len(),next@.len()),
                decreases (mid-i)+(end-j),
            ))]
            while i < mid || j < end {
                let take_left = if i == mid {
                    false
                } else if j == end {
                    true
                } else {
                    let a = *ids.get(i).ok_or(MATCH)?;
                    let b = *ids.get(j).ok_or(MATCH)?;
                    check_before(names.get(a).ok_or(MATCH)?.0, names.get(b).ok_or(MATCH)?.0).is_ok()
                };
                if take_left {
                    next.push(*ids.get(i).ok_or(MATCH)?);
                    i += 1;
                } else {
                    next.push(*ids.get(j).ok_or(MATCH)?);
                    j += 1;
                }
            }
            start = end;
        }
        let temp = ids;
        ids = next;
        next = temp;
        width += core::cmp::min(width, n - width);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(sort_space(n as nat,names@.len(),ids@.len(),next@.len()));
        // Both index vectors are still live even when check_order rejects a duplicate.
        assert(n>=2 ==> 16*names.len()+8*(ids.len()+next.len())==32*n);
    }
    check_order(names, &ids)?;
    Ok(ids)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires declaration_space(t),lines(t,0,t.source.0@.skip(preamble().len() as int)),
    ensures r.is_ok() ==> unique_names(t.names@ + t.labels@)
        && unique_names(t.names@) && unique_names(t.labels@)
        && r.unwrap().len()==t.names.len()+t.labels.len(),
))]
fn declarations(t: Expected) -> Check<Vec<usize>> {
    let mut names = Vec::new();
    if t.names.len() > usize::MAX - t.labels.len() {
        return Err(LIMIT);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=t.names.len(),names@ == t.names@.take(i as int),
            sort_space(t.names@.len()+t.labels@.len(),names@.len(),0,0),
        decreases t.names.len()-i,
    ))]
    while i < t.names.len() {
        names.push(t.names[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(names@,t.names@.take(i+1)));}
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(ext_equal(names@,t.names@));}
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j<=t.labels.len(),names@ == t.names@+t.labels@.take(j as int),
            sort_space(t.names@.len()+t.labels@.len(),names@.len(),0,0),
        decreases t.labels.len()-j,
    ))]
    while j < t.labels.len() {
        names.push(t.labels[j]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(names@,t.names@+t.labels@.take(j+1)));}
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(names.len()==t.names@.len()+t.labels@.len());
        assert(t.source.0.len()<=16777216 ==> 32*names.len()<=25565056);
    }
    let ids = order(&names)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(names@,t.names@+t.labels@));
        assert forall |i:int,j:int| 0<=i<j<t.names@.len() implies
            #[trigger] t.names@[i].0@!=#[trigger] t.names@[j].0@ by {
                assert(names@[i].0@!=names@[j].0@);
            }
        assert forall |i:int,j:int| 0<=i<j<t.labels@.len() implies
            #[trigger] t.labels@[i].0@!=#[trigger] t.labels@[j].0@ by {
                assert(names@[t.names@.len()+i].0@!=names@[t.names@.len()+j].0@);
            }
    }
    Ok(ids)
}
