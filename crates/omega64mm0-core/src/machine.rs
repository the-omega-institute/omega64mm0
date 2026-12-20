//! State transitions for the stripped selector proof stream.
//! No declaration can start from an earlier statement.
extern crate alloc;
use crate::conversion::{self, App, Entry, VAR};
use crate::reader::{Cursor, CODE};
#[cfg(verus_keep_ghost)]
use crate::unify::{accepts, ordered};
use crate::unify::{arguments, unify, CAP, LIMIT, MATCH};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use Entry::*;

type Check<T> = Result<T, &'static str>;

#[derive(Default)]
pub struct State {
    pub arena: Vec<App>,
    pub stack: Vec<Entry>,
    pub heap: Vec<Entry>,
    pub hyp: Option<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn arity(t: usize) -> int {
    if t<2 {0} else if t==2 || 25<=t<89 {64} else if 113<=t<129 {4} else {2}
}

pub open spec fn fresh(s: State) -> bool {
    s.arena@.len()==0 && s.stack@.len()==0 && s.heap@.len()==0 && s.hyp.is_none()
}

// A canonical Ref reads a declaration-local index. The first command
// of a theorem has no such index, even when its allocation is reused.
pub open spec fn stale_ref(b:Seq<u8>,entries:nat)->bool {
    &&& crate::reader::canonical(b)
    &&& b[0]%64==0x12
    &&& crate::reader::operand(b)>=entries
}

// On a stale reference the dispatch guard wins if there is no fuel.
// A reference command costs one step regardless of its encoded width.
pub open spec fn ref_failure<T>(r:Result<T,&'static str>,before:usize,after:usize)->bool {
    if before==0 {
        r==Err::<T,&'static str>(LIMIT) && after==0
    } else {
        r==Err::<T,&'static str>("MMB stale reference") && after+1==before
    }
}

pub open spec fn slots(s: State) -> nat {
    s.arena@.len() + s.stack@.len() + s.heap@.len()
}

pub open spec fn arguments_len(a: Seq<App>) -> nat
    decreases a.len(),
{
    if a.len()==0 {0} else {arguments_len(a.drop_last()) + a.last().args@.len()}
}

pub use counting::expr_count;

// Each stored reference consumes one Expr. Expanding a conversion produces
// obligations, which cannot become arguments of an application.
pub open spec fn retained(s: State) -> nat {
    arguments_len(s.arena@) + expr_count(s.stack@)
}

pub open spec fn tags(b:Seq<u8>) -> int {
    crate::unify::commands(b,b.len() as int)
}

pub mod counting {
    use super::*;
    pub open spec fn expr_count(z: Seq<Entry>) -> nat
        decreases z.len(),
    {
        if z.len()==0 {0} else {
            expr_count(z.drop_last()) + if matches!(z.last(),Expr(_)) {1nat} else {0nat}
        }
    }
    pub(super) broadcast proof fn expr_push(z:Seq<Entry>,e:Entry)
        ensures #[trigger] expr_count(z.push(e))==expr_count(z)+(if matches!(e,Expr(_)) {1nat} else {0nat}),
    {
        assert(ext_equal(z.push(e).drop_last(),z));
    }
}

broadcast use counting::expr_push;

spec fn is_expr(e:Entry)->bool {
    matches!(e,Expr(_))
}

proof fn expr_suffix(z:Seq<Entry>, base:int)
    requires 0<=base<=z.len(),
        forall |i:int| base<=i<z.len() ==> is_expr(#[trigger] z[i]),
    ensures expr_count(z)==expr_count(z.take(base))+z.len()-base,
    decreases z.len()-base,
{
    if base==z.len() {
        assert(ext_equal(z,z.take(base)));
    } else {
        assert(is_expr(z[z.len()-1]));
        let rest=z.drop_last();
        assert forall |i:int| base<=i<rest.len() implies is_expr(#[trigger] rest[i]) by {
            assert(rest[i]==z[i]);
        }
        expr_suffix(rest,base);
        assert(ext_equal(rest.take(base),z.take(base)));
    }
}

proof fn empty_args(a:Seq<App>)
    requires forall |i:int| 0<=i<a.len() ==> (#[trigger] a[i]).args@.len()==0,
    ensures arguments_len(a)==0,
    decreases a.len(),
{
    if a.len()>0 {
        assert(a[a.len()-1].args@.len()==0);
        assert forall |i:int| 0<=i<a.drop_last().len()
            implies (#[trigger] a.drop_last()[i]).args@.len()==0 by {
            assert(a.drop_last()[i]==a[i]);
        }
        empty_args(a.drop_last());
    }
}

pub open spec fn bounded_args(s: State) -> bool {
    forall |i:int| 0<=i<s.arena@.len() ==> (#[trigger] s.arena@[i]).args@.len()<=64
}

// Logical elements only. Vec capacity and allocator metadata are separate.
pub open spec fn argument_space(s: State) -> bool {
    arguments_len(s.arena@)<=64*(CAP+1)
}

// Logical bytes for a 64-bit layout. Count each outer slot as an App
// (32 bytes also covers Entry) and each owned argument as one word.
// A pending argument buffer has not yet moved into the arena.
pub open spec fn live_bytes(s:State,pending:nat)->int {
    32int*slots(s)+8*(arguments_len(s.arena@)+pending)
}

pub proof fn live_bound(s:State,pending:nat)
    requires slots(s)<=CAP+63,arguments_len(s.arena@)+pending<=64*(CAP+1),
    ensures live_bytes(s,pending)<=32*(CAP+63)+512*(CAP+1),
{}

proof fn sum_arguments(a:Seq<App>)
    requires forall |i:int| 0<=i<a.len() ==> (#[trigger] a[i]).args@.len()<=64,
    ensures arguments_len(a)<=64*a.len(),
    decreases a.len(),
{
    if a.len()>0 {
        assert forall |i:int| 0<=i<a.len()-1
            implies (#[trigger] a.drop_last()[i]).args@.len()<=64 by {
            assert(a.drop_last()[i]==a[i]);
        }
        sum_arguments(a.drop_last());
    }
}

pub open spec fn initial(s: State, n: int) -> bool {
    &&& s.arena@.len()==n && s.heap@.len()==n
    &&& s.stack@.len()==0 && s.hyp.is_none()
    &&& forall |i:int| 0<=i<n ==> (#[trigger] s.arena@[i]).id==VAR
        && s.arena@[i].args@.len()==0 && s.heap@[i]==Expr(i as usize)
}

pub open spec fn applied(s: State, t: State, term: usize, prior: usize, save: bool) -> bool {
    let index=s.arena@.len() as int;
    let base=s.stack@.len()-arity(term);
    let e=Expr(index as usize);
    &&& term<prior && base>=0
    &&& t.arena@.len()==index+1 && t.arena@.take(index)==s.arena@
    &&& t.arena@[index].id==term && t.arena@[index].args@.len()==arity(term)
    &&& ordered(s.arena@,s.stack@,base,t.arena@[index].args@,arity(term))
    &&& t.stack@==s.stack@.take(base).push(e)
    &&& t.heap@==if save {s.heap@.push(e)} else {s.heap@}
    &&& t.hyp==s.hyp
}
}

impl State {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> *final(self)==*old(self),
            fresh(*old(self)) && thm ==> r.is_ok() && fresh(*final(self)),
            fresh(*old(self)) && prior<usize::MAX ==> r.is_ok(),
            r.is_ok() ==> slots(*final(self))<=128 && bounded_args(*final(self))
                && retained(*final(self))==0,
            r.is_ok() ==> fresh(*old(self)) &&
            initial(*final(self),if thm {0int} else {arity(prior)}),
    ))]
    pub fn begin(&mut self, prior: usize, thm: bool) -> Check<()> {
        if !self.arena.is_empty()
            || !self.stack.is_empty()
            || !self.heap.is_empty()
            || self.hyp.is_some()
        {
            return Err("MMB declaration state is not empty");
        }
        let n = if thm {
            0
        } else {
            conversion::arity(prior, usize::MAX).ok_or(CODE)?
        };
        let mut v = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant v<=n<=64, initial(*self,v as int),
            decreases n-v,
        ))]
        while v < n {
            self.arena.push(App {
                id: VAR,
                args: Vec::new(),
            });
            self.heap.push(Expr(v));
            v += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { empty_args(self.arena@); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
            r.is_ok() ==> applied(*old(self),*final(self),term,prior,save)
                && retained(*final(self))==retained(*old(self))+1,
            r.is_err() ==> final(self).arena@==old(self).arena@
                && final(self).stack@==old(self).stack@ && final(self).heap@==old(self).heap@
                && final(self).hyp==old(self).hyp,
    ))]
    pub fn application(
        &mut self,
        term: usize,
        prior: usize,
        mut args: Vec<usize>,
        save: bool,
    ) -> Check<()> {
        let base = arguments(&self.arena, &self.stack, term, prior, &mut args)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let z=self.stack@;
            assert forall |i:int| base<=i<z.len() implies is_expr(#[trigger] z[i]) by {
                assert(z[i]==Expr(args@[i-base]));
            }
            expr_suffix(z,base as int);
        }
        self.stack.truncate(base);
        let e = Expr(self.arena.len());
        self.stack.push(e);
        if save {
            self.heap.push(e);
        }
        self.arena.push(App { id: term, args });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.arena@.take(old(self).arena@.len() as int),old(self).arena@));
            assert(ext_equal(self.arena@.drop_last(),old(self).arena@));
            assert(ext_equal(self.stack@.drop_last(),old(self).stack@.take(base as int)));
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
// Each successful bind pays for at least one command, one unification
// step, and every visited node in the actual reduction.
pub open spec fn reduction_cost(st:State,p:Seq<usize>,thm:bool,e:usize)->int {
    if thm { conversion::board_cost(st.arena@,p,e as int,64) }
    else { conversion::path_cost(st.arena@,p,e as int) }
}

// A failed reduction pays for the failing column, or stops inside it
// when the counter reaches zero. A bad projection header costs nothing.
pub open spec fn reduce_failure(s:State,p:Seq<usize>,thm:bool,vars:usize,e:usize,
    before:int,left:int,err:&str)->bool {
    let a=s.arena@;
    let r=e as int;
    let spent=before-left;
    &&& 0<=left<=before
    &&& if thm {
        ||| (err==LIMIT && left==0 && exists |k:int|
            #[trigger] conversion::short_column(a,p,r,k,before))
        ||| (err=="MM0 normal form contains bad" && exists |k:int|
            #[trigger] conversion::first_bad(a,p,r,k) && spent==conversion::board_cost(a,p,r,k+1))
        ||| (err=="invalid MM0 ground expression" && exists |k:int|
            #[trigger] conversion::invalid_column(a,p,r,k,spent))
    } else {
        ||| (err==LIMIT && left==0 && before<conversion::path_cost(a,p,r))
        ||| (err=="invalid MM0 projection" && (spent==0
            || (conversion::normal(a,p,vars,r).is_none() && spent==conversion::path_cost(a,p,r))))
    }
}

pub open spec fn after_execution(s:State,decl:Seq<u8>,params:Seq<usize>,p:Seq<usize>,thm:bool,e:usize,
    before:usize,left:usize,err:&str)->bool {
    ||| crate::unify::failed_charge(decl,before as int,left as int,err)
    ||| exists |used:int| 0<used<=decl.len()
        && #[trigger] accepts(s.arena@,decl,params,seq![e],s.hyp,used)
        && 0<crate::unify::commands(decl,used)<=before
        && reduce_failure(s,p,thm,params.len() as usize,e,
            before-crate::unify::commands(decl,used),left as int,err)
}

pub open spec fn bind_failure(s:State,b:Seq<u8>,decl:Seq<u8>,d:Seq<Cursor>,
    thm:bool,params:Seq<usize>,p:Seq<usize>,before:usize,left:usize,err:&str)->bool {
    ||| (before==left && err==CODE && fresh(s))
    ||| rejected(b,thm,d,before,s,err,left)
    ||| exists |e:usize,mid:usize| left<=mid<before && finished(s,thm,e)
        && #[trigger] paid(b,thm,d,s,e,before-mid)
        && after_execution(s,decl,params,p,thm,e,mid,left,err)
}

pub open spec fn bound(st:State,input:Seq<u8>,decl:Seq<u8>,defs:Seq<Cursor>,thm:bool,
    params:Seq<usize>,oldp:Seq<usize>,newp:Seq<usize>,e:usize,used:usize,spent:int)->bool {
    let id=defs.len() as int;
    let a=st.arena@;
    let reduction=reduction_cost(st,oldp,thm,e);
    let matching=crate::unify::commands(decl,used as int);
    &&& 0<matching && matching+reduction<spent
    &&& reduction >= if thm {64int} else {1int}
    &&& paid(input,thm,defs,st,e,spent-matching-reduction)
    &&& checked(input,thm,defs,st,e)
    &&& finished(st,thm,e)
    &&& 0<used<=decl.len()
    &&& accepts(a,decl,params,seq![e],st.hyp,used as int)
    &&& forall |j:int| 0<=j<params.len() ==> #[trigger] params[j]==j
    &&& if thm {
        params.len()==0 && id==oldp.len() && newp==oldp &&
            conversion::all_ok(a,oldp,e as int,64)
    } else {
        &&& params.len()==arity(id as usize)
        &&& id>=3 && id+1==oldp.len() && oldp[id]==VAR
        &&& newp==oldp.update(id,newp[id]) && newp[id]<params.len()
        &&& conversion::normal(a,oldp,params.len() as usize,e as int)==Some(newp[id])
        &&& forall |bits:Seq<bool>| bits.len()==params.len() ==>
            #[trigger] conversion::instantiate(a,oldp,bits,e as int)
                ==Some(bits[newp[id] as int])
    }
}
}

impl State {
    // Use the same final allocation for declaration unification and reduction.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures *final(fuel)<=*old(fuel),
            short_definitions(defs@) ==>
                *old(fuel)<=*final(fuel)+64*(input.0@.len()+1)+decl.0@.len(),
            fresh(*old(self)) ==> slots(*final(self))<=CAP+63 && bounded_args(*final(self))
                && argument_space(*final(self)),
            fresh(*old(self)) ==> retained(*final(self))+*final(fuel)<=*old(fuel)
                && retained(*final(self))<=input.0@.len()
                && retained(*final(self))<=tags(input.0@),
            r.is_ok() ==> slots(*final(self))<=CAP,
            fresh(*old(self)) && (thm || defs.len()<usize::MAX) && r.is_err() ==>
                bind_failure(*final(self),input.0@,decl.0@,defs@,thm,params@,old(projections)@,
                    *old(fuel),*final(fuel),r.unwrap_err()),
            r.is_err() ==> final(projections)@==old(projections)@,
            fresh(*old(self)) && thm && params.len()==0 && defs.len()==old(projections).len()
                && stale_ref(input.0@,0) ==>
                fresh(*final(self)) && ref_failure(r,*old(fuel),*final(fuel)),
            r.is_ok() ==> *final(fuel) + 2
                + reduction_cost(*final(self),old(projections)@,thm,r.unwrap().0) <= *old(fuel),
            r.is_ok() ==> *final(fuel) + (if thm {66int} else {3int}) <= *old(fuel),
            r.is_ok() ==> fresh(*old(self)) && *final(fuel)<*old(fuel)
                && bound(*final(self),input.0@,decl.0@,defs@,thm,params@,
                     old(projections)@,final(projections)@,r.unwrap().0,r.unwrap().1,*old(fuel)-*final(fuel)),
    ))]
    pub fn bind(
        &mut self,
        input: Cursor,
        decl: Cursor,
        defs: &[Cursor],
        thm: bool,
        params: &[usize],
        projections: &mut [usize],
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<(usize, usize)> {
        #[cfg(verus_keep_ghost)]
        proof! {crate::unify::nonnegative(input.0@,input.0@.len() as int);}
        let id = defs.len();
        let vars = if thm {
            0
        } else {
            conversion::arity(id, usize::MAX).ok_or(CODE)?
        };
        if vars != params.len() || (thm && id != projections.len()) {
            return Err(CODE);
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j<=params.len(), tags(input.0@)>=0,
                forall |k:int| 0<=k<j ==> #[trigger] params@[k]==k,
            decreases params.len()-j,
        ))]
        while j < params.len() {
            if params[j] != j {
                return Err(CODE);
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::unify::at_most_bytes(input.0@,input.0@.len() as int);
            crate::unify::at_most_bytes(decl.0@,decl.0@.len() as int);
        }
        let e = self.execute(input, defs, thm, fuel, work)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if short_definitions(defs@) {
                assert(defs.len()<=usize::MAX);
                assert(projections.len()<=usize::MAX);
                body_ceiling(*self,input.0@,defs@,projections@,thm,e,*old(fuel)-*fuel);
            }
        }
        #[cfg(verus_keep_ghost)]
        let after_body = *fuel;
        #[cfg(verus_keep_ghost)]
        proof! {
            if thm {
                checked_shape(input.0@,thm,defs@,*self,e);
                assert(conversion::all_ok(self.arena@,projections@,e as int,0));
            }
        }
        let used = unify(&self.arena, decl, params, e, self.hyp, fuel, work)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::unify::at_most_bytes(decl.0@,used as int);
            assert forall |left:usize,err:&'static str|
                #[trigger] reduce_failure(*self,projections@,thm,vars,e,*fuel as int,left as int,err)
                implies after_execution(*self,decl.0@,params@,projections@,thm,e,after_body,left,err) by {
                assert(accepts(self.arena@,decl.0@,params@,seq![e],self.hyp,used as int));
            }
        }
        if thm {
            match conversion::close_board(&self.arena, projections, e, fuel) {
                Ok(()) => (),
                Err(conversion::ReductionError::Limit) => return Err(LIMIT),
                Err(conversion::ReductionError::BadBit(_)) => {
                    return Err("MM0 normal form contains bad")
                }
                Err(conversion::ReductionError::Invalid) => {
                    return Err("invalid MM0 ground expression")
                }
            }
        } else {
            match conversion::declare(&self.arena, projections, id, vars, e, fuel) {
                Ok(()) => (),
                Err(conversion::ReductionError::Limit) => return Err(LIMIT),
                Err(_) => return Err("invalid MM0 projection"),
            }
        }
        Ok((e, used))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
// Unfold (0x1b) matches the saved definition before replacing the goal.
// The definition comes from the left side of the pending conversion.
pub open spec fn extra(s:State,op:usize,defs:Seq<Cursor>)->int {
    if op==0x1b && s.stack@.len()>=2 {
        match s.stack@.drop_last().last() {
            Need(x,_) => {
                let id=s.arena@[x as int].id;
                let d=defs[id as int].0@;
                crate::unify::commands(d,d.len() as int)
            },
            _=>0,
        }
    } else {0}
}

pub open spec fn price(s:State,b:Seq<u8>,defs:Seq<Cursor>)->int {
    1+extra(s,(b[0]%64) as usize,defs)
}

// The suffix is determined by the actual command bytes. Every nonterminal
// step has to establish the starting state of its successor.
pub open spec fn executes(s:State,b:Seq<u8>,thm:bool,defs:Seq<Cursor>,z:State,e:usize,spent:int) -> bool
    decreases b.len(),
{
    if !crate::reader::canonical(b) {false}
    else if b[0]%64==0 {spent==1 && transition(s,z,b,seq![],thm,defs,Some(e))}
    else {
        let tail=b.skip(1+crate::reader::width(b[0]));
        exists |next:State| #[trigger] transition(s,next,b,tail,thm,defs,None)
            && executes(next,tail,thm,defs,z,e,spent-price(s,b,defs))
    }
}

// Errors before stack operations. A bad encoding leaves the cursor intact,
// whereas a decoded but unknown command has already advanced it.
pub open spec fn unsupported(op:usize,n:usize)->bool {
    op!=0 && op!=0x10 && op!=0x11 && op!=0x12
        && (n!=0 || op<0x16 || op==0x1d || op>0x1f)
}

pub open spec fn dispatch_fault(s:State,b:Seq<u8>,fuel:usize)->Option<&'static str> {
    if fuel==0 || slots(s)>CAP {Some(LIMIT)}
    else if !crate::reader::canonical(b) {
        if b.len()==0 || b.len()<1+crate::reader::width(b[0]) {
            Some(crate::reader::BOUNDS)
        } else {Some(CODE)}
    } else if stale_ref(b,s.heap@.len()) {Some("MMB stale reference")}
    else if unsupported((b[0]%64) as usize,crate::reader::operand(b) as usize) {Some(CODE)}
    else {None}
}

pub open spec fn unread(s:State,b:Seq<u8>,fuel:usize)->Seq<u8> {
    if fuel==0 || slots(s)>CAP || !crate::reader::canonical(b) {b}
    else {b.skip(1+crate::reader::width(b[0]))}
}

// When an unfold spent more than its dispatch, charge the definition
// selected by the actual conversion on the old stack.
pub open spec fn unfold_stop(s:State,d:Seq<Cursor>,before:int,left:int,err:&str)->bool {
    let a=s.arena@;
    &&& s.stack@.len()>=2
    &&& match (s.stack@.last(),s.stack@.drop_last().last()) {
        (Expr(rhs),Need(x,y)) => {
            let node=a[x as int];
            let bytes=d[node.id as int].0@;
            &&& x<a.len() && y<a.len() && rhs<a.len() && 3<=node.id<d.len()
            &&& crate::unify::failed_charge(bytes,before,left,err)
                || (err==MATCH && exists |used:int| 0<used<bytes.len()
                    && #[trigger] accepts(a,bytes,node.args@,seq![rhs],None,used)
                    && before==left+crate::unify::commands(bytes,used))
        },
        _=>false
    }
}

pub open spec fn attempted(s:State,b:Seq<u8>,d:Seq<Cursor>,fuel:usize,
    z:State,err:&'static str,left:usize)->bool {
    let fault=dispatch_fault(s,b,fuel);
    &&& z.arena@==s.arena@ && z.heap@==s.heap@ && z.hyp==s.hyp
    &&& if fuel==0 || slots(s)>CAP {left==fuel} else {
        &&& left<fuel
        &&& fuel>left+1 ==> crate::reader::canonical(b) && b[0]%64==0x1b
            && crate::reader::operand(b)==0 && unfold_stop(s,d,fuel-1,left as int,err)
            && (exists |i:int| 3<=i<d.len() && fuel<=left+2+tags((#[trigger] d[i]).0@))
    }
    &&& err=="MMB stale reference" ==> fuel>0 && slots(s)<=CAP && stale_ref(b,s.heap@.len())
    &&& fault.is_some() ==> err==fault.unwrap() && s==z
        && (fuel==0 || slots(s)>CAP || left+1==fuel)
}

// Every successful prefix is charged at the same price as in executes.
// The last attempted command may fail inside a definition, or before a read.
pub open spec fn interrupted(s:State,b:Seq<u8>,thm:bool,d:Seq<Cursor>,fuel:usize,
    z:State,err:&'static str,left:usize)->bool
    decreases b.len(),
{
    attempted(s,b,d,fuel,z,err,left) || (crate::reader::canonical(b) && b[0]%64!=0 && {
        let rest=b.skip(1+crate::reader::width(b[0]));
        let charge=price(s,b,d);
        &&& 0<charge<=fuel
        &&& exists |t:State| #[trigger] transition(s,t,b,rest,thm,d,None)
            && interrupted(t,rest,thm,d,(fuel-charge) as usize,z,err,left)
    })
}

pub open spec fn rejected(b:Seq<u8>,thm:bool,d:Seq<Cursor>,fuel:usize,
    z:State,err:&'static str,left:usize)->bool {
    exists |s:State| initial(s,if thm {0int} else {arity(d.len() as usize)})
        && #[trigger] interrupted(s,b,thm,d,fuel,z,err,left)
}

pub open spec fn checked(b:Seq<u8>,thm:bool,defs:Seq<Cursor>,z:State,e:usize) -> bool {
    exists |spent:int| #[trigger] paid(b,thm,defs,z,e,spent)
}

pub open spec fn paid(b:Seq<u8>,thm:bool,defs:Seq<Cursor>,z:State,e:usize,spent:int) -> bool {
    exists |start:State| initial(start,if thm {0int} else {arity(defs.len() as usize)})
        && #[trigger] executes(start,b,thm,defs,z,e,spent)
}

// The first byte pays for dispatch and (on Unfold) the saved definition.
// A nonprimitive application has an operand byte, which can pay for one
// visit on each of the 64 board paths. Check the actual definition streams.
pub open spec fn short_definitions(d:Seq<Cursor>)->bool {
    forall |i:int| 3<=i<d.len() ==> tags((#[trigger] d[i]).0@)<=63
}

proof fn empty_count(a:Seq<App>)
    requires forall |i:int| 0<=i<a.len() ==> (#[trigger] a[i]).id==VAR,
    ensures conversion::defined_count(a)==0,
    decreases a.len(),
{
    if a.len()>0 {
        assert(a[a.len()-1].id==VAR);
        assert forall |i:int| 0<=i<a.drop_last().len()
            implies (#[trigger] a.drop_last()[i]).id==VAR by {
            assert(a.drop_last()[i]==a[i]);
        }
        empty_count(a.drop_last());
    }
}

proof fn step_ceiling(s:State,t:State,b:Seq<u8>,tail:Seq<u8>,thm:bool,d:Seq<Cursor>)
    requires transition(s,t,b,tail,thm,d,None),short_definitions(d),
    ensures price(s,b,d)+64*conversion::defined_count(t.arena@)
        <=64*(b.len()-tail.len())+64*conversion::defined_count(s.arena@),
{
    let op=(b[0]%64) as usize;
    let n=crate::reader::operand(b) as usize;
    if op==0x10 || op==0x11 {
        assert(applied(s,t,n,d.len() as usize,op==0x11));
        assert(ext_equal(t.arena@.drop_last(),s.arena@));
        assert(t.arena@.last().id==n);
        if n>2 {assert(crate::reader::width(b[0])>=1);}
    } else {
        assert(changed(s,t,op,n,thm,d));
        if op==0x1b {
            match s.stack@.drop_last().last() {
                Need(x,_) => {
                    let id=s.arena@[x as int].id as int;
                    assert(3<=id<d.len());
                    assert(tags(d[id].0@)<=63);
                },
                _=>{},
            }
        }
        assert(price(s,b,d)<=64);
    }
}

proof fn execution_ceiling(s:State,b:Seq<u8>,thm:bool,d:Seq<Cursor>,z:State,e:usize,spent:int)
    requires executes(s,b,thm,d,z,e,spent),short_definitions(d),
    ensures spent+64*conversion::defined_count(z.arena@)
        <=64*b.len()+64*conversion::defined_count(s.arena@),
    decreases b.len(),
{
    if b[0]%64!=0 {
        let tail=b.skip(1+crate::reader::width(b[0]));
        let t=choose |t:State| #[trigger] transition(s,t,b,tail,thm,d,None)
            && executes(t,tail,thm,d,z,e,spent-price(s,b,d));
        step_ceiling(s,t,b,tail,thm,d);
        execution_ceiling(t,tail,thm,d,z,e,spent-price(s,b,d));
    }
}

// Only proof tags occur in the supplied body. An unfold can also spend
// commands from a different byte stream, the saved definition.
proof fn proof_tags(s:State,b:Seq<u8>,thm:bool,d:Seq<Cursor>,z:State,e:usize,spent:int)
    requires executes(s,b,thm,d,z,e,spent),
    ensures 1<=crate::unify::commands(b,b.len() as int)<=spent,
        local_refs(b,s.heap@.len()),
    decreases b.len(),
{
    let n=1+crate::reader::width(b[0]);
    let tail=b.skip(n);
    if b[0]%64==0 {
        assert(tail.len()==0);
    } else {
        let t=choose |t:State| #[trigger] transition(s,t,b,tail,thm,d,None)
            && executes(t,tail,thm,d,z,e,spent-price(s,b,d));
        proof_tags(t,tail,thm,d,z,e,spent-price(s,b,d));
        reference_step(s,t,b,tail,thm,d);
        if b[0]%64==0x1b && s.stack@.len()>=2 {
            if let Need(x,_)=s.stack@.drop_last().last() {
                let u=d[s.arena@[x as int].id as int].0@;
                crate::unify::nonnegative(u,u.len() as int);
            }
        }
        assert(price(s,b,d)>=1);
    }
}

pub(crate) proof fn paid_tags(b:Seq<u8>,thm:bool,d:Seq<Cursor>,z:State,e:usize,spent:int)
    requires paid(b,thm,d,z,e,spent),
    ensures 1<=crate::unify::commands(b,b.len() as int)<=spent,
        local_refs(b,if thm {0nat} else {arity(d.len() as usize) as nat}),
{
    let s=choose |s:State| initial(s,if thm {0int} else {arity(d.len() as usize)})
        && #[trigger] executes(s,b,thm,d,z,e,spent);
    proof_tags(s,b,thm,d,z,e,spent);
}

// Count the references available immediately before each command.
// SaveTerm, Hyp, ConvSave and Save are the only writers.
pub open spec fn local_refs(b:Seq<u8>,entries:nat)->bool
    decreases b.len(),
{
    if !crate::reader::canonical(b) {false} else {
        let op=b[0]%64;
        let tail=b.skip(1+crate::reader::width(b[0]));
        let saves=op==0x11 || op==0x16 || op==0x1e || op==0x1f;
        &&& !stale_ref(b,entries)
        &&& if op==0 {tail.len()==0}
            else {local_refs(tail,if saves {entries+1} else {entries})}
    }
}

proof fn reference_step(s:State,t:State,b:Seq<u8>,tail:Seq<u8>,thm:bool,d:Seq<Cursor>)
    requires transition(s,t,b,tail,thm,d,None),local_refs(tail,t.heap@.len()),
    ensures local_refs(b,s.heap@.len()),
{
    let op=(b[0]%64) as usize;
    let n=crate::reader::operand(b) as usize;
    if op==0x10 || op==0x11 {
        assert(applied(s,t,n,d.len() as usize,op==0x11));
    } else {
        assert(changed(s,t,op,n,thm,d));
        if op==0x12 {assert(crate::reader::operand(b)==n);}
    }
    assert(t.heap@.len()==s.heap@.len()+if op==0x11 || op==0x16 || op==0x1e || op==0x1f {1int} else {0int});
}

// Includes arguments never chosen by a projection.
pub open spec fn formed(a:Seq<App>,prior:int,vars:int)->bool {
    &&& vars<=a.len()
    &&& forall |i:int| 0<=i<a.len() ==> ({
        let x=#[trigger] a[i];
        if i<vars {x.id==VAR && x.args@.len()==0}
        else {
            &&& x.id<prior && x.args@.len()==arity(x.id)
            &&& forall |k:int| 0<=k<x.args@.len() ==> ({
                let j=#[trigger] x.args@[k];
                j<i && a[j as int].id!=2
            })
        }
    })
}

proof fn application_shape(s:State,t:State,n:usize,prior:usize,save:bool,vars:int)
    requires formed(s.arena@,prior as int,vars),applied(s,t,n,prior,save),
    ensures formed(t.arena@,prior as int,vars),
{
    let a=s.arena@;
    let b=t.arena@;
    assert forall |i:int| 0<=i<b.len() implies ({
        let x=#[trigger] b[i];
        if i<vars {x.id==VAR && x.args@.len()==0}
        else {
            &&& x.id<prior && x.args@.len()==arity(x.id)
            &&& forall |k:int| 0<=k<x.args@.len() ==> ({
                let j=#[trigger] x.args@[k];
                j<i && b[j as int].id!=2
            })
        }
    }) by {
        if i<a.len() {assert(b[i]==a[i]);}
        assert forall |k:int| 0<=k<b[i].args@.len() implies ({
            let j=#[trigger] b[i].args@[k];
            j<i && b[j as int].id!=2
        }) by {
            let j=b[i].args@[k];
            if i<a.len() {assert(j==a[i].args@[k]);}
            assert(j<i && a[j as int].id!=2);
            assert(b[j as int]==a[j as int]);
        }
    }
}

proof fn execution_shape(s:State,b:Seq<u8>,thm:bool,d:Seq<Cursor>,z:State,e:usize,v:int,spent:int)
    requires formed(s.arena@,d.len() as int,v),executes(s,b,thm,d,z,e,spent),d.len()<=usize::MAX,
    ensures formed(z.arena@,d.len() as int,v),
    decreases b.len(),
{
    if b[0]%64!=0 {
        let tail=b.skip(1+crate::reader::width(b[0]));
        let t=choose |t:State| #[trigger] transition(s,t,b,tail,thm,d,None)
            && executes(t,tail,thm,d,z,e,spent-price(s,b,d));
        let op=b[0]%64;
        if op==0x10 || op==0x11 {
            application_shape(s,t,crate::reader::operand(b) as usize,d.len() as usize,op==0x11,v);
        }
        execution_shape(t,tail,thm,d,z,e,v,spent-price(s,b,d));
    }
}

pub(crate) proof fn checked_shape(b:Seq<u8>,thm:bool,d:Seq<Cursor>,z:State,e:usize)
    requires checked(b,thm,d,z,e),d.len()<=usize::MAX,
    ensures formed(z.arena@,d.len() as int,if thm {0int} else {arity(d.len() as usize)}),
{
    let v=if thm {0int} else {arity(d.len() as usize)};
    let spent=choose |spent:int| #[trigger] paid(b,thm,d,z,e,spent);
    let s=choose |s:State| initial(s,v) && #[trigger] executes(s,b,thm,d,z,e,spent);
    assert(initial(s,v));
    execution_shape(s,b,thm,d,z,e,v,spent);
}

// For a paid proof body, nonprimitive application bytes pay for the
// repeated projection visits. A header byte covers the 64 final leaves.
pub(crate) proof fn body_ceiling(st:State,b:Seq<u8>,d:Seq<Cursor>,p:Seq<usize>,
    thm:bool,e:usize,spent:int)
    requires paid(b,thm,d,st,e,spent),finished(st,thm,e),short_definitions(d),
        d.len()<=usize::MAX,p.len()<=usize::MAX,
    ensures spent+reduction_cost(st,p,thm,e)<=64*(b.len()+1),
        1<=reduction_cost(st,p,thm,e),
        thm ==> conversion::board_shape(st.arena@,e as int),
{
    let v=if thm {0int} else {arity(d.len() as usize)};
    let start=choose |s:State| initial(s,v) && #[trigger] executes(s,b,thm,d,st,e,spent);
    empty_count(start.arena@);
    execution_ceiling(start,b,thm,d,st,e,spent);
    let a=st.arena@;
    if thm {
        execution_shape(start,b,thm,d,st,e,v,spent);
        assert(a[e as int].id==2 && a[e as int].args@.len()==64);
        conversion::reduction_ceiling(a,p,e as int,64);
    } else {
        conversion::reduction_ceiling(a,p,e as int,0);
        conversion::count_prefix(a,0);
    }
}

proof fn prepend_failure(s:State,t:State,b:Seq<u8>,rest:Seq<u8>,thm:bool,d:Seq<Cursor>,
    fuel:usize,next:usize)
    requires transition(s,t,b,rest,thm,d,None),next<fuel,next+price(s,b,d)==fuel,
    ensures forall |z:State,err:&'static str,left:usize|
        #[trigger] interrupted(t,rest,thm,d,next,z,err,left)
        ==> interrupted(s,b,thm,d,fuel,z,err,left),
{
    assert(b[0]%64!=0);
    assert forall |z:State,err:&'static str,left:usize|
        #[trigger] interrupted(t,rest,thm,d,next,z,err,left)
        implies interrupted(s,b,thm,d,fuel,z,err,left) by {
        assert(exists |mid:State| #[trigger] transition(s,mid,b,rest,thm,d,None)
            && interrupted(mid,rest,thm,d,next,z,err,left));
    }
}

proof fn prepend(s:State,next:State,b:Seq<u8>,rest:Seq<u8>,thm:bool,defs:Seq<Cursor>)
    requires transition(s,next,b,rest,thm,defs,None),
    ensures forall |z:State,e:usize,c:int| #[trigger] executes(next,rest,thm,defs,z,e,c)
        ==> executes(s,b,thm,defs,z,e,c+price(s,b,defs)),
{
    assert(b[0]%64!=0);
    assert forall |z:State,e:usize,c:int| #[trigger] executes(next,rest,thm,defs,z,e,c)
        implies executes(s,b,thm,defs,z,e,c+price(s,b,defs)) by {
        assert(exists |t:State| #[trigger] transition(s,t,b,rest,thm,defs,None)
            && executes(t,rest,thm,defs,z,e,c));
    }
}
}

impl State {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures *final(fuel)<=*old(fuel),
            short_definitions(defs@) ==> *old(fuel)<=*final(fuel)+64*tags(input.0@)+1,
            fresh(*old(self)) && (thm || defs.len()<usize::MAX) && r.is_err() ==>
                rejected(input.0@,thm,defs@,*old(fuel),*final(self),r.unwrap_err(),*final(fuel)),
            fresh(*old(self)) && thm && stale_ref(input.0@,0) ==>
                fresh(*final(self)) && ref_failure(r,*old(fuel),*final(fuel)),
            r.is_ok() ==> fresh(*old(self)) && *final(fuel)<*old(fuel)
                && checked(input.0@,thm,defs@,*final(self),r.unwrap())
                && paid(input.0@,thm,defs@,*final(self),r.unwrap(),*old(fuel)-*final(fuel))
                && finished(*final(self),thm,r.unwrap()),
            fresh(*old(self)) ==> slots(*final(self))<=CAP+63 && bounded_args(*final(self))
                && argument_space(*final(self)),
            fresh(*old(self)) ==> retained(*final(self))+*final(fuel)<=*old(fuel)
                && retained(*final(self))<=input.0@.len()
                && retained(*final(self))<=tags(input.0@),
            r.is_ok() ==> slots(*final(self))<=CAP,
    ))]
    pub fn execute(
        &mut self,
        input: Cursor,
        defs: &[Cursor],
        thm: bool,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<usize> {
        #[cfg(verus_keep_ghost)]
        proof! {crate::unify::nonnegative(input.0@,input.0@.len() as int);}
        self.begin(defs.len(), thm)?;
        #[cfg(verus_keep_ghost)]
        proof! {crate::unify::slot_limit();}
        let mut p = input;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant *fuel<=*old(fuel), fresh(*old(self)),
                thm && stale_ref(input.0@,0) ==> p.0@==input.0@ && fresh(*self)
                    && *fuel==*old(fuel),
                slots(*self)<=CAP+63, bounded_args(*self), argument_space(*self),
                retained(*self)+*fuel<=*old(fuel),
                retained(*self)+p.0@.len()<=input.0@.len(),
                short_definitions(defs@) ==> *old(fuel)+64*tags(p.0@)<=*fuel+64*tags(input.0@),
                retained(*self)+tags(p.0@)<=tags(input.0@),
                forall |z:State,err:&'static str,left:usize|
                    #[trigger] interrupted(*self,p.0@,thm,defs@,*fuel,z,err,left)
                    ==> rejected(input.0@,thm,defs@,*old(fuel),z,err,left),
                forall |z:State,e:usize,c:int| #[trigger] executes(*self,p.0@,thm,defs@,z,e,c)
                    ==> paid(input.0@,thm,defs@,z,e,c+*old(fuel)-*fuel),
            decreases *fuel,
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof! {crate::unify::nonnegative(p.0@,p.0@.len() as int);}
            if let Some(e) = self.step(&mut p, defs, thm, fuel, work)? {
                #[cfg(verus_keep_ghost)]
                proof! { assert(paid(input.0@,thm,defs@,*self,e,*old(fuel)-*fuel)); }
                return Ok(e);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn transition(s: State,t:State,b:Seq<u8>,after:Seq<u8>,thm:bool,defs:Seq<Cursor>,end:Option<usize>) -> bool {
    let op=(b[0]%64) as usize;
    let n=crate::reader::operand(b) as usize;
    &&& crate::reader::canonical(b)
    &&& after==b.skip(1+crate::reader::width(b[0]))
    &&& after.len()<b.len()
    &&& s.arena@.len()+s.stack@.len()+s.heap@.len()<=CAP
    &&& match end {
        Some(e)=> op==0 && n==0 && after.len()==0 && finished(s,thm,e) && s==t,
        None=>if op==0x10 || op==0x11 {
            applied(s,t,n,defs.len() as usize,op==0x11)
        } else {
            changed(s,t,op,n,thm,defs)
        }
    }
}
}

impl State {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
            r.is_ok() ==> finished(*self,thm,r.unwrap()),
    ))]
    fn result(&self, thm: bool) -> Check<usize> {
        #[cfg(verus_keep_ghost)]
        proof! {crate::unify::distinct_errors();}
        if self.stack.len() != 1 {
            return Err(CODE);
        }
        let top = self.stack[0];
        let x = match top {
            Expr(i) | Proof(i) => i,
            _ => return Err("invalid final proof stack"),
        };
        if x >= self.arena.len() {
            return Err(CODE);
        }
        if let Some(h) = self.hyp {
            self.check_board(h)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(ext_equal(self.stack@,seq![top]));}
        conversion::finish(top, thm, self.arena[x].id == 2, self.hyp.is_some())
            .ok_or("invalid final proof stack")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures *final(fuel)<=*old(fuel),
            slots(*old(self))<=CAP+63 ==> slots(*final(self))<=CAP+63,
            retained(*final(self))+*final(fuel)<=retained(*old(self))+*old(fuel),
            retained(*final(self))<=retained(*old(self))+1,
            r.is_ok() ==> tags(old(p).0@)==1+tags(final(p).0@),
            retained(*final(self))+final(p).0@.len()<=retained(*old(self))+old(p).0@.len(),
            short_definitions(defs@) ==> *old(fuel)<=*final(fuel)+64*tags(old(p).0@)+1,
            short_definitions(defs@) && r.is_ok() ==> *old(fuel)<=*final(fuel)+64,
            final(p).0@==unread(*old(self),old(p).0@,*old(fuel)),
            dispatch_fault(*old(self),old(p).0@,*old(fuel)).is_some() ==> r.is_err(),
            r.is_err() ==> attempted(*old(self),old(p).0@,defs@,*old(fuel),
                *final(self),r.unwrap_err(),*final(fuel)),
            r.is_err() ==> interrupted(*old(self),old(p).0@,thm,defs@,*old(fuel),
                *final(self),r.unwrap_err(),*final(fuel)),
            r==Ok::<Option<usize>,&'static str>(None) ==>
                forall |z:State,err:&'static str,left:usize|
                    #[trigger] interrupted(*final(self),final(p).0@,thm,defs@,*final(fuel),z,err,left)
                    ==> interrupted(*old(self),old(p).0@,thm,defs@,*old(fuel),z,err,left),
            r.is_err() ==> retained(*final(self))<=retained(*old(self)),
            *old(fuel)==0 || slots(*old(self))>CAP ==>
                r==Err::<Option<usize>,&'static str>(LIMIT) && *final(self)==*old(self)
                && *final(fuel)==*old(fuel) && *final(p)==*old(p),
            *old(fuel)>0 && slots(*old(self))<=CAP && stale_ref(old(p).0@,old(self).heap@.len()) ==>
                r==Err::<Option<usize>,&'static str>("MMB stale reference") && *final(self)==*old(self)
                && *final(fuel)+1==*old(fuel)
                && final(p).0@==old(p).0@.skip(1+crate::reader::width(old(p).0@[0])),
            bounded_args(*old(self)) && argument_space(*old(self)) ==> argument_space(*final(self)),
            bounded_args(*old(self)) ==> bounded_args(*final(self)),
            r.is_ok() && r.unwrap().is_some() ==> slots(*final(self))<=CAP,
            r.is_ok() ==> *final(fuel)+price(*old(self),old(p).0@,defs@)==*old(fuel),
            r.is_ok() ==> *final(fuel)<*old(fuel) &&
                transition(*old(self),*final(self),old(p).0@,final(p).0@,thm,defs@,r.unwrap()),
            r.is_ok() ==> match r.unwrap() {
                None=>forall |z:State,e:usize,c:int| #[trigger] executes(*final(self),final(p).0@,thm,defs@,z,e,c)
                    ==> executes(*old(self),old(p).0@,thm,defs@,z,e,c+*old(fuel)-*final(fuel)),
                Some(e)=>executes(*old(self),old(p).0@,thm,defs@,*final(self),e,*old(fuel)-*final(fuel))
            },
    ))]
    #[inline(always)]
    pub fn step(
        &mut self,
        p: &mut Cursor,
        defs: &[Cursor],
        thm: bool,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<Option<usize>> {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::unify::distinct_errors();
            crate::unify::nonnegative(p.0@,p.0.len() as int);
        }
        if *fuel == 0
            || self.arena.len() > CAP
            || self.stack.len() > CAP - self.arena.len()
            || self.heap.len() > CAP - self.arena.len() - self.stack.len()
        {
            return Err(LIMIT);
        }
        *fuel -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            if crate::reader::canonical(p.0@) {
                let b=p.0@;
                let len=1+crate::reader::width(b[0]);
                crate::unify::nonnegative(b.skip(len),b.len()-len);
                assert(tags(b)>=1);
            }
        }
        let (op, n) = p.command()?;
        if op == 0 {
            if n != 0 || !p.0.is_empty() {
                return Err(CODE);
            }
            let e = self.result(thm)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(p.0@,seq![]));
                assert(transition(*old(self),*self,old(p).0@,seq![],thm,defs@,Some(e)));
                assert(executes(*old(self),old(p).0@,thm,defs@,*self,e,1));
            }
            return Ok(Some(e));
        }
        if op == 0x10 || op == 0x11 {
            let size = conversion::arity(n, defs.len()).ok_or("MMB forward reference")?;
            let args = alloc::vec![0usize; size];
            #[cfg(verus_keep_ghost)]
            proof! {
                if bounded_args(*self) {
                    sum_arguments(self.arena@);
                    // Includes the scratch vector even if argument checking fails.
                    assert(arguments_len(self.arena@)+args.len()<=64*(CAP+1));
                    live_bound(*self,args@.len());
                }
            }
            self.application(n, defs.len(), args, op == 0x11)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                if bounded_args(*old(self)) {
                    assert(ext_equal(self.arena@.drop_last(),old(self).arena@));
                    assert forall |i:int| 0<=i<self.arena@.len()
                        implies (#[trigger] self.arena@[i]).args@.len()<=64 by {
                        if i<old(self).arena@.len() {
                            assert(self.arena@[i]==old(self).arena@[i]);
                        }
                    }
                }
            }
        } else {
            self.change(op, n, thm, defs, fuel, work)?;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            prepend(*old(self),*self,old(p).0@,p.0@,thm,defs@);
            prepend_failure(*old(self),*self,old(p).0@,p.0@,thm,defs@,*old(fuel),*fuel);
        }
        Ok(None)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn board(a: Seq<App>, i: usize) -> bool {
    i<a.len() && a[i as int].id==2
}

pub open spec fn paired(a: Seq<App>, x: usize, y: usize, rest: Seq<Entry>, out: Seq<Entry>) -> bool {
    &&& x<a.len() && y<a.len()
    &&& a[x as int].id!=usize::MAX && a[x as int].id==a[y as int].id
    &&& a[x as int].args@.len()==a[y as int].args@.len()
    &&& out.len()==rest.len()+a[x as int].args@.len()
    &&& out.take(rest.len() as int)==rest
    &&& forall |j:int| 0<=j<a[x as int].args@.len() ==>
        #[trigger] out[out.len()-1-j]==Need(a[x as int].args@[j],a[y as int].args@[j])
}

// Effect of one non-allocating opcode. Stack suffixes are specified
// bottom to top. A pending conversion cannot be saved or used as a proof.
pub open spec fn changed(s: State, t: State, op: usize, n: usize, thm: bool, defs: Seq<Cursor>) -> bool {
    let a=s.arena@;
    let h=s.heap@;
    let z=s.stack@;
    let out=t.stack@;
    let saved=t.heap@;
    let rest=z.drop_last();
    let head=z.last();
    &&& a==t.arena@
    &&& (op==0x16 || s.hyp==t.hyp)
    &&& (op==0x12 || n==0)
    &&& (op==0x12 || z.len()>0)
    &&& match op {
        0x12=>n<h.len() && saved==h && match h[n as int] {
            Equal(x,y)=>z.len()>0 && head==Need(x,y) && out==rest,
            Need(..)=>false,
            e=>out==z.push(e),
        },
        0x1f=>!matches!(head,Need(..)) && saved==h.push(head) && out==z,
        0x16=>thm && s.hyp.is_none() && match head {
            Expr(i)=>board(a,i) && t.hyp==Some(i) && saved==h.push(Proof(i)) && out==rest,
            _=>false,
        },
        0x17=>thm && saved==h && z.len()>=2 && match (rest.last(),head) {
            (Expr(x),Proof(y))=>board(a,x) && board(a,y)
                && out==rest.drop_last().push(Proof(x)).push(Need(x,y)),
            _=>false,
        },
        0x18=>saved==h && out==rest && match head { Need(x,y)=>x==y,_=>false },
        0x19=>saved==h && match head { Need(x,y)=>out==rest.push(Need(y,x)),_=>false },
        0x1a=>saved==h && match head { Need(x,y)=>paired(a,x,y,rest,out),_=>false },
        0x1b=>saved==h && z.len()>=2 && match (rest.last(),head) {
            (Need(x,y),Expr(rhs))=> x<a.len() && rhs<a.len() && y<a.len() &&
                3<=a[x as int].id<defs.len() &&
                out==rest.drop_last().push(Need(rhs,y)) &&
                accepts(a,defs[a[x as int].id as int].0@,a[x as int].args@,seq![rhs],None,
                    defs[a[x as int].id as int].0@.len() as int),
            _=>false,
        },
        0x1c=>saved==h && match head {Need(x,y)=>out==rest.push(Equal(x,y)).push(head),_=>false},
        0x1e=>matches!(head,Equal(..)) && saved==h.push(head) && out==rest,
        _=>false,
    }
}

pub open spec fn finished(s: State, thm:bool, e:usize) -> bool {
    &&& e<s.arena@.len()
    &&& if thm {
        s.stack@==seq![Proof(e)] && board(s.arena@,e) && s.hyp.is_some()
            && board(s.arena@,s.hyp.unwrap())
    } else {
        s.stack@==seq![Expr(e)] && !board(s.arena@,e) && s.hyp.is_none()
    }
}
}

impl State {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
            r.is_ok() ==> old(self).stack@.len()>0
            && final(self).stack@==old(self).stack@.drop_last()
            && r.unwrap()==old(self).stack@.last(),
            slots(*final(self))<=slots(*old(self)),
            expr_count(final(self).stack@)<=expr_count(old(self).stack@),
            final(self).arena@==old(self).arena@,final(self).heap@==old(self).heap@,
            final(self).hyp==old(self).hyp,
    ))]
    fn pop(&mut self) -> Check<Entry> {
        self.stack.pop().ok_or("MMB stack underflow")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
            r.is_ok() ==> x<self.arena@.len() && self.arena@[x as int].id==2,
    ))]
    fn check_board(&self, x: usize) -> Check<()> {
        if x >= self.arena.len() || self.arena[x].id != 2 {
            return Err("expected board");
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_err() ==> r.unwrap_err()!="MMB stale reference",
            r.is_ok() ==> paired(old(self).arena@,x,y,old(self).stack@,final(self).stack@),
            slots(*final(self))<=slots(*old(self))+64,
            expr_count(final(self).stack@)==expr_count(old(self).stack@),
            final(self).arena@==old(self).arena@,final(self).heap@==old(self).heap@,
            final(self).hyp==old(self).hyp,
    ))]
    fn congruence(&mut self, x: usize, y: usize) -> Check<()> {
        #[cfg(verus_keep_ghost)]
        proof! {crate::unify::distinct_errors();}
        if x >= self.arena.len() || y >= self.arena.len() {
            return Err(MATCH);
        }
        let a = &self.arena[x];
        let b = &self.arena[y];
        let n = a.args.len();
        if n > 64 || !conversion::congruent_head(a.id, b.id, n, b.args.len()) {
            return Err(MATCH);
        }
        let mut k = n;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant k<=n, n==a.args.len(),n==b.args.len(),
                self.arena@==old(self).arena@,
                x<self.arena@.len(), y<self.arena@.len(),
                self.arena@[x as int]==*a, self.arena@[y as int]==*b,
                a.id!=usize::MAX, a.id==b.id,
                self.stack@.len()==old(self).stack@.len()+n-k,
                self.heap@==old(self).heap@,n<=64,
                slots(*old(self))<CAP ==> slots(*self)<=CAP+63,
                expr_count(self.stack@)==expr_count(old(self).stack@),
                self.stack@.take(old(self).stack@.len() as int)==old(self).stack@,
                forall |j:int| k<=j<n ==> #[trigger] self.stack@[old(self).stack@.len()+n-1-j]
                    ==Need(a.args@[j],b.args@[j]),
            decreases k,
        ))]
        while k > 0 {
            k -= 1;
            self.stack.push(Need(a.args[k], b.args[k]));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(self.stack@.take(old(self).stack@.len() as int),old(self).stack@));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j:int| 0<=j<n implies #[trigger] self.stack@[self.stack@.len()-1-j]
                ==Need(a.args@[j],b.args@[j]) by {
                assert(self.stack@[old(self).stack@.len()+n-1-j]==Need(a.args@[j],b.args@[j]));
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures *final(fuel)<=*old(fuel),
            r.is_err() ==> final(self).heap@==old(self).heap@ && final(self).hyp==old(self).hyp,
            unsupported(op,n) ==> r==Err::<(),&'static str>(CODE)
                && *final(self)==*old(self) && *final(fuel)==*old(fuel),
            r.is_err() && *final(fuel)<*old(fuel) ==> op==0x1b && n==0 &&
                unfold_stop(*old(self),defs@,*old(fuel) as int,*final(fuel) as int,r.unwrap_err()),
            *final(fuel)<*old(fuel) ==> op==0x1b &&
                (exists |i:int| 3<=i<defs.len() && *old(fuel)<=*final(fuel)+1+tags((#[trigger] defs@[i]).0@)),
            slots(*final(self))<=slots(*old(self))+63,
            expr_count(final(self).stack@)<=expr_count(old(self).stack@)+(if r.is_ok() {1int} else {0int}),
            r.is_err() && r.unwrap_err()=="MMB stale reference" ==> op==0x12 && n>=old(self).heap@.len(),
            op==0x12 && n>=old(self).heap@.len() ==>
                r==Err::<(),&'static str>("MMB stale reference")
                && *final(self)==*old(self) && *final(fuel)==*old(fuel),
            final(self).arena@==old(self).arena@,
            short_definitions(defs@) && r.is_ok() ==> *old(fuel)<=*final(fuel)+63,
            r.is_ok() ==> *final(fuel)+extra(*old(self),op,defs@)==*old(fuel),
            r.is_ok() ==> changed(*old(self),*final(self),op,n,thm,defs@),
    ))]
    #[inline(always)]
    fn change(
        &mut self,
        op: usize,
        n: usize,
        thm: bool,
        defs: &[Cursor],
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<()> {
        #[cfg(verus_keep_ghost)]
        proof! {crate::unify::distinct_errors();}
        match (op, n) {
            (0x12, _) => {
                if n >= self.heap.len() {
                    return Err("MMB stale reference");
                }
                match self.heap[n] {
                    e @ Equal(..) => {
                        if !conversion::discharge(self.pop()?, e) {
                            return Err(MATCH);
                        }
                    }
                    Need(..) => return Err(CODE),
                    e => self.stack.push(e),
                }
            }
            (0x1f, 0) => {
                if self.stack.is_empty() {
                    return Err(CODE);
                }
                let e = self.stack[self.stack.len() - 1];
                if matches!(e, Need(..)) {
                    return Err(CODE);
                }
                self.heap.push(e);
            }
            (0x16, 0) if thm && self.hyp.is_none() => {
                let Expr(i) = self.pop()? else {
                    return Err("expected expression");
                };
                self.check_board(i)?;
                self.hyp = Some(i);
                self.heap.push(Proof(i));
            }
            (0x17, 0) if thm => {
                let p = self.pop()?;
                let target = self.pop()?;
                let (result, obligation) = conversion::convert(target, p).ok_or(CODE)?;
                let (Expr(x), Proof(y)) = (target, p) else {
                    return Err(CODE);
                };
                self.check_board(x)?;
                self.check_board(y)?;
                self.stack.push(result);
                self.stack.push(obligation);
            }
            (0x18 | 0x19, 0) => {
                if let Some(e) = conversion::reflexive_or_symmetric(op, self.pop()?).ok_or(MATCH)? {
                    self.stack.push(e);
                }
            }
            (0x1a, 0) => {
                let Need(x, y) = self.pop()? else {
                    return Err("expected conversion");
                };
                self.congruence(x, y)?;
            }
            (0x1b, 0) => {
                let Expr(rhs) = self.pop()? else {
                    return Err("expected expression");
                };
                let Need(x, y) = self.pop()? else {
                    return Err("expected conversion");
                };
                if x >= self.arena.len() || y >= self.arena.len() || rhs >= self.arena.len() {
                    return Err(MATCH);
                }
                let a = &self.arena[x];
                if a.id < 3 {
                    return Err("primitive unfold");
                }
                if a.id >= defs.len() {
                    return Err(CODE);
                }
                let d = defs[a.id];
                let used = unify(&self.arena, d, &a.args, rhs, None, fuel, work)?;
                if used != d.0.len() {
                    #[cfg(verus_keep_ghost)]
                    proof! {assert(accepts(self.arena@,d.0@,a.args@,seq![rhs],None,used as int));}
                    return Err(MATCH);
                }
                self.stack.push(Need(rhs, y));
            }
            (0x1c, 0) => {
                let Need(x, y) = self.pop()? else {
                    return Err("expected conversion");
                };
                self.stack.push(Equal(x, y));
                self.stack.push(Need(x, y));
            }
            (0x1e, 0) => {
                let e = self.pop()?;
                if !matches!(e, Equal(..)) {
                    return Err(CODE);
                }
                self.heap.push(e);
            }
            _ => return Err(CODE),
        }
        Ok(())
    }
}
