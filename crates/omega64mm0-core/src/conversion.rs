//! Ground MM0 conversion steps. Handles refer to allocations in one declaration.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Entry {
    Expr(usize),
    Proof(usize),
    Need(usize, usize),
    Equal(usize, usize),
}
use Entry::*;

// The reader owns the arena. Normalization borrows its actual applications
// and does not allocate, read a proof stack or depend on a board hypothesis.
extern crate alloc;
#[derive(Debug)]
pub struct App {
    pub id: usize,
    pub args: alloc::vec::Vec<usize>,
}

pub const VAR: usize = usize::MAX;

#[derive(Debug, PartialEq, Eq)]
pub enum ReductionError {
    Invalid,
    Limit,
    BadBit(usize),
}

#[cfg(verus_keep_ghost)]
verus! {
// In a definition, a leaf is a formal parameter. In a closed expression
// the only leaves are ok (0) and bad (1). Every defined bit operation in
// the profile is a projection. Its normal form selects one earlier child.
pub open spec fn normal(a: Seq<App>, defs: Seq<usize>, vars: usize, i: int) -> Option<usize>
    decreases i,
{
    if i < 0 || i >= a.len() { None } else {
        let h = a[i].id;
        let xs = a[i].args@;
        if h == VAR {
            if i < vars && xs.len()==0 { Some(i as usize) } else { None }
        } else if h < 2 {
            if vars==0 && xs.len()==0 { Some(h) } else { None }
        } else if h == 2 || h >= defs.len() || defs[h as int] >= xs.len() {
            None
        } else {
            let child = xs[defs[h as int] as int];
            if child < i { normal(a,defs,vars,child as int) } else { None }
        }
    }
}

// Work on a successful reduction includes the final leaf. Branches
// that the selected projection does not visit incur no reduction cost.
pub open spec fn path_cost(a: Seq<App>, defs: Seq<usize>, i: int) -> int
    decreases i,
{
    if i < 0 || i >= a.len() { 0 } else {
        let id = a[i].id;
        let xs = a[i].args@;
        if id <= 2 || id >= defs.len() || defs[id as int] >= xs.len() {
            1
        } else {
            let j = xs[defs[id as int] as int];
            if j < i { 1 + path_cost(a,defs,j as int) } else { 1 }
        }
    }
}

pub open spec fn board_cost(a: Seq<App>, defs: Seq<usize>, root: int, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else {
        board_cost(a,defs,root,n-1) + path_cost(a,defs,a[root].args@[n-1] as int)
    }
}

// Each nonprimitive application can occur only once along any one
// decreasing path, even when all 64 columns share that application.
pub(crate) open spec fn defined_count(a:Seq<App>)->int
    decreases a.len(),
{
    if a.len()==0 {0} else {
        let id=a.last().id;
        defined_count(a.drop_last()) + if id>2 && id!=VAR {1int} else {0int}
    }
}

pub(crate) proof fn count_prefix(a:Seq<App>,n:int)
    requires 0<=n<=a.len(),
    ensures 0<=defined_count(a.take(n))<=defined_count(a),
    decreases a.len(),
{
    if a.len()==0 {
        assert(ext_equal(a.take(n),a));
    } else if n==a.len() {
        count_prefix(a.drop_last(),0);
        assert(ext_equal(a.take(n),a));
    } else {
        count_prefix(a.drop_last(),n);
        assert(ext_equal(a.take(n),a.drop_last().take(n)));
    }
}

proof fn path_ceiling(a:Seq<App>,p:Seq<usize>,i:int)
    requires 0<=i<a.len(),p.len()<=usize::MAX,
    ensures path_cost(a,p,i)<=1+defined_count(a.take(i+1)),
    decreases i,
{
    let id=a[i].id;
    let xs=a[i].args@;
    count_prefix(a,i+1);
    if 2<id<p.len() && p[id as int]<xs.len() {
        let j=xs[p[id as int] as int] as int;
        if j<i {
            path_ceiling(a,p,j);
            assert(id!=VAR);
            assert(a.take(i+1).last()==a[i]);
            let shorter=a.take(i+1).drop_last();
            count_prefix(shorter,j+1);
            assert(ext_equal(shorter.take(j+1),a.take(j+1)));
            assert(defined_count(a.take(i+1))==1+defined_count(shorter));
        }
    }
}

pub(crate) proof fn reduction_ceiling(a:Seq<App>,p:Seq<usize>,r:int,n:int)
    requires 0<=r<a.len(),p.len()<=usize::MAX,0<=n<=a[r].args@.len(),
        forall |k:int| 0<=k<n ==> #[trigger] a[r].args@[k]<r,
    ensures n<=board_cost(a,p,r,n)<=n*(1+defined_count(a)),
        1<=path_cost(a,p,r)<=1+defined_count(a),
    decreases n,
{
    path_ceiling(a,p,r);
    path_positive(a,p,r);
    count_prefix(a,r+1);
    if n>0 {
        let j=a[r].args@[n-1] as int;
        reduction_ceiling(a,p,r,n-1);
        path_ceiling(a,p,j);
        path_positive(a,p,j);
        count_prefix(a,j+1);
        assert(n*(1+defined_count(a))==(n-1)*(1+defined_count(a))+1+defined_count(a))
            by(nonlinear_arith);
    }
}

proof fn path_positive(a: Seq<App>, defs: Seq<usize>, i: int)
    requires 0<=i<a.len(),
    ensures path_cost(a,defs,i)>=1,
    decreases i,
{
    let id = a[i].id;
    let xs = a[i].args@;
    if 2<id<defs.len() && defs[id as int]<xs.len() {
        let j = xs[defs[id as int] as int] as int;
        if j<i { path_positive(a,defs,j); }
    }
}

proof fn prefix_cost(a: Seq<App>, defs: Seq<usize>, root: int, n: int, end: int)
    requires 0<=root<a.len(), 0<=n<=end<=a[root].args@.len(),
        forall |k:int| 0<=k<end ==> (#[trigger] a[root].args@[k])<root,
    ensures board_cost(a,defs,root,n) + end-n <= board_cost(a,defs,root,end),
    decreases end,
{
    if n<end {
        prefix_cost(a,defs,root,n,end-1);
        path_positive(a,defs,a[root].args@[end-1] as int);
    }
}

// Evaluate a definition in an arbitrary environment of bit values.
// This definition substitutes actuals at leaves, unlike normal which
// returns a formal parameter index and never receives the environment.
pub open spec fn instantiate(a: Seq<App>, defs: Seq<usize>, args: Seq<bool>, i: int) -> Option<bool>
    decreases i,
{
    if i < 0 || i >= a.len() { None } else {
        let h = a[i].id;
        let xs = a[i].args@;
        if h == VAR {
            if i < args.len() && xs.len()==0 {Some(args[i])} else {None}
        } else if h < 2 {
            if xs.len()==0 {Some(h==0)} else {None}
        } else if h==2 || h>=defs.len() || defs[h as int]>=xs.len() {
            None
        } else {
            let child=xs[defs[h as int] as int];
            if child < i {instantiate(a,defs,args,child as int)} else {None}
        }
    }
}

proof fn substitution(a: Seq<App>, defs: Seq<usize>, vars: usize, i: int, index: usize, args: Seq<bool>)
    requires normal(a,defs,vars,i)==Some(index), args.len()==vars,
    ensures
        if vars==0 {
            index < 2 && instantiate(a,defs,args,i)==Some(index==0)
        } else {
            index < vars && instantiate(a,defs,args,i)==Some(args[index as int])
        },
    decreases i,
{
    assert(0<=i<a.len());
    let h=a[i].id;
    if 2<h<VAR {
        let child=a[i].args@[defs[h as int] as int];
        assert(child<i);
        substitution(a,defs,vars,child as int,index,args);
    }
}

pub open spec fn all_ok(a: Seq<App>, defs: Seq<usize>, root: int, n: int) -> bool {
    &&& 0 <= root < a.len()
    &&& a[root].id == 2 && a[root].args@.len()==64
    &&& forall |k:int| 0 <= k < n ==> (#[trigger] a[root].args@[k]) < root
        && normal(a,defs,0,a[root].args@[k] as int)==Some(0usize)
        && instantiate(a,defs,Seq::empty(),a[root].args@[k] as int)==Some(true)
}

pub open spec fn first_bad(a: Seq<App>, defs: Seq<usize>, root: int, k: int) -> bool {
    &&& 0<=k<64
    &&& all_ok(a,defs,root,k)
    &&& a[root].args@[k]<root
    &&& normal(a,defs,0,a[root].args@[k] as int)==Some(1usize)
}

// Only shape is needed for the charge bound. A child can still be
// malformed, normalize to bad, or consume the last unit of fuel.
pub open spec fn board_shape(a:Seq<App>,p:int)->bool {
    &&& 0<=p<a.len() && a[p].id==2 && a[p].args@.len()==64
    &&& forall |j:int| 0<=j<64 ==> (#[trigger] a[p].args@[j])<p
}

// At exhaustion the completed prefix fits but the next visit does not.
pub open spec fn short_column(a:Seq<App>,p:Seq<usize>,r:int,k:int,budget:int)->bool {
    &&& 0<=k<64 && all_ok(a,p,r,k)
    &&& a[r].args@[k]<r
    &&& board_cost(a,p,r,k)<=budget<board_cost(a,p,r,k+1)
}

pub open spec fn invalid_column(a:Seq<App>,p:Seq<usize>,r:int,k:int,spent:int)->bool {
    &&& 0<=k<64
    &&& all_ok(a,p,r,k)
    &&& if a[r].args@[k]>=r {
        spent==board_cost(a,p,r,k)
    } else {
        normal(a,p,0,a[r].args@[k] as int).is_none() && spent==board_cost(a,p,r,k+1)
    }
}

proof fn bad_prefix(a: Seq<App>, defs: Seq<usize>, root: int, k: int, bad: int)
    requires first_bad(a,defs,root,bad), all_ok(a,defs,root,k), 0<=k<=64,
    ensures k<=bad,
        a[root].args@[k]<root,
        normal(a,defs,0,a[root].args@[k] as int)==Some(if k==bad {1usize} else {0usize}),
        board_cost(a,defs,root,k+1)<=board_cost(a,defs,root,bad+1),
{
    if bad<k {
        assert(normal(a,defs,0,a[root].args@[bad] as int)==Some(0usize));
    }
    prefix_cost(a,defs,root,k+1,bad+1);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        *final(fuel) <= *old(fuel),
        // A missing root is rejected before a charge. A malformed node
        // encountered along a path costs one visit, just like a leaf.
        *old(fuel) <= *final(fuel) + path_cost(arena@,defs@,root as int),
        matches!(r, Err(ReductionError::Invalid)) ==>
            normal(arena@,defs@,vars,root as int).is_none()
            && *old(fuel) == *final(fuel) + path_cost(arena@,defs@,root as int),
        matches!(r, Err(ReductionError::Limit)) ==>
            *old(fuel) < path_cost(arena@,defs@,root as int),
        !matches!(r, Err(ReductionError::BadBit(_))),
        normal(arena@,defs@,vars,root as int).is_some() ==>
            if path_cost(arena@,defs@,root as int) <= *old(fuel) { r.is_ok() }
            else { matches!(r, Err(ReductionError::Limit)) },
        matches!(r, Err(ReductionError::Limit)) ==> *final(fuel)==0,
        r.is_ok() ==> *final(fuel) + path_cost(arena@,defs@,root as int) == *old(fuel)
            && *final(fuel) < *old(fuel),
        r.is_ok() ==> normal(arena@,defs@,vars,root as int) == Some(r.unwrap()),
        r.is_ok() ==> (if vars==0 {r.unwrap()<2} else {r.unwrap()<vars}),
))]
pub fn reduce(
    arena: &[App],
    defs: &[usize],
    vars: usize,
    root: usize,
    fuel: &mut usize,
) -> Result<usize, ReductionError> {
    let mut i = root;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant *fuel <= *old(fuel),
            *fuel + path_cost(arena@,defs@,root as int)
                == *old(fuel) + path_cost(arena@,defs@,i as int),
            normal(arena@,defs@,vars,root as int) == normal(arena@,defs@,vars,i as int),
        decreases i,
    ))]
    loop {
        if i >= arena.len() {
            return Err(ReductionError::Invalid);
        }
        if *fuel == 0 {
            #[cfg(verus_keep_ghost)]
            proof! { path_positive(arena@,defs@,i as int); }
            return Err(ReductionError::Limit);
        }
        *fuel -= 1;
        let node = &arena[i];
        let id = node.id;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(defs.len()<=usize::MAX);
            if id==VAR || id<2 {assert(path_cost(arena@,defs@,i as int)==1);}
        }
        if id == VAR || id < 2 {
            if !node.args.is_empty() {
                return Err(ReductionError::Invalid);
            }
            return if id == VAR && i < vars {
                Ok(i)
            } else if vars == 0 && id < 2 {
                Ok(id)
            } else {
                Err(ReductionError::Invalid)
            };
        }
        if id == 2 || id >= defs.len() || defs[id] >= node.args.len() {
            return Err(ReductionError::Invalid);
        }
        let child = node.args[defs[id]];
        if child >= i {
            return Err(ReductionError::Invalid);
        }
        i = child;
    }
}

// A new definition can only use the already normalized prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        *final(fuel) <= *old(fuel),
        *old(fuel) <= *final(fuel) + path_cost(arena@,old(defs)@,root as int),
        matches!(r, Err(ReductionError::Limit)) ==> *final(fuel)==0
            && *old(fuel)<path_cost(arena@,old(defs)@,root as int),
        matches!(r, Err(ReductionError::Invalid)) ==>
            *old(fuel)==*final(fuel) || (normal(arena@,old(defs)@,vars,root as int).is_none()
                && *old(fuel)==*final(fuel)+path_cost(arena@,old(defs)@,root as int)),
        !matches!(r, Err(ReductionError::BadBit(_))),
        r.is_err() ==> final(defs)@ == old(defs)@,
        r.is_ok() ==> *final(fuel) + path_cost(arena@,old(defs)@,root as int) == *old(fuel)
            && *final(fuel) < *old(fuel),
        r.is_ok() ==> term+1==old(defs).len() && term>=3 && vars>0 &&
            old(defs)@[term as int]==VAR &&
            final(defs)@ == old(defs)@.update(term as int,final(defs)@[term as int]) &&
            final(defs)@[term as int]<vars &&
            normal(arena@,old(defs)@,vars,root as int)==Some(final(defs)@[term as int]),
        r.is_ok() ==> forall |args:Seq<bool>| args.len()==vars ==>
            #[trigger] instantiate(arena@,old(defs)@,args,root as int) ==
                Some(args[final(defs)@[term as int] as int]),
))]
pub fn declare(
    arena: &[App],
    defs: &mut [usize],
    term: usize,
    vars: usize,
    root: usize,
    fuel: &mut usize,
) -> Result<(), ReductionError> {
    #[cfg(verus_keep_ghost)]
    proof! {if root<arena.len() { path_positive(arena@,defs@,root as int); }}
    if term < 3
        || term >= defs.len()
        || term + 1 != defs.len()
        || defs[term] != VAR
        || vars == 0
        || arity(term, usize::MAX) != Some(vars)
    {
        return Err(ReductionError::Invalid);
    }
    match reduce(arena, defs, vars, root, fuel) {
        Err(e) => Err(e),
        Ok(v) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |args:Seq<bool>| args.len()==vars implies
                    #[trigger] instantiate(arena@,defs@,args,root as int)==Some(args[v as int]) by {
                    substitution(arena@,defs@,vars,root as int,v,args);
                }
            }
            defs[term] = v;
            Ok(())
        }
    }
}

// Check the 64 independent bit equalities of the actual conclusion.
// No reference to the source hypothesis is available to this function.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        *final(fuel) <= *old(fuel),
        board_shape(arena@,root as int) ==>
            *old(fuel)<=*final(fuel)+board_cost(arena@,defs@,root as int,64),
        matches!(r, Err(ReductionError::Invalid)) && all_ok(arena@,defs@,root as int,0) ==>
            exists |k:int| #[trigger] invalid_column(arena@,defs@,root as int,k,*old(fuel)-*final(fuel)),
        forall |j:int| #[trigger] first_bad(arena@,defs@,root as int,j) ==>
            if board_cost(arena@,defs@,root as int,j+1) <= *old(fuel) {
                r == Err::<(),ReductionError>(ReductionError::BadBit(j as usize))
            } else { matches!(r, Err(ReductionError::Limit)) },
        all_ok(arena@,defs@,root as int,64) ==>
            if board_cost(arena@,defs@,root as int,64) <= *old(fuel) { r.is_ok() }
            else { matches!(r, Err(ReductionError::Limit)) },
        r.is_ok() ==> all_ok(arena@,defs@,root as int,64)
            && *final(fuel) + board_cost(arena@,defs@,root as int,64)==*old(fuel)
            && *final(fuel) + 64 <= *old(fuel),
        matches!(r, Err(ReductionError::Limit)) ==> *final(fuel)==0 &&
            exists |k:int| #[trigger] short_column(arena@,defs@,root as int,k,*old(fuel) as int),
        match r {
            Err(ReductionError::BadBit(k)) => first_bad(arena@,defs@,root as int,k as int)
                && *final(fuel) + board_cost(arena@,defs@,root as int,k+1)==*old(fuel),
            _ => true,
        },
))]
pub fn close_board(
    arena: &[App],
    defs: &[usize],
    root: usize,
    fuel: &mut usize,
) -> Result<(), ReductionError> {
    if root >= arena.len() || arena[root].id != 2 || arena[root].args.len() != 64 {
        return Err(ReductionError::Invalid);
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=64, *fuel + k <= *old(fuel), all_ok(arena@,defs@,root as int,k as int),
            *fuel + board_cost(arena@,defs@,root as int,k as int)==*old(fuel),
        decreases 64-k,
    ))]
    while k < 64 {
        let bit = arena[root].args[k];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j:int| #[trigger] first_bad(arena@,defs@,root as int,j) implies
                k<=j && bit<root &&
                normal(arena@,defs@,0,bit as int)==Some(if k==j {1usize} else {0usize}) &&
                board_cost(arena@,defs@,root as int,k+1)<=board_cost(arena@,defs@,root as int,j+1)
            by { bad_prefix(arena@,defs@,root as int,k as int,j); }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if board_shape(arena@,root as int) {
                prefix_cost(arena@,defs@,root as int,k+1,64);
            }
            if bit>=root {
                assert(invalid_column(arena@,defs@,root as int,k as int,*old(fuel)-*fuel));
            }
        }
        if bit >= root {
            return Err(ReductionError::Invalid);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if all_ok(arena@,defs@,root as int,64) {
                prefix_cost(arena@,defs@,root as int,k+1,64);
                assert(normal(arena@,defs@,0,bit as int)==Some(0usize));
            }
            assert(board_cost(arena@,defs@,root as int,k+1)
                == board_cost(arena@,defs@,root as int,k as int)+path_cost(arena@,defs@,bit as int));
        }
        let value = match reduce(arena, defs, 0, bit, fuel) {
            Ok(v) => v,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if e==ReductionError::Limit {
                        assert(short_column(arena@,defs@,root as int,k as int,*old(fuel) as int));
                    }
                    if e==ReductionError::Invalid {
                        assert(invalid_column(arena@,defs@,root as int,k as int,*old(fuel)-*fuel));
                    }
                }
                return Err(e);
            }
        };
        if value != 0 {
            return Err(ReductionError::BadBit(k));
        }
        #[cfg(verus_keep_ghost)]
        proof! { substitution(arena@,defs@,0,bit as int,value,Seq::empty()); }
        k += 1;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub proof fn formal_marker()
    ensures VAR==usize::MAX,
{
}

pub struct Definition {
    pub arena:Seq<App>,
    pub root:usize,
    pub vars:usize,
}

// Expand the callee in its original prefix, then continue at the chosen
// argument in the caller. No projection table or hypothesis is an input.
pub open spec fn expand(d:Seq<Definition>,a:Seq<App>,vars:usize,i:int)->Option<usize>
    decreases d.len(),i,
{
    if i<0 || i>=a.len() {None} else {
        let h=a[i].id;
        let xs=a[i].args@;
        if h==VAR {
            if i<vars && xs.len()==0 {Some(i as usize)} else {None}
        } else if h<2 {
            if vars==0 && xs.len()==0 {Some(h)} else {None}
        } else if h==2 || h-3>=d.len() {None}
        else {
            let body=d[h-3];
            let formal=expand(d.take(h-3),body.arena,body.vars,body.root as int);
            if xs.len()!=body.vars || formal.is_none() || formal.unwrap()>=xs.len() {None}
            else {
                let j=xs[formal.unwrap() as int];
                if j<i {expand(d,a,vars,j as int)} else {None}
            }
        }
    }
}

pub(crate) proof fn literal_ok(d:Seq<Definition>,a:Seq<App>,i:int)
    requires 0<=i<a.len(),a[i].id==0,a[i].args@.len()==0,
    ensures expand(d,a,0,i)==Some(0usize),
{
    assert(VAR==usize::MAX);
}

pub(crate) open spec fn projection(d:Seq<Definition>,p:Seq<usize>,h:int)->bool {
    let b=d[h-3];
    &&& 3<=h<d.len()+3 && h<p.len()
    &&& b.vars==crate::machine::arity(h as usize)
    &&& p[h]<b.vars
    &&& expand(d.take(h-3),b.arena,b.vars,b.root as int)==Some(p[h])
}

pub(crate) open spec fn agrees(d:Seq<Definition>,p:Seq<usize>)->bool {
    forall |h:int| 3<=h<d.len()+3 ==> #[trigger] projection(d,p,h)
}

pub(crate) proof fn expansion(d:Seq<Definition>,p:Seq<usize>,a:Seq<App>,v:usize,i:int,j:usize)
    requires agrees(d,p),crate::machine::formed(a,d.len() as int+3,v as int),
        normal(a,p,v,i)==Some(j),
    ensures expand(d,a,v,i)==Some(j),
    decreases i,
{
    assert(0<=i<a.len());
    let h=a[i].id;
    if 2<h<VAR {
        assert(i>=v && h<d.len()+3);
        assert(projection(d,p,h as int));
        let child=a[i].args@[p[h as int] as int];
        assert(child<i);
        expansion(d,p,a,v,child as int,j);
    }
}

pub(crate) proof fn extend(d:Seq<Definition>,p:Seq<usize>,b:Definition,q:Seq<usize>)
    requires agrees(d,p),p.len()==d.len()+3, q.len()==p.len()+1,
        q.take(p.len() as int)==p, b.vars==crate::machine::arity(p.len() as usize),
        q[p.len() as int]<b.vars,
        expand(d,b.arena,b.vars,b.root as int)==Some(q[p.len() as int]),
    ensures agrees(d.push(b),q),
{
    assert forall |h:int| 3<=h<d.push(b).len()+3 implies
        #[trigger] projection(d.push(b),q,h) by {
        assert(ext_equal(d.push(b).take(h-3),d.take(h-3)));
        if h<p.len() {
            assert(projection(d,p,h));
            assert(q[h]==p[h]);
        } else {
            assert(ext_equal(d.take(h-3),d));
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (term<prior),
        r.is_some() ==> r.unwrap()==if term<2{0int}else if term==2 || (25<=term && term<89){64int}else if 113<=term && term<129{4int}else{2int},
))]
pub fn arity(term: usize, prior: usize) -> Option<usize> {
    if term >= prior {
        None
    } else if term < 2 {
        Some(0)
    } else if term == 2 || (term >= 25 && term < 89) {
        Some(64)
    } else if term >= 113 && term < 129 {
        Some(4)
    } else {
        Some(2)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match (wanted,saved){
        (Need(a,b), Equal(x,y)) => a==x && b==y,
        _=>false,
    },
))]
pub fn discharge(wanted: Entry, saved: Entry) -> bool {
    match (wanted, saved) {
        (Need(a, b), Equal(x, y)) => a == x && b == y,
        _ => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match (target,proof) {
        (Expr(a),Proof(b)) => Some((Proof(a),Need(a,b))),
        _=>None,
    },
))]
pub fn convert(target: Entry, proof: Entry) -> Option<(Entry, Entry)> {
    match (target, proof) {
        (Expr(a), Proof(b)) => Some((Proof(a), Need(a, b))),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match top {
        Need(a,b)=>if cmd==0x18 && a==b {Some(None)}
            else if cmd==0x19 {Some(Some(Need(b,a)))}else{None},
        _=>None,
    },
))]
pub fn reflexive_or_symmetric(cmd: usize, top: Entry) -> Option<Option<Entry>> {
    match top {
        Need(a, b) if cmd == 0x18 && a == b => Some(None),
        Need(a, b) if cmd == 0x19 => Some(Some(Need(b, a))),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (left!=usize::MAX && left==right && n==m),
))]
pub fn congruent_head(left: usize, right: usize, n: usize, m: usize) -> bool {
    left != usize::MAX && left == right && n == m
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match top {
        Expr(x)=> if !theorem && !board && !hyp {Some(x)}else{None},
        Proof(x)=> if theorem && board && hyp {Some(x)}else{None},
        _=>None
    },
))]
pub fn finish(top: Entry, theorem: bool, board: bool, hyp: bool) -> Option<usize> {
    match top {
        Expr(x) if !theorem && !board && !hyp => Some(x),
        Proof(x) if theorem && board && hyp => Some(x),
        _ => None,
    }
}
