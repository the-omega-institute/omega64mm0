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
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        *final(fuel) <= *old(fuel),
        !matches!(r, Err(ReductionError::BadBit(_))),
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
            normal(arena@,defs@,vars,root as int) == normal(arena@,defs@,vars,i as int),
        decreases i,
    ))]
    loop {
        if i >= arena.len() {
            return Err(ReductionError::Invalid);
        }
        if *fuel == 0 {
            return Err(ReductionError::Limit);
        }
        *fuel -= 1;
        let node = &arena[i];
        let id = node.id;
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
        r.is_err() ==> final(defs)@ == old(defs)@,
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
        r.is_ok() ==> all_ok(arena@,defs@,root as int,64),
        match r {
            Err(ReductionError::BadBit(k)) => k<64 && all_ok(arena@,defs@,root as int,k as int)
                && normal(arena@,defs@,0,arena@[root as int].args@[k as int] as int)==Some(1usize),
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
        invariant k<=64, *fuel <= *old(fuel), all_ok(arena@,defs@,root as int,k as int),
        decreases 64-k,
    ))]
    while k < 64 {
        let bit = arena[root].args[k];
        if bit >= root {
            return Err(ReductionError::Invalid);
        }
        let value = match reduce(arena, defs, 0, bit, fuel) {
            Ok(v) => v,
            Err(e) => return Err(e),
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
pub(crate) struct Definition {
    pub arena:Seq<App>,
    pub root:usize,
    pub vars:usize,
}

// Expand the callee in its original prefix, then continue at the chosen
// argument in the caller. No projection table or hypothesis is an input.
pub(crate) open spec fn expand(d:Seq<Definition>,a:Seq<App>,vars:usize,i:int)->Option<usize>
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

// MM0 terms 17..20 are same00..11 and 21..24 are noPair00..11.
// Zero is a skipped gate, never a term reference in this representation.
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn passes(id: u8) -> bool {
    id==0 || id==17 || id==20 || (21<=id && id<=23)
}

pub open spec fn selected(ids: [u8;6]) -> bool {
    passes(ids[0]) && passes(ids[1]) && passes(ids[2])
        && passes(ids[3]) && passes(ids[4]) && passes(ids[5])
}

pub open spec fn gates(ids:[u8;6],op:u64,x:u64,y:u64,w:u64)->bool {
    forall |j:u32| j<6 ==> #[trigger] ids[j as int] ==
        if op==15 {
            if x>>j&1==0 {0int} else {17+2*(w>>j&1)+(y>>j&1)}
        } else if j==5 {0int} else {21+2*(w>>j&1)+(w>>(j+1)&1)}
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(id =>
    requires j<6, op==15 || op==19,
    ensures id==0 || 17<=id<=24,
        op==15 ==> passes(id) == ((x >> j & 1)==0 || (w >> j & 1)==(y >> j & 1)),
        op==19 ==> passes(id) == (j==5 || (w >> j & 3)!=3),
        op==15 ==> id == if x >> j & 1 == 0 {0int} else {17 + 2*(w >> j & 1) + (y >> j & 1)},
        op==19 ==> id == if j==5 {0int} else {21 + 2*(w >> j & 1) + (w >> (j+1) & 1)},
))]
fn filter_term(op: u64, x: u64, y: u64, w: u64, j: u32) -> u8 {
    let a = w >> j & 1;
    let b = if op == 15 {
        y >> j & 1
    } else {
        w >> (j + 1) & 1
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a <= 1 && b <= 1 && (op == 19 ==> ((w >> j & 3 == 3) == (a == 1 && b == 1))))
            by(bit_vector) requires j<6, a==w >> j & 1,
            b==if op==15 {y >> j & 1} else {w >> (j+1) & 1};
    }
    if op == 15 {
        if x >> j & 1 == 0 {
            0
        } else {
            (17 + 2 * a + b) as u8
        }
    } else if j == 5 {
        0
    } else {
        (21 + 2 * a + b) as u8
    }
}

// This constructs the ordered applications, never the claimed output.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (w<64 && ((op==15 && x<64 && y & !x == 0)
        || (op==19 && x==0 && y==0))),
        r.is_some() ==> forall |j:int| 0<=j<6 ==>
            (#[trigger] r.unwrap()[j] == 0 || 17<=r.unwrap()[j]<=24),
        r.is_some() && op==15 ==> selected(r.unwrap()) == (w & x == y),
        r.is_some() ==> gates(r.unwrap(),op,x,y,w),
        r.is_some() && op==19 ==> selected(r.unwrap()) == (w%4!=3 && (w/2)%4!=3
            && (w/4)%4!=3 && (w/8)%4!=3 && w/16!=3),
))]
pub fn filter_terms(op: u64, x: u64, y: u64, w: u64) -> Option<[u8; 6]> {
    if w >= 64 || !((op == 15 && x < 64 && y & !x == 0) || (op == 19 && x == 0 && y == 0)) {
        return None;
    }
    let ids = [
        filter_term(op, x, y, w, 0),
        filter_term(op, x, y, w, 1),
        filter_term(op, x, y, w, 2),
        filter_term(op, x, y, w, 3),
        filter_term(op, x, y, w, 4),
        filter_term(op, x, y, w, 5),
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall |j:int| 0<=j<6 implies
            (#[trigger] ids[j] == 0 || 17<=ids[j]<=24) by {
            assert(j==0 || j==1 || j==2 || j==3 || j==4 || j==5);
        }
        assert forall |j:u32| j<6 implies #[trigger] ids[j as int] ==
            if op==15 {
                if x>>j&1==0 {0int} else {17+2*(w>>j&1)+(y>>j&1)}
            } else if j==5 {0int} else {21+2*(w>>j&1)+(w>>(j+1)&1)} by {
            assert(j==0 || j==1 || j==2 || j==3 || j==4 || j==5);
        }
        if op==15 {
            assert((w & x == y) == (
                (x >> 0 & 1 == 0 || (w >> 0 & 1)==(y >> 0 & 1))
                && (x >> 1 & 1 == 0 || (w >> 1 & 1)==(y >> 1 & 1))
                && (x >> 2 & 1 == 0 || (w >> 2 & 1)==(y >> 2 & 1))
                && (x >> 3 & 1 == 0 || (w >> 3 & 1)==(y >> 3 & 1))
                && (x >> 4 & 1 == 0 || (w >> 4 & 1)==(y >> 4 & 1))
                && (x >> 5 & 1 == 0 || (w >> 5 & 1)==(y >> 5 & 1))))
                by(bit_vector) requires x<64, y & !x == 0;
        } else {
            assert((w%4!=3 && (w/2)%4!=3 && (w/4)%4!=3 && (w/8)%4!=3 && w/16!=3)
                == (w>>0 & 3 != 3 && w>>1 & 3 != 3 && w>>2 & 3 != 3
                    && w>>3 & 3 != 3 && w>>4 & 3 != 3)) by(bit_vector) requires w<64;
        }
    }
    Some(ids)
}

// One column of a complete word witness, including the top carry or borrow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (a ^ b ^ incoming), (if sub {
        (a as int) - (b as int) - (incoming as int) == (r.0 as int) - 2*(r.1 as int)
    } else {
        (a as int) + (b as int) + (incoming as int) == (r.0 as int) + 2*(r.1 as int)
    }),
))]
pub fn column(a: bool, b: bool, incoming: bool, sub: bool) -> (bool, bool) {
    let left = if sub { !a } else { a };
    (a ^ b ^ incoming, (left && b) || ((left || b) && incoming))
}

// A word carries both the modulo result and all 64 incoming flags.
// Each row of the MM0 arithmetic table selects digit * 2 + outgoing flag.
pub struct Step {
    pub a: u64,
    pub b: u64,
    pub sub: bool,
    pub value: u64,
    pub overflow: bool,
    pub incoming: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn next_flags(s: Step) -> u64 {
    let x = if s.sub { !s.a } else { s.a };
    (x & s.b) | ((x | s.b) & s.incoming)
}

pub open spec fn complete(s: Step) -> bool {
    &&& s.incoming == (s.a ^ s.b ^ s.value)
    &&& (s.incoming & 1) == 0
    &&& s.incoming == (next_flags(s) << 1)
    &&& s.overflow == ((next_flags(s) >> 63) == 1)
    &&& if s.sub {
        s.a - s.b == s.value - 0x10000000000000000 * (s.overflow as int)
    } else {
        s.a + s.b == s.value + 0x10000000000000000 * (s.overflow as int)
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(s =>
    ensures s.a==a, s.b==b, s.sub==sub, complete(s),
        s.overflow == if sub { a<b } else { a + b >= 0x10000000000000000 },
))]
pub fn word(a: u64, b: u64, sub: bool) -> Step {
    let value = if sub {
        a.wrapping_sub(b)
    } else {
        a.wrapping_add(b)
    };
    let overflow = if sub { a < b } else { value < a };
    let incoming = a ^ b ^ value;
    #[cfg(verus_keep_ghost)]
    proof! {
        let x=if sub{!a}else{a};
        let flags=(x & b) | ((x | b) & incoming);
        assert(incoming & 1 == 0 && incoming == flags << 1 && overflow == (flags >> 63 == 1))
            by(bit_vector)
            requires
                value == (if sub { if a<b { 0x10000000000000000 + a - b } else { a - b } }
                    else { if value<a { a + b - 0x10000000000000000 } else { a + b } }),
                overflow == (if sub {a<b}else{value<a}),
                incoming == (a^b^value),
                x == (if sub{!a}else{a}),
                flags == ((x & b) | ((x | b) & incoming));
    }
    Step {
        a,
        b,
        sub,
        value,
        overflow,
        incoming,
    }
}

impl Step {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some()==(w<64),
            r.is_some() ==> r.unwrap().0<8 && r.unwrap().1<4,
            r.is_some() ==> r.unwrap().0 == 4*((self.a>>w)&1) + 2*((self.b>>w)&1) + ((self.incoming>>w)&1),
            r.is_some() && complete(*self) ==> r.unwrap().1 == 2*((self.value>>w)&1)
                + if w==63 {self.overflow as int} else {((self.incoming>>(w+1))&1) as int},
    ))]
    pub fn position(&self, w: u32) -> Option<(u8, usize)> {
        if w >= 64 {
            return None;
        }
        let a = self.a;
        let b = self.b;
        let c = self.incoming;
        let x = (a >> w) & 1;
        let y = (b >> w) & 1;
        let z = (c >> w) & 1;
        let (digit, flag) = column(x == 1, y == 1, z == 1, self.sub);
        #[cfg(verus_keep_ghost)]
        proof! {
            let v=self.value;
            let sub=self.sub;
            let o=next_flags(*self);
            let left=if sub{!a}else{a};
            assert(x<=1 && y<=1 && z<=1) by(bit_vector)
                requires w<64, x==(a>>w)&1, y==(b>>w)&1, z==(c>>w)&1;
            if complete(*self) {
                assert(((v>>w)&1) == (x^y^z)
                    && ((o>>w)&1)==(if w==63 {o>>63} else {(c>>(w+1))&1})
                    && ((o>>w)&1)==(if ((if sub{x==0}else{x==1}) && y==1)
                        || (((if sub{x==0}else{x==1}) || y==1) && z==1) {1u64} else {0u64}))
                    by(bit_vector)
                    requires w<64, x==(a>>w)&1, y==(b>>w)&1, z==(c>>w)&1,
                        left==(if sub{!a}else{a}),
                        o==((left & b) | ((left | b) & c)),
                        c==(a^b^v), c==(o<<1);
                assert(((v>>w)&1) == (digit as u64)) by(bit_vector)
                    requires x<=1,y<=1,z<=1, ((v>>w)&1)==(x^y^z),
                        digit==((x==1)^(y==1)^(z==1));
                assert(((o>>w)&1) == (flag as u64));
            }
        }
        Some((
            (4 * x + 2 * y + z) as u8,
            2 * (digit as usize) + flag as usize,
        ))
    }
}

// The first live counter residue. Smaller residues cannot reach the next
// multiple of span even when every remaining bit is one.
#[cfg_attr(verus_keep_ghost, verus_spec(first =>
    ensures first <= span,
        first + remaining >= span,
        first > 0 ==> first + remaining == span,
))]
pub fn first_live(span: usize, remaining: usize) -> usize {
    if remaining < span {
        span - remaining
    } else {
        0
    }
}

// A one crosses the boundary exactly when the next residue is zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires n < span,
    ensures r.0 < span, r.1 == (n + 1 == span),
        n + 1 == r.0 + (if r.1 { span as int } else { 0int }),
))]
pub fn increment(n: usize, span: usize) -> (usize, bool) {
    if n + 1 == span {
        (0, true)
    } else {
        (n + 1, false)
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
