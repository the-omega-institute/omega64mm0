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

// One column of a complete word witness, including the top carry or borrow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (if sub {
        (a as int) - (b as int) - (incoming as int) == (r.0 as int) - 2*(r.1 as int)
    } else {
        (a as int) + (b as int) + (incoming as int) == (r.0 as int) + 2*(r.1 as int)
    }),
))]
pub fn column(a: bool, b: bool, incoming: bool, sub: bool) -> (bool, bool) {
    let left = if sub { !a } else { a };
    (a ^ b ^ incoming, (left && b) || ((left || b) && incoming))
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
