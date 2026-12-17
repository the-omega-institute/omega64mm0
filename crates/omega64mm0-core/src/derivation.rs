use crate::Goal;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Little-endian "O64K1" followed by two reserved zero bytes and version 1.
pub const CLOSED: u64 = 0x0100_0031_4b34_364f;

#[derive(Clone, Copy, Debug)]
pub struct Node {
    pub op: u64,
    pub refs: u64,
    pub x: u64,
    pub y: u64,
    pub z: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Shape,
    Graph(usize),
    Premise(usize),
    Rule(usize),
    Conclusion(usize),
}

// K0 ground relations. Ghost definitions are erased from the native binary.
#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn premise(d: Seq<Goal>, i: int, reference: bool, raw: u64, v: u64) -> bool {
    if reference { raw < i && d[raw as int].out == v } else { raw == v }
}

pub open spec fn inputs(d: Seq<Goal>, i: int, n: Node) -> bool {
    premise(d, i, n.refs & 1 != 0, n.x, d[i].x)
    && premise(d, i, n.refs & 2 != 0, n.y, d[i].y)
    && premise(d, i, n.refs & 4 != 0, n.z, d[i].z)
}

pub open spec fn arity(g: Goal, refs: u64) -> bool {
    let op = g.op;
    1 <= op <= 33 && refs < 8
    && (op == 19 ==> refs == 0 && g.x == 0)
    && (op <= 4 || op == 6 || 17 <= op <= 20 || op == 32 ==> refs < 2 && g.y == 0)
    && (op != 7 && op != 8 && op != 10 && op != 13 && op != 33 ==> refs < 4 && g.z == 0)
}

// A board is a predicate on all 64 positions, including every zero.
pub open spec fn at(g: Goal, i: u64) -> bool {
    let member = (g.out >> i) & 1 == 1;
    let input = (g.x >> i) & 1 != 0;
    let transposed = (8 * (i % 8) + i / 8) as u64;
    if g.op == 1 { member == (input && i / 8 == i % 8) }
    else if g.op == 2 { member == (input && i / 8 != i % 8) }
    else if g.op == 3 { member == ((g.x >> transposed) & 1 != 0) }
    else if g.op == 15 { member == ((i & g.x) == g.y) }
    else { member == (i % 4 != 3 && (i/2) % 4 != 3 && (i/4) % 4 != 3
                      && (i/8) % 4 != 3 && i/16 != 3) }
}

pub open spec fn board(g: Goal) -> bool {
    (g.op == 15 ==> g.x < 64 && g.y & !g.x == 0)
    && forall |i:u64| i < 64 ==> #[trigger] at(g,i)
}

pub open spec fn kept(g: Goal, i: u32) -> bool {
    let shift = (6*i) as u32;
    (g.out >> shift) % 64 == ((g.x >> shift) % 64) / 8 * 8
}

pub open spec fn projected(g: Goal) -> bool {
    g.out >> 60 == 0 && forall |i:u32| i < 10 ==> #[trigger] kept(g,i)
}

pub open spec fn digits(w: u64, base: u64, n: int, target: u64) -> int
    decreases n,
{
    if n <= 0 || base < 2 { 0 } else {
        (if w % base == target { 1int } else { 0int })
        + digits((w / base) as u64, base, n-1, target)
    }
}

pub open spec fn divisions(a: u64, b: u64) -> int
    decreases b,
{
    if b == 0 { 0 } else { 1 + divisions(b, (a % b) as u64) }
}

pub open spec fn lane(w: u64, i: u32) -> int {
    ((w >> ((10*i) as u32)) % 1024) as int
}

pub open spec fn legal(g: Goal, i: u32) -> bool {
    lane(g.x,i) <= 511 && lane(g.y,i) <= 511 && lane(g.z,i) <= 511
}

pub open spec fn lacks(g: Goal, i: u32) -> bool {
    lane(g.x,i) < lane(g.z,i)
}

pub open spec fn next_digit(g: Goal, i: u32) -> int {
    lane(g.x,i) - lane(g.z,i) + lane(g.y,i)
}

pub open spec fn updated(g: Goal, i: u32) -> bool {
    lane(g.out,i) == next_digit(g,i) && lane(g.out,i) <= 511
}

pub open spec fn lane_domain(g: Goal) -> bool {
    g.y < 0x1000000000000000 && g.z < 0x1000000000000000
    && (forall |i:u32| i<6 ==> #[trigger] legal(g,i))
    && ((exists |i:u32| i<6 && #[trigger] lacks(g,i))
        || (forall |i:u32| i<6 ==> #[trigger] next_digit(g,i) <= 511))
}

pub open spec fn lanes(g: Goal) -> bool {
    g.y < 0x1000000000000000 && g.z < 0x1000000000000000
    && (forall |i:u32| i<6 ==> #[trigger] legal(g,i))
    && if exists |i:u32| i<6 && #[trigger] lacks(g,i) {
        if g.op == 8 { g.out == 0 } else { g.out == g.x }
    } else if g.op == 8 {
        g.out == 1 && forall |i:u32| i<6 ==> #[trigger] next_digit(g,i) <= 511
    } else {
        g.out >> 60 == g.x >> 60 && forall |i:u32| i<6 ==> #[trigger] updated(g,i)
    }
}

pub open spec fn quotient_pair(g: Goal, q: u64, r: u64) -> bool {
    g.y > 0 && g.x == q * g.y + r
    && (if g.op <= 12 { g.x > 0 && 1 <= r <= g.y } else { r < g.y })
    && (if g.op == 11 || g.op == 30 { g.out == q } else { g.out == r })
}

pub open spec fn division(g: Goal) -> bool {
    exists |q:u64, r:u64| #[trigger] quotient_pair(g, q, r)
}

pub open spec fn signed(w: u64, i: u64) -> int {
    let low = ((w >> ((16*(3-i)) as u64)) % 65536) as int;
    if low >= 32768 { low - 65536 } else { low }
}

pub proof fn sign_extend(w: u64)
    ensures (w as i16) as int ==
        if w % 65536 >= 32768 { w % 65536 - 65536 } else { (w % 65536) as int },
{
    assert((w as i16) as int ==
        if w % 65536 >= 32768 { w % 65536 - 65536 } else { (w % 65536) as int }) by(bit_vector);
}

// Hamilton's table has a negative sign on the three squares and the
// anti-cyclic pairs. A left conjugation flips every non-scalar input.
pub open spec fn contribution(g: Goal, i: u64) -> int {
    let j = i ^ g.z;
    let v = signed(g.x,i) * signed(g.y,j);
    let reverse = i != 0 && j != 0 && (i == j || (i == 2 && j == 1)
        || (i == 3 && j == 2) || (i == 1 && j == 3));
    if reverse == (g.op != 33 && i != 0) { v } else { -v }
}

pub open spec fn partial(g: Goal, n: u64) -> int {
    (if n >= 1 { contribution(g,0) } else { 0int })
    + (if n >= 2 { contribution(g,1) } else { 0int })
    + (if n >= 3 { contribution(g,2) } else { 0int })
    + (if n >= 4 { contribution(g,3) } else { 0int })
}

pub open spec fn hamilton(g: Goal) -> bool {
    g.z < 4 && -4294967296 <= partial(g,4) <= 4294967296
    && partial(g,4) == (g.out as i64) as int
}

// K0's result relation for one observation, independent of the producer.
// Only the rule dispatcher unfolds it. Callers use the established relation.
#[verifier::opaque]
pub open spec fn meaning(g: Goal) -> bool {
    let x = g.x;
    let y = g.y;
    let z = g.z;
    let v = g.out;
    let modulus = 0x10000000000000000int;
    match g.op {
        1 | 2 | 3 | 15 | 19 => board(g),
        4 => v == digits(x,2,64,1),
        5 => y < 64 && v % 64 == y && v >> 60 == ((x >> 60) ^ 8)
            && (v >> 6) % 0x40000000000000 == x % 0x40000000000000,
        6 => v == digits(x,4,30,0),
        7 | 8 => lanes(g),
        9 | 10 | 33 => hamilton(g),
        11 | 12 | 30 | 31 => division(g),
        13 => v < 60 && (v % 3, v % 4, v % 5) == (x,y,z),
        14 => y > 0 && v == divisions(x,y),
        16 => x < 8 && y < 8 && v < 64 && v % 8 == x && v / 8 == (x ^ y),
        17 => x < 64 && v == digits((x / 8) as u64,2,3,1),
        18 => x < 64 && v / 8 == x / 8 && v % 8 == ((x % 8) ^ (x / 8)),
        20 => projected(g),
        21 | 25 => v == (x & y),
        22 => v == (x + y) % modulus,
        23 => v == (x * y) % modulus,
        24 => v == (x - y) % modulus,
        26 => v == (x | y),
        27 => v == (x ^ y),
        28 => y < 64 && v == (x << y),
        29 => y < 64 && v == (x >> y),
        32 => v == (0int - x) % modulus,
        _ => false,
    }
}

// Section 38.24. Matrix positions are row major, field coordinates are
// packed as 8*q+d. This permutation is distinct from Morton interleaving.
pub open spec fn cell(r: u64, c: u64) -> u64 {
    (8 * (r ^ c) + r) as u64
}

pub proof fn coordinates(r: u64, c: u64)
    requires r < 8, c < 8,
    ensures
        cell(r,c) < 64,
        cell(r,c) % 8 == r,
        cell(r,c) / 8 == (r ^ c),
        ((cell(r,c) % 8) ^ (cell(r,c) / 8)) == c,
        cell(c,r) / 8 == cell(r,c) / 8,
        cell(c,r) % 8 == ((cell(r,c) % 8) ^ (cell(r,c) / 8)),
        (cell(r,c) < 8) == (r == c),
{
    assert((r ^ c) < 8 && (r ^ c) == (c ^ r) &&
        (r ^ (r ^ c)) == c && ((r ^ c) == 0) == (r == c))
        by(bit_vector) requires r < 8, c < 8;
}

// For every destination, there is one inverse pair. Its diagonal indicator
// is precisely bit i of 0xff, so this describes the whole remapped mask.
pub proof fn inverse_cell(i: u64)
    requires i < 64,
    ensures
        ((i % 8) ^ (i / 8)) < 8,
        cell(i % 8, (i % 8) ^ (i / 8)) == i,
        ((i % 8) == ((i % 8) ^ (i / 8))) == (((0xffu64 >> i) & 1) == 1),
{
    let r = (i % 8) as u64;
    let q = (i / 8) as u64;
    assert((r ^ q) < 8 && (r ^ (r ^ q)) == q)
        by(bit_vector) requires r < 8, q < 8;
    coordinates(r,r ^ q);
    assert((((0xffu64 >> i) & 1) == 1) == (i < 8))
        by(bit_vector) requires i < 64;
}

// No singleton premise. The input word may contain any subset of cells.
pub proof fn transpose_cell(g: Goal, r: u64, c: u64)
    requires g.op == 3, meaning(g), r < 8, c < 8,
    ensures
        ((g.out >> ((8*c+r) as u64)) & 1 == 1) == ((g.x >> ((8*r+c) as u64)) & 1 != 0),
        cell(c,r) == (cell(r,c) ^ (cell(r,c) / 8)),
{
    reveal(meaning);
    coordinates(r,c);
    assert(at(g,(8*c+r) as u64));
    let p = cell(r,c);
    let t = cell(c,r);
    assert(t == (p ^ (p/8))) by(bit_vector)
        requires p < 64, t < 64, t / 8 == p / 8, t % 8 == ((p % 8) ^ (p / 8));
}

pub proof fn field_views(g: Goal)
    requires meaning(g), g.op == 16 || g.op == 17 || g.op == 18,
    ensures
        g.op == 16 ==> g.out == cell(g.x,g.y),
        g.op == 17 ==> g.out == digits((g.x/8) as u64,2,3,1),
        g.op == 18 ==> g.out == cell((g.x % 8) ^ (g.x / 8), g.x % 8),
{
    reveal(meaning);
    if g.op == 16 {
        coordinates(g.x,g.y);
    } else if g.op == 18 {
        inverse_cell(g.x);
        coordinates(g.x % 8, (g.x % 8) ^ (g.x / 8));
    }
}

// The 54 retained bits are exactly the nine younger slots. No condition
// on the oldest slot can be reconstructed from the shifted result.
pub proof fn zoom_view(g: Goal, j: u64)
    requires g.op == 5, meaning(g), j < 9,
    ensures
        g.out == (((g.x & 0xf000000000000000) ^ 0x8000000000000000)
                   | ((g.x << 6) & 0x0fffffffffffffff) | g.y),
        ((g.out >> ((6*(j+1)) as u64)) & 63) == ((g.x >> ((6*j) as u64)) & 63),
{
    reveal(meaning);
    let x = g.x;
    let y = g.y;
    let v = g.out;
    assert(v == (((x & 0xf000000000000000) ^ 0x8000000000000000)
               | ((x << 6) & 0x0fffffffffffffff) | y)) by(bit_vector)
        requires y < 64, v % 64 == y, v >> 60 == ((x >> 60) ^ 8),
                 (v >> 6) % 0x40000000000000 == x % 0x40000000000000;
    assert(((v >> ((6*(j+1)) as u64)) & 63) == ((x >> ((6*j) as u64)) & 63)) by(bit_vector)
        requires j < 9, (v >> 6) % 0x40000000000000 == x % 0x40000000000000;
}

pub proof fn collision()
    ensures
        digits(0,4,30,0) == 30,
        digits(0x40000000000000,4,30,0) == 29,
        meaning(Goal { op: 5, x: 0, y: 21, z: 0, out: 0x8000000000000015 }),
        meaning(Goal { op: 5, x: 0x40000000000000, y: 21, z: 0, out: 0x8000000000000015 }),
{
    reveal(meaning);
    assert((0x8000000000000015u64 >> 60) == 8 &&
        ((0x8000000000000015u64 >> 6) % 0x40000000000000) == 0 &&
        ((0x40000000000000u64 >> 60) ^ 8) == 8 && ((0u64 >> 60) ^ 8) == 8) by(bit_vector);
    assert(digits(0,4,30,0) == 30) by(compute);
    assert(digits(0x40000000000000,4,30,0) == 29) by(compute);
}

pub proof fn exact_square()
    ensures
        meaning(Goal { op:9, x:0x8000800080008000, y:0x8000800080008000, z:0, out:4294967296 }),
        4294967296int * 4294967296int == 18446744073709551616int,
        meaning(Goal { op:23, x:4294967296, y:4294967296, z:0, out:0 }),
{
    reveal(meaning);
    assert(partial(Goal { op:9, x:0x8000800080008000, y:0x8000800080008000,
        z:0, out:4294967296 },4) == 4294967296) by(compute);
}

// Consequences of K0, with no new opcode or trusted witness.
pub proof fn radix_four(a: Goal, b: Goal, both: Goal, w: u64)
    requires
        w < 64,
        meaning(a), a.op == 15, a.x == 21, a.y == 0,
        meaning(b), b.op == 15, b.x == 42, b.y == 42,
        meaning(both), both.op == 21, both.x == a.out, both.y == b.out,
    ensures
        (((both.out >> w) & 1) == 1) == (w % 4 == 2 && (w/4) % 4 == 2 && w/16 == 2),
        (((both.out >> w) & 1) == 1) == (w == 42),
{
    reveal(meaning);
    assert(at(a,w) && at(b,w));
    let left = a.out;
    let right = b.out;
    assert(((((left & right) >> w) & 1) == 1) ==
        (((left >> w) & 1) == 1 && ((right >> w) & 1) == 1)) by(bit_vector);
    assert(((w & 21) == 0 && (w & 42) == 42) == (w == 42)) by(bit_vector) requires w < 64;
    assert((w % 4 == 2 && (w/4) % 4 == 2 && w/16 == 2) == (w == 42)) by(bit_vector);
}

pub proof fn binary_blocks(language: Goal, w: u64)
    requires w < 64, meaning(language), language.op == 19,
    ensures
        ((language.out >> w) & 1 == 1) == (w & (w >> 1) == 0),
        (w/8 + w%8 == 7 && (language.out >> w) & 1 == 1) == (w == 21 || w == 42),
        (w/8 + w%8 == 7 && (language.out >> w) & 1 == 1 && w/8 > w%8) == (w == 42),
        (w/8 + w%8 == 7 && (language.out >> w) & 1 == 1 && w/8 < w%8) == (w == 21),
{
    reveal(meaning);
    assert(at(language,w));
    assert((w%4 != 3 && (w/2)%4 != 3 && (w/4)%4 != 3 &&
        (w/8)%4 != 3 && w/16 != 3) == (w & (w>>1)==0))
        by(bit_vector) requires w<64;
    assert((w/8 + w%8 == 7 &&
        w%4 != 3 && (w/2)%4 != 3 && (w/4)%4 != 3 &&
        (w/8)%4 != 3 && w/16 != 3) == (w == 21 || w == 42))
        by(bit_vector) requires w < 64;
}

// The semantic part of check_closed's success contract. Only the input
// graph fixes the instructions. No result masks occur in the graph spec.
pub open spec fn established(p: Seq<Node>, d: Seq<Goal>) -> bool {
    &&& p.len() == d.len()
    &&& forall |j:int| 0 <= j < p.len() ==>
        d[j].op == (#[trigger] p[j]).op && inputs(d,j,p[j])
        && arity(d[j],p[j].refs) && meaning(d[j])
}

// Both readers establish this fragment. Unrelated rows (including the
// intervening count in the shifted example) supply no mathematical facts.
pub open spec fn boards(p:Seq<Node>,d:Seq<Goal>)->bool {
    &&& p.len()==d.len()
    &&& forall |j:int| 0<=j<p.len() ==> ({
        let n=#[trigger] p[j];
        &&& n.op==d[j].op && inputs(d,j,n) && arity(d[j],n.refs)
        &&& crate::board::covered(n.op) ==> meaning(d[j])
    })
}

pub open spec fn literal(n: Node, op: u64, x: u64, y: u64) -> bool {
    n.op == op && n.refs == 0 && n.x == x && n.y == y && n.z == 0
}

pub open spec fn pair(n: Node, op: u64, left: int, right: int) -> bool {
    n.op == op && n.refs == 3 && n.x == left && n.y == right && n.z == 0
}

pub open spec fn member(d: Seq<Goal>, i: int, w: u64) -> bool {
    ((d[i].out >> w) & 1) == 1
}

// Eliminate one verified plane, intersection or union at any address.
// The edge case reads the output of the named predecessor, not a literal
// of equal value. Substitution is justified by inputs and the prefix bound.
proof fn board_step(p: Seq<Node>, d: Seq<Goal>, i: int, w: u64)
    requires boards(p,d), 0 <= i < p.len(), w < 64,
        p[i].op==15 || p[i].op==21 || p[i].op==26,
    ensures
        p[i].op == 15 && p[i].refs == 0 ==>
            (member(d,i,w) == (w & p[i].x == p[i].y)),
        p[i].op == 21 && p[i].refs == 3 ==>
            (member(d,i,w) == (member(d,p[i].x as int,w) && member(d,p[i].y as int,w))),
        p[i].op == 26 && p[i].refs == 3 ==>
            (member(d,i,w) == (member(d,p[i].x as int,w) || member(d,p[i].y as int,w))),
{
    reveal(meaning);
    let g = d[i];
    let n = p[i];
    assert(inputs(d,i,n) && meaning(g));
    let refs=n.refs;
    assert((refs == 0 ==> refs & 1 == 0 && refs & 2 == 0) &&
        (refs == 3 ==> refs & 1 != 0 && refs & 2 != 0)) by(bit_vector);
    if n.op == 15 {
        assert(at(g,w));
    } else if (n.op == 21 || n.op == 26) && n.refs == 3 {
        let x=g.x;
        let y=g.y;
        assert(n.x < i && n.y < i);
        assert(x == d[n.x as int].out && y == d[n.y as int].out);
        assert((((x & y) >> w) & 1 == 1) == (((x >> w) & 1 == 1) && ((y >> w) & 1 == 1)))
            by(bit_vector);
        assert((((x | y) >> w) & 1 == 1) == (((x >> w) & 1 == 1) || ((y >> w) & 1 == 1)))
            by(bit_vector);
    }
}

// The eleven rows beginning at 49 in the science program. The origin is
// arbitrary so that a standalone, renumbered subprogram has the same proof.
pub open spec fn interleaved_graph(p: Seq<Node>, k: int) -> bool {
    &&& 0 <= k && k+11 <= p.len()
    &&& literal(p[k],15,1,0)
    &&& literal(p[k+1],15,2,2)
    &&& literal(p[k+2],15,4,0)
    &&& literal(p[k+3],15,8,8)
    &&& literal(p[k+4],15,16,0)
    &&& literal(p[k+5],15,32,32)
    &&& pair(p[k+6],21,k,k+2)
    &&& pair(p[k+7],21,k+6,k+4)
    &&& pair(p[k+8],21,k+1,k+3)
    &&& pair(p[k+9],21,k+8,k+5)
    &&& pair(p[k+10],21,k+7,k+9)
}

pub proof fn interleaved_rows(p: Seq<Node>, d: Seq<Goal>, k: int, w: u64)
    requires boards(p,d), interleaved_graph(p,k), w < 64,
    ensures
        member(d,k+7,w) == (w & 21 == 0),
        member(d,k+9,w) == (w & 42 == 42),
        member(d,k+10,w) == (w % 4 == 2 && w/4 % 4 == 2 && w/16 == 2),
        member(d,k+10,w) == (w == 42),
{
    board_step(p,d,k+0,w);
    board_step(p,d,k+1,w);
    board_step(p,d,k+2,w);
    board_step(p,d,k+3,w);
    board_step(p,d,k+4,w);
    board_step(p,d,k+5,w);
    board_step(p,d,k+6,w);
    board_step(p,d,k+7,w);
    board_step(p,d,k+8,w);
    board_step(p,d,k+9,w);
    board_step(p,d,k+10,w);
    assert((w & 1 == 0 && w & 4 == 0 && w & 16 == 0) == (w & 21 == 0)) by(bit_vector);
    assert((w & 2 == 2 && w & 8 == 8 && w & 32 == 32) == (w & 42 == 42)) by(bit_vector);
    assert((w & 21 == 0 && w & 42 == 42) == (w == 42)) by(bit_vector) requires w<64;
    assert((w % 4 == 2 && w/4 % 4 == 2 && w/16 == 2) == (w == 42)) by(bit_vector);
}

// The complement and No11 rows are sufficient to determine the two
// survivors without assuming a direction or a result for the other graph.
pub open spec fn complement_graph(p: Seq<Node>, k: int) -> bool {
    &&& 0 <= k && k+13 <= p.len()
    &&& literal(p[k],15,9,1)
    &&& literal(p[k+1],15,9,8)
    &&& pair(p[k+2],26,k,k+1)
    &&& literal(p[k+3],15,18,2)
    &&& literal(p[k+4],15,18,16)
    &&& pair(p[k+5],26,k+3,k+4)
    &&& literal(p[k+6],15,36,4)
    &&& literal(p[k+7],15,36,32)
    &&& pair(p[k+8],26,k+6,k+7)
    &&& pair(p[k+9],21,k+2,k+5)
    &&& pair(p[k+10],21,k+9,k+8)
    &&& literal(p[k+11],19,0,0)
    &&& pair(p[k+12],21,k+10,k+11)
}

pub proof fn complement_rows(p: Seq<Node>, d: Seq<Goal>, k: int, w: u64)
    requires boards(p,d), complement_graph(p,k), w < 64,
    ensures
        member(d,k+10,w) == (w/8 + w%8 == 7),
        member(d,k+12,w) == (w/8 + w%8 == 7 && w & (w>>1)==0),
        member(d,k+12,w) == (w == 21 || w == 42),
{
    board_step(p,d,k+0,w);
    board_step(p,d,k+1,w);
    board_step(p,d,k+2,w);
    board_step(p,d,k+3,w);
    board_step(p,d,k+4,w);
    board_step(p,d,k+5,w);
    board_step(p,d,k+6,w);
    board_step(p,d,k+7,w);
    board_step(p,d,k+8,w);
    board_step(p,d,k+9,w);
    board_step(p,d,k+10,w);
    binary_blocks(d[k+11],w);
    board_step(p,d,k+12,w);
    assert(((w & 9 == 1 || w & 9 == 8) &&
        (w & 18 == 2 || w & 18 == 16) &&
        (w & 36 == 4 || w & 36 == 32)) == (w/8 + w%8 == 7))
        by(bit_vector) requires w<64;
}

// Row 74 takes the forward branch. The extended example uses 79 and
// 80 for the reverse branch, still pointing at the undirected row 72.
pub open spec fn directed_graph(p:Seq<Node>,k:int,j:int)->bool {
    &&& complement_graph(p,k)
    &&& k+13 <= j && j+1 < p.len()
    &&& literal(p[j],15,32,32) || literal(p[j],15,32,0)
    &&& pair(p[j+1],21,k+12,j)
}

pub proof fn directed_rows(p: Seq<Node>, d: Seq<Goal>, k: int, j: int, w: u64)
    requires boards(p,d), directed_graph(p,k,j), w < 64,
    ensures
        member(d,j+1,w) == (member(d,k+12,w) &&
            (if p[j].y == 32 { w/8 > w%8 } else { w/8 < w%8 })),
        member(d,j+1,w) == (if p[j].y == 32 { w == 42 } else { w == 21 }),
{
    complement_rows(p,d,k,w);
    board_step(p,d,j,w);
    board_step(p,d,j+1,w);
    assert(w/8 + w%8 == 7 ==> ((w & 32 == 32) == (w/8 > w%8))
        && ((w & 32 == 0) == (w/8 < w%8))) by(bit_vector) requires w<64;
    assert((w == 21 || w == 42) ==>
        ((w & 32 == 32) == (w == 42)) && ((w & 32 == 0) == (w == 21))) by(bit_vector);
}

// Equality of all 64 membership decisions determines the whole word.
proof fn matching_suffix(d: Seq<Goal>, i: int, mask: u64, w: u64)
    requires 0 <= i < d.len(), w < 64,
        forall |v:u64| v < 64 ==> (#[trigger] member(d,i,v) == (mask >> v & 1 == 1)),
    ensures d[i].out >> w == mask >> w,
    decreases 64-w,
{
    let a=d[i].out;
    assert(member(d,i,w) == (mask >> w & 1 == 1));
    if w < 63 {
        matching_suffix(d,i,mask,(w+1) as u64);
        assert(a >> w == mask >> w) by(bit_vector)
            requires w<63, a >> (w+1) == mask >> (w+1),
                (a >> w & 1 == 1) == (mask >> w & 1 == 1);
    } else {
        assert(a >> w == mask >> w) by(bit_vector)
            requires w==63, (a >> w & 1 == 1) == (mask >> w & 1 == 1);
    }
}

pub(crate) proof fn exact_mask(d: Seq<Goal>, i: int, mask: u64)
    requires 0 <= i < d.len(),
        forall |v:u64| v < 64 ==> (#[trigger] member(d,i,v) == (mask >> v & 1 == 1)),
    ensures d[i].out == mask,
{
    matching_suffix(d,i,mask,0);
    let a=d[i].out;
    assert(a==mask) by(bit_vector) requires a >> 0 == mask >> 0;
}

pub proof fn interleaved_mask(p: Seq<Node>, d: Seq<Goal>, k: int)
    requires boards(p,d), interleaved_graph(p,k),
    ensures d[k+10].out == 1u64 << 42,
{
    assert forall |w:u64| w<64 implies
        (#[trigger] member(d,k+10,w) == ((1u64 << 42) >> w & 1 == 1)) by {
        interleaved_rows(p,d,k,w);
        assert(((1u64 << 42) >> w & 1 == 1) == (w==42)) by(bit_vector);
    }
    exact_mask(d,k+10,1u64 << 42);
}

pub proof fn complement_mask(p: Seq<Node>, d: Seq<Goal>, k: int)
    requires boards(p,d), complement_graph(p,k),
    ensures d[k+12].out == ((1u64 << 21) | (1u64 << 42)),
{
    let mask=(1u64 << 21) | (1u64 << 42);
    assert forall |w:u64| w<64 implies
        (#[trigger] member(d,k+12,w) == (mask >> w & 1 == 1)) by {
        complement_rows(p,d,k,w);
        assert((mask >> w & 1 == 1) == (w==21 || w==42)) by(bit_vector)
            requires mask==((1u64 << 21) | (1u64 << 42));
    }
    exact_mask(d,k+12,mask);
}

pub proof fn directed_mask(p: Seq<Node>, d: Seq<Goal>, k: int, j: int)
    requires boards(p,d), directed_graph(p,k,j),
    ensures d[j+1].out == (if p[j].y == 32 {1u64 << 42} else {1u64 << 21}),
{
    let forward=p[j].y == 32;
    let mask=if forward {1u64 << 42} else {1u64 << 21};
    assert forall |w:u64| w<64 implies
        (#[trigger] member(d,j+1,w) == (mask >> w & 1 == 1)) by {
        directed_rows(p,d,k,j,w);
        assert((mask >> w & 1 == 1) == (if forward {w==42} else {w==21})) by(bit_vector)
            requires mask==(if forward {1u64 << 42} else {1u64 << 21});
    }
    exact_mask(d,j+1,mask);
}

// Rows 40..46 of the original and weakened programs. The intervening
// count is not a premise. Reading only the last row loses the extra cell.
pub open spec fn shifted_graph(p:Seq<Node>,k:int)->bool {
    &&& 0 <= k && k+7 <= p.len()
    &&& literal(p[k],15,21,0)
    &&& literal(p[k+1],15,42,42) || literal(p[k+1],15,40,40)
    &&& pair(p[k+2],21,k,k+1)
    &&& literal(p[k+3],19,0,0)
    &&& pair(p[k+5],21,k+2,k+3)
    &&& p[k+6].op == 29 && p[k+6].refs == 1 && p[k+6].x == k+5
    &&& p[k+6].y == 42 && p[k+6].z == 0
}

pub proof fn shifted_counterexample(p: Seq<Node>, d: Seq<Goal>, k: int)
    requires boards(p,d), shifted_graph(p,k),
    ensures
        d[k+5].out == (if p[k+1].x==42 {1u64 << 42} else {(1u64 << 40) | (1u64 << 42)}),
        d[k+6].out == 1,
{
    let x=p[k+1].x;
    let mask=if x==42 {1u64 << 42} else {(1u64 << 40) | (1u64 << 42)};
    assert forall |w:u64| w<64 implies
        (#[trigger] member(d,k+5,w) == (mask >> w & 1 == 1)) by {
        board_step(p,d,k,w);
        board_step(p,d,k+1,w);
        board_step(p,d,k+2,w);
        board_step(p,d,k+5,w);
        reveal(meaning);
        assert(at(d[k+3],w));
        assert((w & 21 == 0 && w & x == x && w%4 != 3 && (w/2)%4 != 3
            && (w/4)%4 != 3 && (w/8)%4 != 3 && w/16 != 3) == (mask >> w & 1 == 1))
            by(bit_vector) requires w<64, x==40 || x==42,
            mask==(if x==42 {1u64 << 42} else {(1u64 << 40) | (1u64 << 42)});
    }
    exact_mask(d,k+5,mask);
    reveal(meaning);
    let n=p[k+6];
    assert(inputs(d,k+6,n) && meaning(d[k+6]));
    assert(1u64 & 1 != 0 && 1u64 & 2 == 0) by(bit_vector);
    assert(mask >> 42 == 1) by(bit_vector)
        requires mask==(if x==42 {1u64 << 42} else {(1u64 << 40) | (1u64 << 42)});
}
}

// A reference is always looked up in the checked prefix of the caller's goals.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires i <= goals.len(),
    ensures ok == if edge {
        raw < i && goals@[raw as int].out == value
    } else { raw == value },
))]
fn resolves(goals: &[Goal], i: usize, edge: bool, raw: u64, value: u64) -> bool {
    if edge {
        raw < i as u64 && goals[raw as usize].out == value
    } else {
        raw == value
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (i<goals.len() && node.op==goals@[i as int].op &&
        node.refs<8 && inputs(goals@,i as int,*node)),
))]
pub fn binds(goals: &[Goal], i: usize, node: &Node) -> bool {
    if i >= goals.len() || node.refs >= 8 {
        return false;
    }
    let g = &goals[i];
    node.op == g.op
        && resolves(goals, i, node.refs & 1 != 0, node.x, g.x)
        && resolves(goals, i, node.refs & 2 != 0, node.y, g.y)
        && resolves(goals, i, node.refs & 4 != 0, node.z, g.z)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> board(*g),
        ok ==> g.z == 0 && (1<=g.op<=3 || g.op == 15 || g.op == 19),
))]
fn points(g: &Goal) -> bool {
    if g.z != 0 || !matches!(g.op, 1 | 2 | 3 | 15 | 19) {
        return false;
    }
    if (g.op <= 3 && g.y != 0)
        || (g.op == 15 && (g.x >= 64 || g.y & !g.x != 0))
        || (g.op == 19 && (g.x != 0 || g.y != 0))
    {
        return false;
    }
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=64, 1<=g.op<=3 || g.op==15 || g.op==19,
            forall |j:u64| j<i ==> #[trigger] at(*g,j),
        decreases 64-i,
    ))]
    while i < 64 {
        let set = if g.op <= 2 {
            (g.x >> i) & 1 != 0 && (i / 8 == i % 8) == (g.op == 1)
        } else if g.op == 3 {
            let j = 8 * (i % 8) + i / 8;
            (g.x >> j) & 1 != 0
        } else if g.op == 15 {
            (i & g.x) == g.y
        } else {
            i % 4 != 3 && (i / 2) % 4 != 3 && (i / 4) % 4 != 3 && (i / 8) % 4 != 3 && i / 16 != 3
        };
        if set != (((g.out >> i) & 1) == 1) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(at(*g, i)); }
        i += 1;
    }
    true
}

// Check all digits for admissibility even after a miss. Only a global
// hit is subject to the output overflow test.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> lane_domain(*g), ok && check_output ==> lanes(*g),
))]
fn step(g: &Goal, check_output: bool) -> bool {
    if g.y >= 0x1000000000000000 || g.z >= 0x1000000000000000 {
        return false;
    }
    let mut lane = 0u32;
    let mut miss = false;
    let mut bounded = true;
    let mut hit_output = g.out >> 60 == g.x >> 60;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lane<=6,
            forall |i:u32| i<lane ==> #[trigger] legal(*g,i),
            miss == (exists |i:u32| i<lane && #[trigger] lacks(*g,i)),
            bounded == (forall |i:u32| i<lane ==> #[trigger] next_digit(*g,i)<=511),
            hit_output == (g.out>>60 == g.x>>60 &&
                forall |i:u32| i<lane ==> #[trigger] updated(*g,i)),
        decreases 6-lane,
    ))]
    while lane < 6 {
        let k = 10 * lane;
        let e = (g.x >> k) % 1024;
        let a = (g.y >> k) % 1024;
        let d = (g.z >> k) % 1024;
        if e > 511 || a > 511 || d > 511 {
            return false;
        }
        let result = (g.out >> k) % 1024;
        miss |= e < d;
        bounded = bounded && e + a <= 511 + d;
        hit_output = hit_output && result <= 511 && result + d == e + a;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(legal(*g,lane));
            assert(lacks(*g,lane) == (e < d));
            assert(next_digit(*g,lane) == e - d + a);
            assert(updated(*g,lane) == (result <= 511 && result + d == e + a));
        }
        lane += 1;
    }
    if !miss && !bounded {
        return false;
    }
    if !check_output {
        return true;
    }
    if g.op == 8 {
        if miss {
            g.out == 0
        } else {
            g.out == 1
        }
    } else if miss {
        g.out == g.x
    } else {
        hit_output
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> lane_domain(Goal{op:7,x,y,z,out:0}),
))]
pub fn valid_lane_inputs(x: u64, y: u64, z: u64) -> bool {
    step(
        &Goal {
            op: 7,
            x,
            y,
            z,
            out: 0,
        },
        false,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires n<=64, base>=2, target<base,
    ensures r<=n, r==digits(original, base, n as int, target),
))]
pub(crate) fn occurrences(original: u64, base: u64, n: u64, target: u64) -> u64 {
    let mut w = original;
    let mut count = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant count<=i<=n, base>=2,
            count + digits(w, base, n-i, target) == digits(original, base, n as int, target),
        decreases n-i,
    ))]
    while i < n {
        if w % base == target {
            count += 1;
        }
        w /= base;
        i += 1;
    }
    count
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> projected(*g),
))]
fn shadow(g: &Goal) -> bool {
    let mut k = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k<=10,
            forall |j:u32| j<k ==> #[trigger] kept(*g,j),
        decreases 10-k,
    ))]
    while k < 10 {
        if (g.out >> (6 * k)) % 64 != ((g.x >> (6 * k)) % 64) / 8 * 8 {
            return false;
        }
        k += 1;
    }
    g.out >> 60 == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> g.y>0 && g.out>0 && divisions(g.x,g.y)==g.out,
))]
fn ticks(g: &Goal) -> bool {
    if g.y == 0 || g.out == 0 {
        return false;
    }
    let mut a = g.x;
    let mut b = g.y;
    let mut left = g.out;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant left<=g.out,
            g.out-left+divisions(a,b)==divisions(g.x,g.y),
        decreases b,
    ))]
    while b != 0 {
        if left == 0 {
            return false;
        }
        let r = a % b;
        a = b;
        b = r;
        left -= 1;
    }
    left == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    ensures p==a*b,
))]
fn wide(a: u64, b: u64) -> u128 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0<=a*b<=0xffffffffffffffffffffffffffffffff) by(nonlinear_arith)
            requires 0<=a<=0xffffffffffffffff, 0<=b<=0xffffffffffffffff;
    }
    a as u128 * b as u128
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires g.op==11 || g.op==12 || g.op==30 || g.op==31,
    ensures ok ==> division(*g),
))]
fn divide(g: &Goal) -> bool {
    let positive = g.op < 30;
    if g.y == 0 || (positive && g.x == 0) {
        return false;
    }
    let (q, r) = if g.op == 11 || g.op == 30 {
        let p = wide(g.out, g.y);
        if p > g.x as u128 {
            return false;
        }
        (g.out, g.x - p as u64)
    } else {
        if g.out > g.x {
            return false;
        }
        ((g.x - g.out) / g.y, g.out)
    };
    let canonical = if positive {
        r >= 1 && r <= g.y
    } else {
        r < g.y
    };
    let valid = canonical && g.x >= r && wide(q, g.y) == (g.x - r) as u128;
    #[cfg(verus_keep_ghost)]
    proof! { if valid { assert(quotient_pair(*g, q, r)); } }
    valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(t =>
    requires i<4, j<4,
    ensures -1073741824<=t<=1073741824, t==signed(x,i)*signed(y,j),
))]
fn term(x: u64, y: u64, i: u64, j: u64) -> i64 {
    let a = ((x >> (16 * (3 - i))) as i16) as i64;
    let b = ((y >> (16 * (3 - j))) as i16) as i64;
    #[cfg(verus_keep_ghost)]
    proof! {
        sign_extend(x >> ((16*(3-i)) as u64));
        sign_extend(y >> ((16*(3-j)) as u64));
        assert(-1073741824<=a*b<=1073741824) by(nonlinear_arith)
            requires -32768<=a<=32767,-32768<=b<=32767;
    }
    a * b
}

// In the Hamilton basis, i*j is plus or minus the basis element indexed
// by i XOR j. Each requested component has exactly four contributions.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> hamilton(*g),
))]
fn component(g: &Goal) -> bool {
    if g.z >= 4 {
        return false;
    }
    let mut i = 0u64;
    let mut total = 0i64;
    let k = g.z;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=4, k==g.z, k<4, total==partial(*g,i), -1073741824*i<=total<=1073741824*i,
        decreases 4-i,
    ))]
    while i < 4 {
        let j = i ^ k;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((i ^ k) < 4) by(bit_vector) requires i<4, k<4;
        }
        let v = term(g.x, g.y, i, j);
        let negative =
            i != 0 && j != 0 && !((i == 1 && j == 2) || (i == 2 && j == 3) || (i == 3 && j == 1));
        let conjugated = g.op != 33 && i != 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(negative == (i != 0 && j != 0 && (i == j || (i == 2 && j == 1)
                || (i == 3 && j == 2) || (i == 1 && j == 3))));
            assert(partial(*g,(i+1) as u64) == partial(*g,i) + contribution(*g,i));
        }
        if negative == conjugated {
            total += v;
        } else {
            total -= v;
        }
        i += 1;
    }
    total == g.out as i64
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == arity(*g, refs),
))]
pub(crate) fn canonical(g: &Goal, refs: u64) -> bool {
    if refs > 7 || g.op == 0 || g.op > 33 {
        return false;
    }
    let (x, y, z) = (g.x, g.y, g.z);
    match g.op {
        19 => refs == 0 && x == 0 && y == 0 && z == 0,
        1..=4 | 6 | 17 | 18 | 20 | 32 => refs < 2 && y == 0 && z == 0,
        7 | 8 | 10 | 13 | 33 => true,
        _ => refs < 4 && z == 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> arity(*g, refs) && meaning(*g),
        ok && g.op==22 ==> g.out == ((g.x as int + g.y as int) % 0x10000000000000000) as u64,
        ok && g.op==21 ==> g.out == (g.x & g.y),
        ok && g.op==26 ==> g.out == (g.x | g.y),
))]
fn rule(g: &Goal, refs: u64) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(meaning); }
    let (x, y, z, v) = (g.x, g.y, g.z, g.out);
    if !canonical(g, refs) {
        return false;
    }
    match g.op {
        1..=3 | 15 | 19 => points(g),
        4 => v == occurrences(x, 2, 64, 1),
        5 => {
            y < 64
                && v % 64 == y
                && v >> 60 == ((x >> 60) ^ 8)
                && (v >> 6) % 0x40000000000000 == x % 0x40000000000000
        }
        6 => v == occurrences(x, 4, 30, 0),
        7 | 8 => step(g, true),
        9 | 10 | 33 => component(g),
        11 | 12 | 30 | 31 => divide(g),
        13 => v < 60 && v % 3 == x && v % 4 == y && v % 5 == z,
        14 => ticks(g),
        16 => x < 8 && y < 8 && v < 64 && v % 8 == x && v / 8 == x ^ y,
        17 => x < 64 && v == occurrences(x / 8, 2, 3, 1),
        18 => x < 64 && v / 8 == x / 8 && v % 8 == ((x % 8) ^ (x / 8)),
        20 => shadow(g),
        21 | 25 => v == x & y,
        22 => v as u128 == (x as u128 + y as u128) % 0x10000000000000000,
        23 => v as u128 == wide(x, y) % 0x10000000000000000,
        24 => (v as u128 + y as u128) % 0x10000000000000000 == x as u128,
        26 => v == x | y,
        27 => {
            #[cfg(verus_keep_ghost)]
            proof! { assert((v ^ x) == y ==> (x ^ y) == v) by(bit_vector); }
            (v ^ x) == y
        }
        28 => y < 64 && v == (x << y),
        29 => y < 64 && v == (x >> y),
        32 => (v as u128 + x as u128) % 0x10000000000000000 == 0,
        _ => false,
    }
}

/// Check an ordered ground derivation against a caller-selected graph and observations.
/// Unknown rules and the conditional projection cannot close a derivation.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        (result == Err(Failure::Limit)) ==
            (program.len()>4096 || goals.len()>4096 || p.len()>24578),
        match result {
            Err(Failure::Graph(i)) => i<program.len(),
            Err(Failure::Premise(i)) => i<program.len() && !inputs(goals@,i as int,program@[i as int]),
            Err(Failure::Rule(i)) => i<goals.len(),
            Err(Failure::Conclusion(i)) => i<goals.len() &&
                (goals@[i as int].x ^ p@[7+6*i]) != goals@[i as int].out,
            _ => true,
        },
        result.is_ok() ==> established(program@,goals@) && boards(program@,goals@),
        result.is_ok() ==> 0<program.len()<=4096 &&
        goals.len()==program.len() && p.len()==2+6*program.len() &&
        p@[0]==CLOSED && p@[1]==program.len(),
        result.is_ok() ==> forall |j:int| 0<=j<program.len() ==>
            p@[2+6*j] == (#[trigger] program@[j]).op &&
            p@[3+6*j] == program@[j].refs && p@[4+6*j] == program@[j].x &&
            p@[5+6*j] == program@[j].y && p@[6+6*j] == program@[j].z &&
            goals@[j].op == program@[j].op &&
            inputs(goals@, j, program@[j]) &&
            arity(goals@[j], program@[j].refs) && meaning(goals@[j]) &&
            (goals@[j].x ^ p@[7+6*j]) == goals@[j].out,
))]
pub fn check_closed(program: &[Node], goals: &[Goal], p: &[u64]) -> Result<(), Failure> {
    if program.len() > 4096 || goals.len() > 4096 || p.len() > 2 + 6 * 4096 {
        return Err(Failure::Limit);
    }
    if program.is_empty()
        || goals.len() != program.len()
        || p.len() != 2 + 6 * program.len()
        || p[0] != CLOSED
        || p[1] != program.len() as u64
    {
        return Err(Failure::Shape);
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=program.len()<=4096, goals.len()==program.len(),
            p.len()==2+6*program.len(),
            forall |j:int| 0<=j<i ==>
            p@[2+6*j] == (#[trigger] program@[j]).op &&
            p@[3+6*j] == program@[j].refs && p@[4+6*j] == program@[j].x &&
            p@[5+6*j] == program@[j].y && p@[6+6*j] == program@[j].z &&
            goals@[j].op == program@[j].op &&
            inputs(goals@, j, program@[j]) &&
            arity(goals@[j], program@[j].refs) && meaning(goals@[j]) &&
            (goals@[j].x ^ p@[7+6*j]) == goals@[j].out,
        decreases program.len()-i,
    ))]
    while i < program.len() {
        let node = &program[i];
        let g = &goals[i];
        let k = 2 + 6 * i;
        if node.op != g.op
            || p[k] != node.op
            || p[k + 1] != node.refs
            || p[k + 2] != node.x
            || p[k + 3] != node.y
            || p[k + 4] != node.z
        {
            return Err(Failure::Graph(i));
        }
        if !resolves(goals, i, node.refs & 1 != 0, node.x, g.x)
            || !resolves(goals, i, node.refs & 2 != 0, node.y, g.y)
            || !resolves(goals, i, node.refs & 4 != 0, node.z, g.z)
        {
            return Err(Failure::Premise(i));
        }
        if !rule(g, node.refs) {
            return Err(Failure::Rule(i));
        }
        if g.x ^ p[k + 5] != g.out {
            return Err(Failure::Conclusion(i));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(program@[i as int].op == goals@[i as int].op);
            assert((goals@[i as int].x ^ p@[7+6*i]) == goals@[i as int].out);
        }
        i += 1;
    }
    Ok(())
}
