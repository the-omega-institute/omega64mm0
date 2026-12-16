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
    ensures ok ==> g.z == 0 && (g.op == 3 || g.op == 15 || g.op == 19),
))]
fn points(g: &Goal) -> bool {
    if g.z != 0 || !matches!(g.op, 3 | 15 | 19) {
        return false;
    }
    if (g.op == 3 && g.y != 0)
        || (g.op == 15 && (g.x >= 64 || g.y & !g.x != 0))
        || (g.op == 19 && (g.x != 0 || g.y != 0))
    {
        return false;
    }
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=64,
        decreases 64-i,
    ))]
    while i < 64 {
        let set = if g.op == 3 {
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
        i += 1;
    }
    true
}

// Check all digits for admissibility even after a miss. Only a global
// hit is subject to the output overflow test.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> g.y < 0x1000000000000000 && g.z < 0x1000000000000000,
))]
fn step(g: &Goal) -> bool {
    if g.y >= 0x1000000000000000 || g.z >= 0x1000000000000000 {
        return false;
    }
    let mut lane = 0u32;
    let mut miss = false;
    let mut hit_output = g.out >> 60 == g.x >> 60;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lane<=6,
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
        hit_output = hit_output && result <= 511 && result + d == e + a;
        lane += 1;
    }
    if miss {
        g.out == g.x
    } else {
        hit_output
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> refs<=7,
        ok && g.op==22 ==> g.out == ((g.x as int + g.y as int) % 0x10000000000000000) as u64,
        ok && g.op==21 ==> g.out == (g.x & g.y),
        ok && g.op==26 ==> g.out == (g.x | g.y),
))]
fn rule(g: &Goal, refs: u64) -> bool {
    if refs > 7 {
        return false;
    }
    match g.op {
        7 => step(g),
        3 => refs < 2 && points(g),
        15 => refs < 4 && points(g),
        19 => refs == 0 && points(g),
        21 => refs < 4 && g.z == 0 && g.out == g.x & g.y,
        22 => {
            refs < 4
                && g.z == 0
                && g.out as u128 == (g.x as u128 + g.y as u128) % 0x10000000000000000
        }
        26 => refs < 4 && g.z == 0 && g.out == g.x | g.y,
        _ => false,
    }
}

/// Check an ordered ground derivation against a caller-selected graph and observations.
/// Unknown rules and the conditional projection cannot close a derivation.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result.is_ok() ==> 0<program.len()<=4096 &&
        goals.len()==program.len() && p.len()==2+6*program.len() &&
        p@[0]==CLOSED && p@[1]==program.len(),
        result.is_ok() ==> forall |j:int| 0<=j<program.len() ==>
            p@[2+6*j] == (#[trigger] program@[j]).op &&
            p@[3+6*j] == program@[j].refs && p@[4+6*j] == program@[j].x &&
            p@[5+6*j] == program@[j].y && p@[6+6*j] == program@[j].z &&
            goals@[j].op == program@[j].op &&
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
