#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const MAGIC: u64 = 0x0134364f304d4d4f;

#[derive(Clone, Copy, Debug)]
pub struct Goal {
    pub op: u64,
    pub x: u64,
    pub y: u64,
    pub z: u64,
    pub out: u64,
}

/// The final proof word selects one of two definitions per input bit.
/// A bit set in the mask exchanges zero and one. No global proof state.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok ==> 0<goals.len()<=4096 && p.len()==2+5*goals.len(),
        ok ==> forall |i:int| 0<=i<goals.len() ==>
            #[trigger] p@[2+5*i] == goals@[i].op &&
            p@[3+5*i]==goals@[i].x && p@[4+5*i]==goals@[i].y &&
            p@[5+5*i]==goals@[i].z && (goals@[i].x ^ p@[6+5*i])==goals@[i].out,
))]
pub fn verify(goals: &[Goal], p: &[u64]) -> bool {
    if goals.len() == 0
        || goals.len() > 4096
        || p.len() != 2 + 5 * goals.len()
        || p[0] != MAGIC
        || p[1] != goals.len() as u64
    {
        return false;
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=goals.len()<=4096,p.len()==2+5*goals.len(),
            forall |j:int| 0<=j<i ==>
              #[trigger] p@[2+5*j] == goals@[j].op &&
              p@[3+5*j]==goals@[j].x && p@[4+5*j]==goals@[j].y &&
              p@[5+5*j]==goals@[j].z && (goals@[j].x ^ p@[6+5*j])==goals@[j].out,
        decreases goals.len()-i,
    ))]
    while i < goals.len() {
        let g = &goals[i];
        let k = 2 + 5 * i;
        if g.op != p[k]
            || g.x != p[k + 1]
            || g.y != p[k + 2]
            || g.z != p[k + 3]
            || (g.x ^ p[k + 4]) != g.out
            || crate::eval(g.op, g.x, g.y, g.z) != Some(g.out)
        {
            return false;
        }
        i += 1;
    }
    true
}
