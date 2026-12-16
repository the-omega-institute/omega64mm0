#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub const DIAG: u64 = 0x8040201008040201;
const HEAD: u64 = 0xf000000000000000;
const GUARD: u64 = 0x0802008020080200;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires n < 64,
    ensures r == (w ^ ((w ^ (w >> n)) & mask) ^ (((w ^ (w >> n)) & mask) << n)),
))]
fn swap(w: u64, n: u32, mask: u64) -> u64 {
    let d = (w ^ (w >> n)) & mask;
    w ^ d ^ (d << n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> x & GUARD == 0,
        r.is_some() ==> y & (HEAD | GUARD) == 0 && z & (HEAD | GUARD) == 0,
))]
fn swar(x: u64, y: u64, z: u64, flag: bool) -> Option<u64> {
    if x & GUARD != 0 || y & (HEAD | GUARD) != 0 || z & (HEAD | GUARD) != 0 {
        return None;
    }
    // Guard minus a nine-bit denominator cannot borrow from the next lane.
    let diff = (x | GUARD).wrapping_sub(z);
    if diff & GUARD != GUARD {
        return Some(if flag { 0 } else { x });
    }
    let next = (diff & !GUARD).wrapping_add(y);
    if next & GUARD != 0 {
        return None;
    }
    Some(if flag { 1 } else { next })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 4,
    ensures -32768 <= r <= 32767,
))]
fn limb(w: u64, i: u32) -> i64 {
    ((w >> (48 - i * 16)) as i16) as i64
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires -32768<=x<=32768, -32768<=y<=32768,
    ensures -1073741824<=r<=1073741824, r==x*y,
))]
fn mul(x: i64, y: i64) -> i64 {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(-1073741824<=x*y<=1073741824) by(nonlinear_arith)
            requires -32768<=x<=32768,-32768<=y<=32768;
    }
    x * y
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires k<4,
    ensures -4294967296 <= r <= 4294967296,
))]
fn product(x: u64, y: u64, k: u64, conjugate: bool) -> i64 {
    let w = limb(x, 0);
    let a = if conjugate { -limb(x, 1) } else { limb(x, 1) };
    let b = if conjugate { -limb(x, 2) } else { limb(x, 2) };
    let c = if conjugate { -limb(x, 3) } else { limb(x, 3) };
    let p = limb(y, 0);
    let d = limb(y, 1);
    let e = limb(y, 2);
    let f = limb(y, 3);
    match k {
        0 => mul(w, p) - mul(a, d) - mul(b, e) - mul(c, f),
        1 => mul(w, d) + mul(a, p) + mul(b, f) - mul(c, e),
        2 => mul(w, e) - mul(a, f) + mul(b, p) + mul(c, d),
        _ => mul(w, f) + mul(a, e) - mul(b, d) + mul(c, p),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires y>0,
    ensures r>0,
))]
fn clock(mut x: u64, mut y: u64) -> u64 {
    let mut ticks = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant y>0 || ticks>0, ticks as int + y as int <= u64::MAX as int,
        decreases y,
    ))]
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
        ticks += 1;
    }
    ticks
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires m<64, value<64,
    ensures m==0 && value==0 && !legal ==> r == u64::MAX,
))]
fn board(m: u64, value: u64, legal: bool) -> u64 {
    if m == 0 && value == 0 && !legal {
        return u64::MAX;
    }
    let mut bits = 0u64;
    let mut i = 0u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=64,
        decreases 64-i,
    ))]
    while i < 64 {
        if (i & m) == value && (!legal || (i & (i >> 1)) == 0) {
            bits |= 1 << i;
        }
        i += 1;
    }
    bits
}

/// All unused operands must be zero. See spec/catalog.json for the wire order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> 1<=op<=33,
        op==1 && y==0 && z==0 ==> r == Some(x & DIAG),
        op==2 && y==0 && z==0 ==> r == Some(x & !DIAG),
        op==11 && x>0 && y>0 && z==0 ==> r==Some(((x-1) as u64)/y),
        op==12 && x>0 && y>0 && z==0 ==> r.is_some() && 1<=r.unwrap()<=y,
))]
pub fn eval(op: u64, x: u64, y: u64, z: u64) -> Option<u64> {
    if op != 7 && op != 8 && op != 10 && op != 13 && op != 33 && z != 0 {
        return None;
    }
    if (op <= 4 || op == 6 || (17 <= op && op <= 20) || op == 32) && y != 0 {
        return None;
    }
    Some(match op {
        1 => x & DIAG,
        2 => x & !DIAG,
        3 => swap(
            swap(swap(x, 7, 0x00aa00aa00aa00aa), 14, 0x0000cccc0000cccc),
            28,
            0x00000000f0f0f0f0,
        ),
        4 => x.count_ones() as u64,
        5 if y < 64 => ((x & HEAD) ^ (1 << 63)) | ((x << 6) & !HEAD) | y,
        6 => 30u64.wrapping_sub(
            (((x & !HEAD) | ((x & !HEAD) >> 1)) & 0x0555555555555555).count_ones() as u64,
        ),
        7 | 8 => return swar(x, y, z, op == 8),
        9 => product(x, y, 0, true) as u64,
        10 if z < 4 => product(x, y, z, true) as u64,
        33 if z < 4 => product(x, y, z, false) as u64,
        11 if x > 0 && y > 0 => (x - 1) / y,
        12 if x > 0 && y > 0 => (x - 1) % y + 1,
        13 if x < 3 && y < 4 && z < 5 => (40 * x + 45 * y + 36 * z) % 60,
        14 if y > 0 => clock(x, y),
        15 if x < 64 && y < 64 && y & !x == 0 => board(x, y, false),
        16 if x < 8 && y < 8 => ((x ^ y) << 3) | x,
        17 if x < 64 => (x >> 3).count_ones() as u64,
        18 if x < 64 => x ^ (x >> 3),
        19 if x == 0 => board(0, 0, true),
        20 => x & 0x0e38e38e38e38e38,
        21 => x & y,
        22 => x.wrapping_add(y),
        23 => x.wrapping_mul(y),
        24 => x.wrapping_sub(y),
        25 => x & y,
        26 => x | y,
        27 => x ^ y,
        28 if y < 64 => x << y,
        29 if y < 64 => x >> y,
        30 if y > 0 => x / y,
        31 if y > 0 => x % y,
        32 => 0u64.wrapping_sub(x),
        _ => return None,
    })
}
