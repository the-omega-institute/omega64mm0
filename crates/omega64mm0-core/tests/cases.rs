use omega64mm0_core::{eval, verify, Goal, MAGIC};

#[test]
fn board_permutation_and_shells() {
    let mut shells = [0; 4];
    for i in 0..64 {
        let (r, c) = (i / 8, i % 8);
        assert_eq!(eval(3, 1 << i, 0, 0), Some(1 << (8 * c + r)));
        let s = eval(16, r, c, 0).unwrap();
        let t = eval(16, c, r, 0).unwrap();
        assert_eq!(eval(18, s, 0, 0), Some(t));
        assert_eq!(eval(18, t, 0, 0), Some(s));
        assert_eq!(s < 8, r == c);
        shells[eval(17, s, 0, 0).unwrap() as usize] += 1;
    }
    assert_eq!(shells, [8, 24, 24, 8]);
    assert_eq!(eval(1, !0, 0, 0), Some(0x8040201008040201));
    assert_eq!(eval(4, !0, 0, 0), Some(64));
    assert_eq!(eval(20, 13, 0, 0), Some(8));
}

#[test]
fn zoom_history() {
    let k = 0x3018555555555555;
    assert_eq!(eval(6, k, 0, 0), Some(4));
    assert_eq!(eval(5, k, 21, 0), Some(0xb615555555555555));
    assert_eq!(eval(5, 0xb615555555555555, 21, 0), Some(0x3555555555555555));
    assert_eq!(eval(5, k, 64, 0), None);
}

#[test]
fn swar_guards() {
    let p = 0x5000000000000402;
    let n = 0x4000000100000;
    let t = 0x5004000000100001;
    assert_eq!(eval(7, p, n, 0x401), Some(t));
    assert_eq!(eval(7, t, n, 0x401), Some(t));
    assert_eq!(eval(8, t, n, 0x401), Some(0));
    for lane in 0..6 {
        let unit = 1 << (10 * lane);
        for x in 0..512 {
            for y in [0, 1, 255, 511] {
                assert_eq!(eval(8, x * unit, 0, y * unit), Some((x >= y) as u64));
            }
        }
        assert_eq!(eval(7, 511 * unit, unit, 0), None);
        assert_eq!(eval(7, 512 * unit, 0, 0), None);
    }
    assert_eq!(eval(7, 0, 1 << 60, 0), None);
}

#[test]
fn signed_wide_products() {
    let (a, b) = (0x00020001fffe0003, 0x000000010002ffff);
    let got = [0, 1, 2, 3].map(|i| eval(10, a, b, i).unwrap() as i64);
    assert_eq!(got, [-6, 6, 0, -6]);
    assert_eq!(got.iter().map(|n| n * n).sum::<i64>(), 108);
    let m = 0x8000800080008000;
    assert_eq!(eval(9, m, m, 0), Some(1 << 32));
    assert_eq!(eval(33, 0x1000100000000, 0x1000000010000, 3), Some(1));
    assert_eq!(eval(33, 0x1000000010000, 0x1000100000000, 3), Some(!0));
}

#[test]
fn two_divisions_and_clock() {
    assert_eq!(eval(11, 64, 8, 0), Some(7));
    assert_eq!(eval(12, 64, 8, 0), Some(8));
    assert_eq!(eval(30, 64, 8, 0), Some(8));
    assert_eq!(eval(31, 64, 8, 0), Some(0));
    for n in 0..60 {
        assert_eq!(eval(13, n % 3, n % 4, n % 5), Some(n));
    }
    assert_eq!(eval(14, 55, 34, 0), Some(8));
    assert_eq!(eval(14, 64, 8, 0), Some(1));
    for (op, x, y, z) in [
        (0, 0, 0, 0),
        (11, 0, 1, 0),
        (12, 1, 0, 0),
        (13, 3, 0, 0),
        (14, 1, 0, 0),
        (15, 64, 0, 0),
        (17, 64, 0, 0),
        (28, 1, 64, 0),
        (1, 1, 1, 0),
    ] {
        assert_eq!(eval(op, x, y, z), None);
    }
}

#[test]
fn independent_routes_to_now() {
    let planes = |m, v| eval(15, m, v, 0).unwrap();
    assert_eq!(planes(21, 0) & planes(42, 42), 1 << 42);
    assert_eq!(planes(7, 2) & planes(56, 40), 1 << 42);
    let legal = eval(19, 0, 0, 0).unwrap();
    assert_eq!(legal.count_ones(), 21);
    assert_eq!(63 - legal.leading_zeros(), 42);
}

#[test]
fn exact_proof() {
    let g = Goal {
        op: 3,
        x: 128,
        y: 0,
        z: 0,
        out: 1 << 56,
    };
    assert_eq!(
        include_str!("../../../tests/example.goal"),
        format!("transpose {} 0 0 {}\n", g.x, g.out)
    );
    let p = [MAGIC, 1, 3, 128, 0, 0, 128 ^ (1 << 56)];
    assert!(verify(&[g], &p));
    for i in 0..p.len() {
        for k in 0..64 {
            let mut bad = p;
            bad[i] ^= 1 << k;
            assert!(!verify(&[g], &bad));
        }
        assert!(!verify(&[g], &p[..i]));
    }
    assert!(!verify(&[], &[MAGIC, 0]));
    assert!(!verify(&[g], &[&p[..], &[0]].concat()));
    let mut forged = p;
    forged[6] ^= 1;
    assert!(!verify(
        &[Goal {
            out: g.out ^ 1,
            ..g
        }],
        &forged
    ));
}
