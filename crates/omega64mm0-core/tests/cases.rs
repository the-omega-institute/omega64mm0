use omega64mm0_core::{check_closed, eval, verify, Failure, Goal, Node, CLOSED, MAGIC};

fn literal(op: u64, x: u64, y: u64, z: u64, out: u64) -> Result<(), Failure> {
    let graph = [Node {
        op,
        refs: 0,
        x,
        y,
        z,
    }];
    let goals = [Goal { op, x, y, z, out }];
    check_closed(&graph, &goals, &closed_fixture(&graph, &goals))
}

#[test]
fn complete_word_columns_and_flags() {
    use omega64mm0_core::conversion::word;
    for n in 0..=64 {
        let mask = ((1u128 << n) - 1) as u64;
        for (x, y) in [
            (mask, 1),
            (0, mask),
            (mask, mask),
            (mask, !mask),
            (1 << 63, mask),
        ] {
            for sub in [false, true] {
                let trace = word(x, y, sub);
                let (v, top) = if sub {
                    x.overflowing_sub(y)
                } else {
                    x.overflowing_add(y)
                };
                assert_eq!((trace.value, trace.overflow), (v, top));
                let mut flag = 0;
                for j in 0..64 {
                    let a = x >> j & 1;
                    let b = y >> j & 1;
                    let suffix = (a << 2) | (b << 1) | flag;
                    flag = if sub {
                        u64::from(a < b + flag)
                    } else {
                        (a + b + flag) / 2
                    };
                    assert_eq!(
                        trace.position(j),
                        Some((suffix as u8, ((v >> j & 1) * 2 + flag) as usize))
                    );
                }
                assert_eq!(trace.position(64), None);
                assert_eq!(trace.position(u32::MAX), None);
            }
        }
    }
}

#[test]
fn every_closed_rule_requires_its_own_conclusion() {
    let max = u64::MAX;
    let examples = [
        (3, 0, 0, 1),
        (3, 0, 0, 2),
        (128, 0, 0, 1 << 56),
        (max, 0, 0, 64),
        (0, 1, 0, (1 << 63) + 1),
        (1, 0, 0, 29),
        (1, 0, 1, 0),
        (0, 0, 1, 0),
        (1, 1, 0, 1),
        (1, 1, 0, 1),
        (64, 8, 0, 7),
        (64, 8, 0, 8),
        (1, 3, 0, 55),
        (55, 34, 0, 8),
        (63, 2, 0, 4),
        (2, 7, 0, 42),
        (42, 0, 0, 2),
        (42, 0, 0, 47),
        (0, 0, 0, 0x73700370737),
        (13, 0, 0, 8),
        (3, 6, 0, 2),
        (max, 1, 0, 0),
        (1 << 63, 2, 0, 0),
        (0, 1, 0, max),
        (3, 6, 0, 2),
        (3, 6, 0, 7),
        (3, 6, 0, 5),
        (1, 63, 0, 1 << 63),
        (max, 63, 0, 1),
        (0, 1, 0, 0),
        (64, 8, 0, 0),
        (1, 0, 0, max),
        (1, 1, 0, max),
    ];
    for (i, (x, y, z, v)) in examples.into_iter().enumerate() {
        let op = i as u64 + 1;
        assert_eq!(literal(op, x, y, z, v), Ok(()), "op {op}");
        for bit in 0..64 {
            assert_eq!(
                literal(op, x, y, z, v ^ (1 << bit)),
                Err(Failure::Rule(0)),
                "op {op} bit {bit}"
            );
        }
    }
    for (op, x, y, z) in [
        (5, 0, 64, 0),
        (7, 511, 1, 0),
        (8, 511, 1, 0),
        (8, 0, 1 << 60, 1),
        (10, 0, 0, 4),
        (11, 0, 1, 0),
        (12, 1, 0, 0),
        (13, 3, 0, 0),
        (14, 1, 0, 0),
        (15, 1, 2, 0),
        (16, 8, 0, 0),
        (17, 64, 0, 0),
        (18, 64, 0, 0),
        (19, 1, 0, 0),
        (28, 1, 64, 0),
        (29, 0, 64, 0),
        (30, 1, 0, 0),
        (31, 1, 0, 0),
        (33, 0, 0, 4),
        (34, 0, 0, 0),
    ] {
        assert_eq!(literal(op, x, y, z, 0), Err(Failure::Rule(0)), "op {op}");
    }
}

#[test]
fn signed_components_and_euclidean_endpoints() {
    let min = 0x8000800080008000;
    assert_eq!(literal(9, min, min, 0, 1 << 32), Ok(()));
    for (k, v) in [u64::MAX - 5, 6, 0, u64::MAX - 5].into_iter().enumerate() {
        assert_eq!(
            literal(10, 0x20001fffe0003, 0x10002ffff, k as u64, v),
            Ok(())
        );
    }
    for (a, b) in [
        (1, 1),
        (63, 8),
        (64, 8),
        (u64::MAX, 1),
        (u64::MAX, u64::MAX),
    ] {
        for (op, v) in [
            (11, (a - 1) / b),
            (12, (a - 1) % b + 1),
            (30, a / b),
            (31, a % b),
        ] {
            assert_eq!(literal(op, a, b, 0, v), Ok(()));
        }
    }
    assert_eq!(literal(8, 511, 1, 1024, 0), Ok(()));
    assert_eq!(literal(8, 511, 1, 0, 1), Err(Failure::Rule(0)));
    assert_eq!(literal(8, 0, 0, 0, 1), Ok(()));
    assert_eq!(literal(14, 0, 9, 0, 1), Ok(()));
    // (F3,F2)=(2,1) ends in one division. Every recurrence adds one.
    let (mut a, mut b) = (2u64, 1u64);
    for n in 1..=91 {
        assert_eq!(literal(14, a, b, 0, n), Ok(()));
        assert_eq!(literal(14, b, a, 0, n + 1), Ok(()));
        if n < 91 {
            (a, b) = (a + b, a);
        }
    }
    assert_eq!((a, b), (12200160415121876738, 7540113804746346429));
    assert_eq!(literal(14, a, b, 0, 92), Err(Failure::Rule(0)));
}

#[test]
fn closed_geometry() {
    let mut diagonal = 0u64;
    let mut mapped = 0u64;
    let mut shells = [0; 4];
    for r in 0..8u64 {
        for c in 0..8u64 {
            let q = r ^ c;
            let addr = 8 * q + r;
            let single = 1 << (8 * r + c);
            let keep = if r == c { single } else { 0 };
            let count = format!("{q:b}").matches('1').count();
            shells[count] += 1;
            assert_eq!(literal(1, single, 0, 0, keep), Ok(()));
            assert_eq!(literal(2, single, 0, 0, single - keep), Ok(()));
            assert_eq!(literal(16, r, c, 0, addr), Ok(()));
            assert_eq!(literal(18, addr, 0, 0, 8 * q + c), Ok(()));
            assert_eq!(literal(17, addr, 0, 0, count as u64), Ok(()));
            if keep != 0 {
                diagonal |= single;
                mapped |= 1 << addr;
            }
        }
    }
    assert_eq!((diagonal, mapped), (0x8040201008040201, 0xff));
    assert_eq!(shells, [8, 24, 24, 8]);
    for mask in 0..64u64 {
        for target in 0..64u64 {
            let mut board = 0;
            for i in 0..64u64 {
                if i & mask == target {
                    board |= 1 << i;
                }
            }
            // Inconsistent assignments are outside the domain, not empty answers.
            let valid = board != 0;
            assert_eq!(literal(15, mask, target, 0, board).is_ok(), valid);
        }
    }
}

#[test]
fn closed_lanes_clock_and_residues() {
    for shift in (0..60).step_by(10) {
        let u = 1u64 << shift;
        for e in 0..512 {
            for d in [0, 1, 255, 511] {
                let next = if e < d { e } else { e - d };
                assert_eq!(literal(7, e * u, 0, d * u, next * u), Ok(()));
                assert_eq!(literal(8, e * u, 0, d * u, (e >= d) as u64), Ok(()));
            }
        }
        assert_eq!(literal(7, 511 * u, u, 0, 0), Err(Failure::Rule(0)));
        assert_eq!(literal(8, 511 * u, u, 0, 1), Err(Failure::Rule(0)));
        assert_eq!(literal(7, 512 * u, 0, 0, 512 * u), Err(Failure::Rule(0)));
    }
    for n in 0..60 {
        assert_eq!(literal(13, n % 3, n % 4, n % 5, n), Ok(()));
        assert_eq!(
            literal(13, n % 3, n % 4, n % 5, n + 60),
            Err(Failure::Rule(0))
        );
    }
    for x in 1..=64 {
        for y in 1..=64 {
            for (op, v) in [
                (11, (x - 1) / y),
                (12, (x - 1) % y + 1),
                (30, x / y),
                (31, x % y),
            ] {
                assert_eq!(literal(op, x, y, 0, v), Ok(()));
            }
            let (mut a, mut b, mut n) = (x, y, 0);
            while b > 0 {
                (a, b) = (b, a - (a / b) * b);
                n += 1;
            }
            assert_eq!(literal(14, x, y, 0, n), Ok(()));
            assert_eq!(literal(14, x, y, 0, n - 1), Err(Failure::Rule(0)));
        }
    }
}

#[test]
fn closed_history_and_word_limits() {
    let m = 0x8000800080008000;
    let dot = 4u128 * 32768 * 32768;
    assert_eq!(literal(9, m, m, 0, dot as u64), Ok(()));
    assert_eq!(dot * dot, 1u128 << 64);
    assert_eq!(literal(23, dot as u64, dot as u64, 0, 0), Ok(()));
    for (x, count) in [(0, 30), (1 << 54, 29)] {
        assert_eq!(literal(5, x, 21, 0, (1 << 63) + 21), Ok(()));
        assert_eq!(literal(6, x, 0, 0, count), Ok(()));
    }
    for bit in 0..64 {
        let x = 1 << bit;
        let v = match bit {
            0..=53 => (1 << 63) | (x << 6),
            54..=59 => 1 << 63,
            _ => x ^ (1 << 63),
        };
        assert_eq!(literal(5, x, 0, 0, v), Ok(()));
        let keep = bit < 60 && bit % 6 >= 3;
        assert_eq!(literal(20, x, 0, 0, if keep { x } else { 0 }), Ok(()));
    }
}

fn closed_fixture(nodes: &[Node], goals: &[Goal]) -> Vec<u64> {
    let mut p = vec![CLOSED, nodes.len() as u64];
    for (n, g) in nodes.iter().zip(goals) {
        p.extend([n.op, n.refs, n.x, n.y, n.z, g.x ^ g.out]);
    }
    p
}

fn first_change(good: &[u64], bad: &[u64]) -> usize {
    let bytes = |w: u64| w.to_le_bytes();
    good.iter()
        .copied()
        .flat_map(bytes)
        .zip(bad.iter().copied().flat_map(bytes))
        .position(|(a, b)| a != b)
        .unwrap_or(8 * good.len().min(bad.len()))
}

#[test]
fn unique_native_mutations() {
    use std::collections::BTreeSet;
    let mut seen = BTreeSet::new();
    let mut totals = [0usize; 6];
    for seed in 0u64..64 {
        let add = |x, y, refs| Node {
            op: 22,
            refs,
            x,
            y,
            z: 0,
        };
        let sum = |x, y| Goal {
            op: 22,
            x,
            y,
            z: 0,
            out: x + y,
        };
        let nodes = [
            add(seed, 0, 0),
            add(64, 0, 0),
            add(0, seed, 0),
            add(0, 1, 3),
        ];
        let goals = [sum(seed, 0), sum(64, 0), sum(0, seed), sum(seed, 64)];
        let good = closed_fixture(&nodes, &goals);
        assert_eq!(check_closed(&nodes, &goals, &good), Ok(()));
        let mut reject = |family: usize,
                          graph: &[Node],
                          target: &[Goal],
                          proof: Vec<u64>,
                          offset: usize,
                          reason: Failure| {
            assert_eq!(first_change(&good, &proof), offset);
            assert_eq!(
                check_closed(graph, target, &proof),
                Err(reason),
                "seed {seed}, family {family}, first byte {offset}, words {proof:?}"
            );
            assert!(seen.insert(proof), "duplicate certificate");
            totals[family] += 1;
        };
        for bit in 0..64 {
            let flip = 1u64 << bit;
            let mut operand = good.clone();
            operand[4] ^= flip;
            reject(0, &nodes, &goals, operand, 32 + bit / 8, Failure::Graph(0));

            // Resolve against the changed caller graph to exercise lookup itself.
            let mut forward = nodes;
            forward[3].x = 3 + bit as u64;
            reject(
                1,
                &forward,
                &goals,
                closed_fixture(&forward, &goals),
                176,
                Failure::Premise(3),
            );

            // Matching wrong answer and XOR mask must get as far as addition.
            let mut forged = goals;
            forged[3].out ^= flip;
            reject(
                2,
                &nodes,
                &forged,
                closed_fixture(&nodes, &forged),
                200 + bit / 8,
                Failure::Rule(3),
            );

            let mut witness = good.clone();
            witness[25] ^= flip | flip.rotate_left(1);
            reject(
                3,
                &nodes,
                &goals,
                witness,
                200 + if bit == 63 { 0 } else { bit / 8 },
                Failure::Conclusion(3),
            );
        }
        // Both replacements are valid proofs for their own source and target.
        let mut rewire = nodes;
        rewire[3].x = 2;
        let cert = closed_fixture(&rewire, &goals);
        assert_eq!(check_closed(&rewire, &goals, &cert), Ok(()));
        reject(4, &nodes, &goals, cert, 176, Failure::Graph(3));
        let mut replace = nodes;
        let mut other = goals;
        replace[3].op = 24;
        other[3].op = 24;
        other[3].out = seed.wrapping_sub(64);
        let cert = closed_fixture(&replace, &other);
        assert_eq!(check_closed(&replace, &other, &cert), Ok(()));
        reject(5, &nodes, &goals, cert, 160, Failure::Graph(3));
    }
    assert_eq!(totals, [4096, 4096, 4096, 4096, 64, 64]);
    assert_eq!(seen.len(), 16512);
}

#[test]
fn exact_prefix_and_capacity_boundaries() {
    let mut graph = Vec::new();
    let mut goals = Vec::new();
    for i in 0..4097u64 {
        graph.push(Node {
            op: 22,
            refs: u64::from(i > 0),
            x: i.saturating_sub(1),
            y: 1,
            z: 0,
        });
        goals.push(Goal {
            op: 22,
            x: i,
            y: 1,
            z: 0,
            out: i + 1,
        });
    }
    let valid = closed_fixture(&graph[..4096], &goals[..4096]);
    assert_eq!(check_closed(&graph[..4096], &goals[..4096], &valid), Ok(()));
    let over = closed_fixture(&graph, &goals);
    assert_eq!(first_change(&valid, &over), 8);
    assert_eq!(check_closed(&graph, &goals, &over), Err(Failure::Limit));
    let short = closed_fixture(&graph[..4], &goals[..4]);
    assert_eq!(check_closed(&graph[..4], &goals[..4], &short), Ok(()));
    for cut in 0..short.len() {
        assert_eq!(first_change(&short, &short[..cut]), 8 * cut);
        assert_eq!(
            check_closed(&graph[..4], &goals[..4], &short[..cut]),
            Err(Failure::Shape)
        );
    }
    // Four correct conditional bit rewrites are still the wrong proof language.
    let mut projection = vec![MAGIC, 4];
    for g in &goals[..4] {
        projection.extend([g.op, g.x, g.y, g.z, g.x ^ g.out]);
    }
    assert!(verify(&goals[..4], &projection));
    assert_eq!(
        check_closed(&graph[..4], &goals[..4], &projection),
        Err(Failure::Shape)
    );
}

#[test]
fn coherent_weaker_set_is_not_the_same_theorem() {
    let fixture = |m, t| {
        let plane = (0..64)
            .filter(|&i| i & m == t)
            .map(|i| 1u64 << i)
            .sum::<u64>();
        let legal = 0x73700370737;
        let live = plane & legal;
        let nodes = [
            Node {
                op: 15,
                refs: 0,
                x: m,
                y: t,
                z: 0,
            },
            Node {
                op: 19,
                refs: 0,
                x: 0,
                y: 0,
                z: 0,
            },
            Node {
                op: 21,
                refs: 3,
                x: 0,
                y: 1,
                z: 0,
            },
            Node {
                op: 29,
                refs: 1,
                x: 2,
                y: 42,
                z: 0,
            },
        ];
        let goals = [
            Goal {
                op: 15,
                x: m,
                y: t,
                z: 0,
                out: plane,
            },
            Goal {
                op: 19,
                x: 0,
                y: 0,
                z: 0,
                out: legal,
            },
            Goal {
                op: 21,
                x: plane,
                y: legal,
                z: 0,
                out: live,
            },
            Goal {
                op: 29,
                x: live,
                y: 42,
                z: 0,
                out: 1,
            },
        ];
        let proof = closed_fixture(&nodes, &goals);
        assert_eq!(check_closed(&nodes, &goals, &proof), Ok(()));
        (nodes, goals, proof)
    };
    let (graph, exact, good) = fixture(63u64, 42u64);
    let (weaker, weak, other) = fixture(61, 40);
    assert_eq!(
        (exact[2].out, weak[2].out),
        (1 << 42, (1 << 40) | (1 << 42))
    );
    assert_eq!(first_change(&good, &other), 32);
    assert_eq!(check_closed(&graph, &exact, &other), Err(Failure::Graph(0)));
    assert_eq!(
        check_closed(&weaker, &exact, &other),
        Err(Failure::Premise(0))
    );
    let mut omitted = weak;
    omitted[2].out = exact[2].out;
    omitted[3].x = omitted[2].out;
    let forged = closed_fixture(&weaker, &omitted);
    assert_eq!(first_change(&other, &forged), 157);
    assert_eq!(
        check_closed(&weaker, &omitted, &forged),
        Err(Failure::Rule(2))
    );
}

// omega64mmX 43c9d12, rows 49..74, rebased by 49. Operands of meet/or are ordinals.
#[test]
fn two_closed_derivations_of_the_singleton() {
    let rows: [(u64, u64, u64, u64); 26] = [
        (15, 1, 0, 6148914691236517205),
        (15, 2, 2, 14757395258967641292),
        (15, 4, 0, 1085102592571150095),
        (15, 8, 8, 18374966859414961920),
        (15, 16, 0, 281470681808895),
        (15, 32, 32, 18446744069414584320),
        (21, 0, 2, 361700864190383365),
        (21, 6, 4, 5519032976645),
        (21, 1, 3, 14699973487531969536),
        (21, 8, 5, 14699973484109365248),
        (21, 7, 9, 1 << 42),
        (15, 9, 1, 47851476196393130),
        (15, 9, 8, 6124988953138320640),
        (26, 11, 12, 6172840429334713770),
        (15, 18, 2, 225176545447116),
        (15, 18, 16, 3689292520605548544),
        (26, 14, 15, 3689517697150995660),
        (15, 36, 4, 4042322160),
        (15, 36, 32, 1085102592318504960),
        (26, 17, 18, 1085102596360827120),
        (21, 13, 16, 1234624599046636680),
        (21, 20, 19, 72624976668147840),
        (19, 0, 0, 0x73700370737),
        (21, 21, 22, (1 << 21) | (1 << 42)),
        (15, 32, 32, 18446744069414584320),
        (21, 23, 24, 1 << 42),
    ];
    let mut nodes = vec![];
    let mut goals = vec![];
    for (op, x, y, out) in rows {
        let paired = op == 21 || op == 26;
        let resolve = |u: u64| if paired { rows[u as usize].3 } else { u };
        nodes.push(Node {
            op,
            refs: if paired { 3 } else { 0 },
            x,
            y,
            z: 0,
        });
        goals.push(Goal {
            op,
            x: resolve(x),
            y: resolve(y),
            z: 0,
            out,
        });
    }
    let mut proof = closed_fixture(&nodes, &goals);
    assert_eq!(check_closed(&nodes, &goals, &proof), Ok(()));
    proof[2 + 6 * 25 + 3] = 5;
    assert_eq!(
        check_closed(&nodes, &goals, &proof),
        Err(Failure::Graph(25))
    );
    goals[23].out = 1 << 42;
    let weakened = closed_fixture(&nodes, &goals);
    assert_eq!(
        check_closed(&nodes, &goals, &weakened),
        Err(Failure::Rule(23))
    );
}

#[test]
fn ground_proof_requires_the_original_graph() {
    let nodes = [
        Node {
            op: 22,
            refs: 0,
            x: 127,
            y: 1,
            z: 0,
        },
        Node {
            op: 3,
            refs: 1,
            x: 0,
            y: 0,
            z: 0,
        },
        Node {
            op: 7,
            refs: 1,
            x: 1,
            y: 0,
            z: 1,
        },
    ];
    let goals = [
        Goal {
            op: 22,
            x: 127,
            y: 1,
            z: 0,
            out: 128,
        },
        Goal {
            op: 3,
            x: 128,
            y: 0,
            z: 0,
            out: 1 << 56,
        },
        Goal {
            op: 7,
            x: 1 << 56,
            y: 0,
            z: 1,
            out: 1 << 56,
        },
    ];
    let p = closed_fixture(&nodes, &goals);
    let check = |w: &[u64]| check_closed(&nodes, &goals, w);
    assert_eq!(check(&p), Ok(()));
    for k in 0..p.len() {
        assert_eq!(check(&p[..k]), Err(Failure::Shape));
        for bit in 0..64 {
            let mut bad = p.clone();
            bad[k] ^= 1 << bit;
            assert!(check(&bad).is_err(), "word {k} bit {bit}");
        }
    }
    assert_eq!(check(&[p.as_slice(), &[0]].concat()), Err(Failure::Shape));
    assert_eq!(check_closed(&[], &[], &[CLOSED, 0]), Err(Failure::Shape));
    assert_eq!(check(&vec![0; 2 + 6 * 4096 + 1]), Err(Failure::Limit));
    let mut literal = nodes;
    literal[1].refs = 0;
    literal[1].x = 128;
    let changed = closed_fixture(&literal, &goals);
    assert_eq!(check(&changed), Err(Failure::Graph(1)));
    assert_eq!(check_closed(&literal, &goals, &changed), Ok(()));
    for index in [1, 2, u64::MAX] {
        let mut cycle = nodes;
        cycle[1].x = index;
        assert_eq!(
            check_closed(&cycle, &goals, &closed_fixture(&cycle, &goals)),
            Err(Failure::Premise(1))
        );
    }
    let mut forged = goals;
    forged[1].out = 128;
    assert_eq!(
        check_closed(&nodes, &forged, &closed_fixture(&nodes, &forged)),
        Err(Failure::Rule(1))
    );
    assert_eq!(
        check_closed(
            &nodes[1..],
            &goals[1..],
            &closed_fixture(&nodes[1..], &goals[1..])
        ),
        Err(Failure::Premise(0))
    );
    assert_eq!(
        check(&[MAGIC, 1, 3, 128, 0, 0, 128 ^ (1 << 56)]),
        Err(Failure::Shape)
    );
}

#[test]
fn closed_relations_check_all_points_and_lanes() {
    let accepts = |op, x, y, z, out| {
        let n = [Node {
            op,
            refs: 0,
            x,
            y,
            z,
        }];
        let g = [Goal { op, x, y, z, out }];
        check_closed(&n, &g, &closed_fixture(&n, &g)).is_ok()
    };
    assert!(accepts(22, 0, 0, 0, 0));
    assert!(!accepts(22, 0, 0, 0, 1));
    assert!(accepts(22, u64::MAX, 1, 0, 0));
    assert!(!accepts(22, 1, 1, 1, 2));
    assert!(!accepts(0, 0, 0, 0, 0));
    assert!(!accepts(15, 0, 1, 0, 0));
    assert!(accepts(7, 511, 1, 1024, 511));
    assert!(!accepts(7, 511, 1, 0, 511));
    assert!(!accepts(7, 0, 512 << 50, 1, 0));
    assert!(accepts(
        7,
        0x5000000000000402,
        0x4000000100000,
        0x401,
        0x5004000000100001
    ));
    let legal = 0x73700370737;
    let mut complement = 0;
    for q in 0..8 {
        complement |= 1 << (8 * q + 7 - q);
    }
    let pair = (1 << 42) | (1 << 21);
    assert!(accepts(15, 21, 0, 0, 5519032976645));
    assert!(accepts(15, 42, 42, 0, 14699973484109365248));
    assert!(accepts(21, 5519032976645, 14699973484109365248, 0, 1 << 42));
    assert!(accepts(26, 1 << 21, 1 << 42, 0, pair));
    assert!(accepts(19, 0, 0, 0, legal));
    assert!(accepts(21, complement, legal, 0, pair));
    assert!(accepts(21, pair, 0xffffffff00000000, 0, 1 << 42));
    for i in 0..64 {
        assert!(accepts(3, 1 << i, 0, 0, 1 << (8 * (i % 8) + i / 8)));
        assert!(!accepts(19, 0, 0, 0, legal ^ (1 << i)));
        assert!(!accepts(
            21,
            pair,
            0xffffffff00000000,
            0,
            (1 << 42) ^ (1 << i)
        ));
    }
}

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
