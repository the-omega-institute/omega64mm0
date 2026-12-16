//! Reconstruct a selector specification from caller-owned nodes and goals.
//! Only the orientation of the final comparison reads the proposed output.
use omega64mm0_core::conversion::{first_live, increment};
use omega64mm0_core::{Goal, Node};
use std::fmt::Write;

pub(super) struct Target {
    pub names: Vec<String>,
    pub bodies: Vec<String>,
    pub rows: Vec<String>,
    pub hyp: String,
    pub text: String,
}
const MAX: usize = 16 * 1024 * 1024;

// verus-boundary f9feff6307618292bd0daa8e28b1dabbd47c700305bd585b73b452fa2c342e90 Encodes one literal bit as an MM0 selector name.
fn bit(x: u64, w: usize) -> &'static str {
    if x >> w & 1 == 1 {
        "high"
    } else {
        "low"
    }
}

// verus-boundary 437593cde64abf03e959ce6cba6ce83e521260c49bb13687f29f2de899ed4016 Serializes an input as a literal or a named MM0 reference.
fn wire(x: u64, edge: bool, w: usize) -> String {
    if edge {
        format!("r{x}w{w}")
    } else {
        bit(x, w).into()
    }
}

// verus-boundary 7d7b74ce8d27156fb75c70a182b60f7ea26272ec8dd128030a01b28243f7deb8 Serializes a binary selector application.
fn choose(x: &str, a: &str, b: &str) -> String {
    format!("( {x} {a} {b} )")
}

// verus-boundary 85b8cb6569a981454b42bee08205d8398b58cb8f579a7a37b1535f4982cd4b46 Expands one symbolic gate into MM0 applications of its four table entries.
fn table(op: &str, x: &str, y: &str) -> String {
    format!("( {x} ( {y} ( {op}00 f t ) ( {op}01 f t ) ) ( {y} ( {op}10 f t ) ( {op}11 f t ) ) )")
}

impl Target {
    // verus-boundary e86226c7102bfcdb5350afbd90545b1c500c91c1609df96e458d8b2626d1e69f Serializes one MM0 definition and records its textual body.
    fn gate(&mut self, name: String, body: String) -> String {
        writeln!(
            self.text,
            "def {name} (f t: bit): bit = $ {} $;",
            &body[2..body.len() - 2]
        )
        .unwrap();
        self.names.push(name.clone());
        self.bodies.push(body);
        name
    }

    // Adding 2^w toggles result bit w. Share the two cases by swapping f and t.
    // verus-boundary 673648931edfea5ac022efa64579aed9ac080082da5e1cffc8ecc8d0fc59b4d9 Reconstructs the symbolic counter from input wires. Verus covers residue bounds and the crossing decision only.
    fn tally(&mut self, i: usize, bits: Vec<String>) -> Vec<String> {
        let mut sums = vec![];
        let mut serial = 0;
        while 1usize << sums.len() <= bits.len() {
            let w = sums.len();
            let span = 1usize << w;
            let mut next = vec![String::from("low"); span];
            for j in (0..bits.len()).rev() {
                let mut row = vec![String::from("low"); span];
                let first = first_live(span, bits.len() - j);
                for n in first..span.min(j + 1) {
                    let zero = choose(&next[n], "f", "t");
                    let (idx, flip) = increment(n, span);
                    let one = if flip {
                        choose(&next[idx], "t", "f")
                    } else {
                        choose(&next[idx], "f", "t")
                    };
                    row[n] = self.gate(format!("ct{i}n{serial}"), choose(&bits[j], &zero, &one));
                    serial += 1;
                }
                next = row;
            }
            sums.push(next.swap_remove(0));
        }
        sums
    }

    // The last borrow of any lane suppresses all six writes together.
    // verus-boundary c57ed19a139ba953df772175b85b1851e03c5b1ec62fbf82d77963083f4be969 Rebuilds MM0 lane wiring from bound source nodes. The separate Verus check establishes the input domain only.
    fn lanes(&mut self, i: usize, n: Node) {
        let triple = |op: &str, x: &str, y: &str, c: &str| {
            choose(
                x,
                &table(&format!("{op}0"), y, c),
                &table(&format!("{op}1"), y, c),
            )
        };
        let input = |w| wire(n.x, n.refs & 1 != 0, w);
        let mut miss = String::from("low");
        let mut values: Vec<_> = (0..64).map(input).collect();
        for lane in 0..6 {
            let mask = 511u64 << (10 * lane);
            let sub = n.refs & 4 != 0 || n.z & mask != 0;
            let add = n.refs & 2 != 0 || n.y & mask != 0;
            let mut borrow = String::from("low");
            let mut carry = String::from("low");
            for j in 0..9 {
                let w = 10 * lane + j;
                let x = input(w);
                let d = wire(n.z, n.refs & 4 != 0, w);
                if n.op == 7 {
                    let a = wire(n.y, n.refs & 2 != 0, w);
                    let diff = if sub {
                        self.gate(format!("d{i}w{w}"), triple("sum", &x, &d, &borrow))
                    } else {
                        x.clone()
                    };
                    values[w] = if add {
                        self.gate(format!("s{i}w{w}"), triple("sum", &diff, &a, &carry))
                    } else {
                        diff.clone()
                    };
                    if add && j < 8 {
                        carry = self.gate(format!("c{i}w{w}"), triple("carry", &diff, &a, &carry));
                    }
                }
                if sub {
                    // When d and the incoming borrow agree, x cannot change the outgoing borrow.
                    let out = match d.as_str() {
                        "low" => choose(
                            &borrow,
                            "( borrow000 f t )",
                            &choose(&x, "( borrow001 f t )", "( borrow101 f t )"),
                        ),
                        "high" => choose(
                            &borrow,
                            &choose(&x, "( borrow010 f t )", "( borrow110 f t )"),
                            "( borrow111 f t )",
                        ),
                        _ => triple("borrow", &x, &d, &borrow),
                    };
                    borrow = self.gate(format!("b{i}w{w}"), out);
                }
            }
            if sub {
                miss = self.gate(format!("m{i}l{lane}"), table("union", &miss, &borrow));
            }
        }
        for (w, next) in values.iter().enumerate() {
            let body = match n.op {
                8 if w == 0 => choose(&miss, "t", "f"),
                8 => choose("low", "f", "t"),
                _ if next == &input(w) => choose(next, "f", "t"),
                _ => choose(&miss, &choose(next, "f", "t"), &choose(&input(w), "f", "t")),
            };
            self.gate(format!("r{i}w{w}"), body);
        }
    }

    // verus-boundary c3c4f1c807e8ed8928dd79eeb1ba929f894dba3c0fb4fdfd87b299fe492af50a Reconstructs wiring per instruction and checks operand domains after reference binding. MM0 translation is outside the Verus core.
    fn lower(&mut self, i: usize, node: Node, g: &Goal) -> Result<(), String> {
        let Node { op, refs, x, y, z } = node;
        let invalid = || format!("invalid selector operands at row {i}");
        if matches!(op, 7 | 8) {
            if !omega64mm0_core::valid_lane_inputs(g.x, g.y, g.z) {
                return Err(invalid());
            }
            self.lanes(i, node);
            return if self.text.len() > MAX {
                Err("resource limit: selector definitions".into())
            } else {
                Ok(())
            };
        }
        if z != 0
            || refs >= 4
            || (refs & 1 != 0 && x >= i as u64)
            || (refs & 2 != 0 && y >= i as u64)
            || (matches!(op, 1..=4 | 6 | 17 | 18 | 20 | 32) && (y != 0 || refs >= 2))
            || (op == 5 && g.y >= 64)
            || (op == 16 && (g.x >= 8 || g.y >= 8))
            || (matches!(op, 17 | 18) && g.x >= 64)
            || (op == 15 && (refs != 0 || x >= 64 || y & !x != 0))
            || (op == 19 && (refs != 0 || x != 0 || y != 0))
            || (matches!(op, 28 | 29) && (refs >= 2 || y >= 64))
        {
            return Err(invalid());
        }
        let mut carry = if matches!(op, 24 | 32) { "high" } else { "low" }.to_owned();
        let input = |w| wire(x, refs & 1 != 0, w);
        let sums = match op {
            4 => self.tally(i, (0..64).map(input).collect()),
            6 => {
                let mut zeros = vec![];
                for j in 0..30 {
                    let nz = self.gate(
                        format!("nz{i}d{j}"),
                        table("union", &input(j * 2), &input(j * 2 + 1)),
                    );
                    zeros.push(self.gate(format!("zero{i}d{j}"), choose(&nz, "t", "f")));
                }
                self.tally(i, zeros)
            }
            17 => self.tally(i, (3..6).map(input).collect()),
            _ => vec![],
        };
        for w in 0..64 {
            let a = input(w);
            let b = wire(y, refs & 2 != 0, w);
            let body = match op {
                1 | 2 => {
                    let keep = (w / 8 == w % 8) == (op == 1);
                    choose(if keep { &a } else { "low" }, "f", "t")
                }
                3 => {
                    let mut expr = format!("( transpose{w}");
                    for j in 0..64 {
                        write!(expr, " ( {} f t )", input(j)).unwrap();
                    }
                    expr.push_str(" )");
                    expr
                }
                4 | 6 | 17 => choose(sums.get(w).map_or("low", String::as_str), "f", "t"),
                5 => match w {
                    0..=5 => choose(&b, "f", "t"),
                    6..=59 => choose(&input(w - 6), "f", "t"),
                    63 => choose(&a, "t", "f"),
                    _ => choose(&a, "f", "t"),
                },
                16 => match w {
                    0..=2 => choose(&a, "f", "t"),
                    3..=5 => table("xor", &input(w - 3), &wire(y, refs & 2 != 0, w - 3)),
                    _ => choose("low", "f", "t"),
                },
                18 if w < 3 => table("xor", &a, &input(w + 3)),
                18 => choose(if w < 6 { &a } else { "low" }, "f", "t"),
                20 => choose(if w < 60 && w % 6 >= 3 { &a } else { "low" }, "f", "t"),
                15 | 19 => {
                    let mut p = "high".to_owned();
                    for j in 0..6 {
                        let xj = bit(w as u64, j);
                        let local = if op == 15 && x >> j & 1 == 1 {
                            table("same", xj, bit(y, j))
                        } else if op == 19 && j < 5 {
                            table("noPair", xj, bit(w as u64, j + 1))
                        } else {
                            continue;
                        };
                        let v = self.gate(format!("test{i}w{w}b{j}"), local);
                        p = self.gate(format!("all{i}w{w}b{j}"), table("meet", &p, &v));
                    }
                    choose(&p, "f", "t")
                }
                21 | 25 => table("meet", &a, &b),
                26 => table("union", &a, &b),
                27 => table("xor", &a, &b),
                22 | 24 | 32 => {
                    let (a, b) = if op == 32 {
                        ("low".to_owned(), a)
                    } else {
                        (a, b)
                    };
                    let y = if op != 22 {
                        self.gate(format!("inv{i}w{w}"), choose(&b, "t", "f"))
                    } else {
                        b
                    };
                    let p = self.gate(format!("par{i}w{w}"), table("xor", &a, &y));
                    let value = table("xor", &p, &carry);
                    if w < 63 {
                        carry = self.gate(
                            format!("carry{i}w{w}"),
                            format!("( {p} ( {a} f t ) ( {carry} f t ) )"),
                        );
                    }
                    value
                }
                28 | 29 => {
                    let j = if op == 28 {
                        w.checked_sub(y as usize)
                    } else {
                        Some(w + y as usize)
                    };
                    let v = j
                        .filter(|&k| k < 64)
                        .map(input)
                        .unwrap_or_else(|| "low".into());
                    choose(&v, "f", "t")
                }
                _ => return Err(format!("unsupported selector opcode {op} at row {i}")),
            };
            self.gate(format!("r{i}w{w}"), body);
        }
        if self.text.len() > MAX {
            return Err("resource limit: selector definitions".into());
        }
        Ok(())
    }

    // verus-boundary e89aa8e2023465273c08a75c076febd177932812b8c0cf53f31817248a31f9fb Reconstructs canonical MM0 bytes for caller supplied source and goal rows with checked reference bindings.
    pub fn new(graph: &[Node], goals: &[Goal]) -> Result<Self, String> {
        if graph.is_empty() || graph.len() != goals.len() || graph.len() > 4096 {
            return Err("invalid selector row count".into());
        }
        let mut target = Self {
            names: ["ok", "bad", "board", "low", "high"]
                .map(str::to_owned)
                .to_vec(),
            bodies: vec!["f".into(), "t".into()],
            rows: vec![],
            hyp: format!("( board{} )", " ok".repeat(64)),
            text: include_str!("../../../spec/selectors.mm0").into(),
        };
        for (idx, line) in target.text.lines().skip(7).enumerate() {
            if !(20..84).contains(&idx) {
                let (name, body) = line
                    .strip_prefix("def ")
                    .and_then(|s| s.strip_suffix(" $;"))
                    .and_then(|s| s.split_once(" (f t: bit): bit = $ "))
                    .ok_or("invalid MM0 table")?;
                target.names.push(name.to_owned());
                target.bodies.push(format!("( {body} )"));
                continue;
            }
            let w = idx - 20;
            let name = format!("transpose{w}");
            let (args, body) = line
                .strip_prefix(&format!("def {name} ("))
                .and_then(|s| s.strip_suffix(" $;"))
                .and_then(|s| s.split_once(": bit): bit = $ "))
                .ok_or("invalid MM0 projection")?;
            let vars = (0..64).map(|j| format!("b{j}")).collect::<Vec<_>>();
            if !vars.iter().any(|v| v == body)
                || args
                    .split_ascii_whitespace()
                    .map(|v| v.trim_start_matches('_'))
                    .ne(vars.iter().map(String::as_str))
            {
                return Err("invalid MM0 projection variables".into());
            }
            target.names.push(name);
            target.bodies.push(body.into());
        }
        if target.names.len() != 113 {
            return Err("incomplete MM0 tables".into());
        }
        for (i, &node) in graph.iter().enumerate() {
            if !omega64mm0_core::binds(goals, i, &node) {
                return Err(format!("selector graph mismatch at row {i}"));
            }
            target.lower(i, node, &goals[i])?;
        }
        for (i, (node, g)) in graph.iter().zip(goals).enumerate() {
            let Node { op, refs, x, y, z } = node;
            let mut goal = String::from("( board");
            for w in 0..64 {
                let args = if g.out >> w & 1 == 0 {
                    "ok bad"
                } else {
                    "bad ok"
                };
                write!(goal, " ( r{i}w{w} {args} )").unwrap();
            }
            goal.push_str(" )");
            writeln!(
                target.text,
                "theorem row{i}op{op}ref{refs}x{x}y{y}z{z}: $ {} $ > $ {} $;",
                &target.hyp[2..target.hyp.len() - 2],
                &goal[2..goal.len() - 2]
            )
            .unwrap();
            target.rows.push(goal);
        }
        if target.text.len() > MAX {
            return Err("resource limit: selector specification".into());
        }
        Ok(target)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{goals, program};
    #[test]
    fn result_cannot_change_the_circuit() {
        let graph = program("plus 0 0 0").unwrap();
        let a = Target::new(&graph, &goals("plus 0 0 0 0").unwrap()).unwrap();
        let b = Target::new(&graph, &goals("plus 0 0 0 1").unwrap()).unwrap();
        assert_eq!(a.hyp, b.hyp);
        assert_eq!(a.bodies, b.bodies);
        assert_eq!(a.names, b.names);
        assert_ne!(a.rows, b.rows);
        assert!(a.rows[0].contains("( r0w0 ok bad )"));
        assert!(b.rows[0].contains("( r0w0 bad ok )"));
        assert!(a.bodies.iter().any(|e| e.contains("xor11")));
    }

    #[test]
    fn transpose_uses_every_input_once() {
        let t = Target::new(
            &program("transpose 128 0 0").unwrap(),
            &goals("transpose 128 0 0 72057594037927936").unwrap(),
        )
        .unwrap();
        let mut seen = [false; 64];
        for w in 0..64 {
            let id = t
                .names
                .iter()
                .position(|n| *n == format!("transpose{w}"))
                .unwrap();
            let arg = t.bodies[id - 3]
                .strip_prefix('b')
                .unwrap()
                .parse::<usize>()
                .unwrap();
            assert_eq!((arg / 8, arg % 8), (w % 8, w / 8));
            assert!(!seen[arg]);
            seen[arg] = true;
        }
        assert!(seen.into_iter().all(|x| x));
    }

    #[test]
    fn coordinate_and_count_domains() {
        for (p, g) in [
            ("zoom 0 64 0", "zoom 0 64 0 0"),
            ("eyes 0 1 0", "eyes 0 1 0 30"),
            ("cell 8 0 0", "cell 8 0 0 0"),
            ("cell 1 8 0", "cell 1 8 0 0"),
            ("conj 64 0 0", "conj 64 0 0 0"),
            ("shell 64 0 0", "shell 64 0 0 0"),
            ("count 0 1 0", "count 0 1 0 0"),
            ("neg 0 0 1", "neg 0 0 1 0"),
            ("shadow 0 0 1", "shadow 0 0 1 0"),
            ("plus 63 1 0\nconj $0 0 0", "plus 63 1 0 64\nconj 64 0 0 72"),
        ] {
            assert!(
                Target::new(&program(p).unwrap(), &goals(g).unwrap()).is_err(),
                "{p}"
            );
        }
        let p = program("cell 2 7 0\nconj $0 0 0\nshell $0 0 0\ncount $1 0 0").unwrap();
        let mut g = goals("cell 2 7 0 42\nconj 42 0 0 47\nshell 42 0 0 2\ncount 47 0 0 5").unwrap();
        let target = Target::new(&p, &g).unwrap();
        g[3].out = 6;
        let other = Target::new(&p, &g).unwrap();
        assert_eq!(target.bodies, other.bodies);
        assert_ne!(target.rows, other.rows);
    }

    #[test]
    fn full_adder_and_borrow_tables() {
        let t = Target::new(
            &program("step 0 0 0").unwrap(),
            &goals("step 0 0 0 0").unwrap(),
        )
        .unwrap();
        for a in 0..=1 {
            for b in 0..=1 {
                for c in 0..=1 {
                    let total = a + b + c;
                    for (op, v) in [
                        ("sum", total % 2 == 1),
                        ("borrow", a < b + c),
                        ("carry", total >= 2),
                    ] {
                        let k = t
                            .names
                            .iter()
                            .position(|n| *n == format!("{op}{a}{b}{c}"))
                            .unwrap();
                        assert_eq!(
                            t.bodies[k - 3],
                            if v { "( high f t )" } else { "( low f t )" }
                        );
                    }
                }
            }
        }
    }
    #[test]
    fn lane_domain_and_goal_do_not_choose_the_guard() {
        for (src, goal) in [
            ("step 0 0 0", "step 0 0 0 0"),
            ("step 511 1 1024", "step 511 1 1024 511"),
            ("hit 511 1 1024", "hit 511 1 1024 0"),
            ("step 1 0 0\nhit $0 $0 $0", "step 1 0 0 1\nhit 1 1 1 1"),
        ] {
            let p = program(src).unwrap();
            let mut g = goals(goal).unwrap();
            let a = Target::new(&p, &g).unwrap();
            g.last_mut().unwrap().out ^= 1;
            let b = Target::new(&p, &g).unwrap();
            assert_eq!(a.bodies, b.bodies);
            assert_ne!(a.rows, b.rows);
        }
        for name in ["step", "hit"] {
            for slots in [
                "511 1 0",
                "512 0 1",
                "0 512 1",
                "0 0 512",
                "0 1152921504606846976 1",
                "0 0 1152921504606846976",
            ] {
                let line = format!("{name} {slots}");
                assert!(
                    Target::new(
                        &program(&line).unwrap(),
                        &goals(&format!("{line} 0")).unwrap()
                    )
                    .is_err(),
                    "{line}"
                );
            }
        }
    }
    #[test]
    fn equal_values_and_rewired_edges() {
        let gs = goals("plane 63 0 0 1\nmeet 1 1 0 1").unwrap();
        let edge = program("plane 63 0 0\nmeet $0 $0 0").unwrap();
        let literal = program("plane 63 0 0\nmeet 1 1 0").unwrap();
        let original = Target::new(&edge, &gs).unwrap();
        assert_ne!(original.text, Target::new(&literal, &gs).unwrap().text);
        assert!(original
            .bodies
            .iter()
            .any(|x| x.contains("r0w63") && x.contains("meet11")));
        let mut bad = gs;
        bad[1].x = 0;
        assert!(Target::new(&edge, &bad).is_err());
        for (p, g) in [
            ("no11 1 0 0", "no11 1 0 0 0"),
            ("plane 1 2 0", "plane 1 2 0 0"),
            ("meet $0 0 0", "meet 0 0 0 0"),
            ("shl 0 64 0", "shl 0 64 0 0"),
            ("hit 0 0 $0", "hit 0 0 0 1"),
        ] {
            assert!(Target::new(&program(p).unwrap(), &goals(g).unwrap()).is_err());
        }
    }
}
