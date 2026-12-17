//! MM0B v1, stripped public selector profile. Each statement has a fresh heap.
//! Expression IDs are allocation identities, including in Ref and Refl.
use crate::selector::Target;

#[cfg(test)]
type Check<T> = Result<T, &'static str>;
#[cfg(test)]
use omega64mm0_core::conversion;
#[cfg(test)]
use omega64mm0_core::conversion::ReductionError;
#[cfg(test)]
use omega64mm0_core::conversion::VAR;
#[cfg(test)]
use omega64mm0_core::conversion::{App, Entry::*};
use omega64mm0_core::file::{Renderer, Tables};
use omega64mm0_core::machine::State;
use omega64mm0_core::reader::Cursor;
#[cfg(test)]
use omega64mm0_core::reader::{BOUNDS, CODE};
#[cfg(test)]
use omega64mm0_core::text::Expected;
use omega64mm0_core::unify::CAP;
#[cfg(test)]
use omega64mm0_core::unify::MATCH;
#[cfg(test)]
use omega64mm0_core::unify::{unify, LIMIT};

#[cfg(test)]
struct Storage;
#[cfg(test)]
impl omega64mm0_core::machine::ArgumentStorage for Storage {
    // verus-boundary e1f3244e7dc07dee14f1753056ca369d4120a8431d5d0bd374ceeb30ab5b035d Allocates term slots without access to the proof state.
    fn slots(&self, n: usize) -> Vec<usize> {
        vec![0; n]
    }
}

trait Statement {
    #[cfg(test)]
    fn apply(&mut self, t: usize, prior: usize) -> Check<()>;
    fn reserve_buffers(&mut self, p: Cursor);
    #[cfg(test)]
    fn run(
        &mut self,
        p: Cursor,
        defs: &[Cursor],
        thm: bool,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<usize>;
    #[cfg(test)]
    fn matches(&self, e: usize, text: &str, names: &[String], wide: bool) -> Check<()>;
}

impl Statement for State {
    #[cfg(test)]
    fn apply(&mut self, t: usize, prior: usize) -> Check<()> {
        let n = conversion::arity(t, prior).ok_or("MMB forward reference")?;
        self.application(t, prior, vec![0; n], false)
    }

    // verus-boundary 5b8f4d62efd71dbc475d29d8877574d88229374ffdd06114c3838c45d3d1e617 Provides storage for one statement bounded by its bytes and the checked entry limit.
    fn reserve_buffers(&mut self, p: Cursor) {
        // Only congruence can grow the stack by more than one entry.
        // Above CAP the final command could still add up to 64 entries.
        let n = p.0.len().min(CAP);
        let bound = if n == CAP {
            CAP + 64
        } else {
            let wide = p.0.iter().filter(|&&b| b == 0x1a).count();
            (n + 63 * wide).min(CAP + 64)
        };
        self.arena.reserve(64 + n);
        self.heap.reserve(64 + n);
        self.stack.reserve(bound);
    }

    #[cfg(test)]
    fn run(
        &mut self,
        p: Cursor,
        defs: &[Cursor],
        thm: bool,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<usize> {
        self.reserve_buffers(p);
        self.execute(p, defs, thm, fuel, work, &Storage)
    }

    #[cfg(test)]
    fn matches(&self, e: usize, text: &str, names: &[String], wide: bool) -> Check<()> {
        omega64mm0_core::text::matches(
            &self.arena,
            e,
            Cursor(text.as_bytes()),
            &views(names),
            if wide { 64 } else { 2 },
            &mut [0; 128],
        )
    }
}

impl omega64mm0_core::machine::ArgumentStorage for Target {
    // verus-boundary e1f3244e7dc07dee14f1753056ca369d4120a8431d5d0bd374ceeb30ab5b035d Provides argument storage to the stripped proof checker.
    fn slots(&self, n: usize) -> Vec<usize> {
        vec![0; n]
    }
}

impl omega64mm0_core::file::Host for Target {
    // verus-boundary 1e40ab887a6868d5077505bdc20cc2174606f46613c5c0f544fde8f6473aa17d Allocates buffers for one statement. The core validates freshness.
    fn state(&self, stmt: Cursor) -> State {
        let mut st = State::default();
        st.reserve_buffers(stmt);
        st
    }
}

// verus-boundary 61ce8160d43bc75107819067997671d3de7f3546a962ade2e2f2840e1c9cb243 Borrows the ordered target bytes without tokenization.
fn views(strings: &[String]) -> Vec<Cursor<'_>> {
    strings.iter().map(|s| Cursor(s.as_bytes())).collect()
}

// verus-boundary 5fa263f595edd8f88129e63b4df58819de23826ceb4fd8b2c9c608584569d507 Supplies an untrusted permutation that the core checks and clears before reading projections.
fn name_order(names: &[Cursor]) -> Vec<usize> {
    let mut ids: Vec<_> = (0..names.len()).collect();
    ids.sort_unstable_by_key(|&i| names[i].0);
    ids
}

impl Renderer for Target {
    // verus-boundary 4cda1ed75ac029d3962552c32e69cf6d2b381f6aa8f200c13829bb5eb3ce02ef Builds an untrusted candidate from the core's decoded rows.
    fn render(
        graph: &[omega64mm0_core::Node],
        goals: &[omega64mm0_core::Goal],
    ) -> Result<Self, String> {
        Target::new(graph, goals)
    }

    // verus-boundary 9e5b0b6d1ac588775ff9222bf37e16cb553dc28a9c1f97be222efb62e5fd530d Supplies candidate views and a permutation. The core checks them against the submitted bytes.
    fn tables(&self) -> Tables<'_> {
        let names = views(&self.names);
        Tables {
            source: Cursor(self.text.as_bytes()),
            order: name_order(&names),
            names,
            bodies: views(&self.bodies),
            rows: views(&self.rows),
            aux: &self.aux,
            hyp: Cursor(self.hyp.as_bytes()),
        }
    }
}

#[cfg(test)]
fn verify(
    target: &Target,
    graph: &[omega64mm0_core::Node],
    goals: &[omega64mm0_core::Goal],
    bytes: &[u8],
) -> Check<()> {
    omega64mm0_core::file::verify_rendered(
        graph,
        goals,
        target.text.as_bytes(),
        bytes,
        target,
        &mut vec![0; CAP],
    )
    .map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn board_definitions_keep_the_original_inputs() {
        let mut accepted = Vec::new();
        for (src, expected, col, old, new) in [
            ("pinch $0 0 0", 1, 63, "r0w63", "r0w62"),
            ("coherence $0 0 0", 0, 63, "low", "r0w63"),
            ("transpose $0 0 0", 1, 63, "transpose63", "transpose62"),
            ("transpose $0 0 0", 1, 56, "r0w63", "r0w62"),
            ("count $0 0 0", 1, 0, "ct1n63", "ct1n62"),
            ("count 18446744073709551615 0 0", 64, 7, "low", "high"),
            ("eyes $0 0 0", 29, 0, "ct1n29", "ct1n28"),
            ("eyes 17293822569102704640 0 0", 30, 5, "low", "high"),
            ("shell $0 0 0", 0, 0, "ct1n2", "ct1n1"),
            ("shell 63 0 0", 3, 2, "low", "high"),
            ("step 511 1 1024", 511, 0, "m1l1", "low"),
            ("hit 511 1 1024", 0, 0, "m1l1", "low"),
            ("step 256 255 0", 511, 8, "s1w8", "low"),
            ("step 256 0 1", 255, 8, "d1w8", "low"),
            ("step 255 1 0", 256, 8, "s1w8", "low"),
            ("hit 511 511 511", 1, 0, "m1l0", "low"),
            ("step 1 1 1", 1, 8, "s1w8", "s1w7"),
            ("hit 1 1 1", 1, 0, "t f", "f t"),
            ("step 0 1125899906842624 0", 1u64 << 50, 50, "s1w50", "low"),
            (
                "step 9223372036854775808 0 0",
                1u64 << 63,
                63,
                "high",
                "low",
            ),
            ("step 1 0 1", 0, 0, "d1w0", "low"),
            ("hit 1 0 0", 1, 63, "low", "high"),
            ("step 1025 1025 1025", 1025, 10, "m1l1", "m1l0"),
            ("zoom $0 63 0", (1u64 << 63) + 127, 6, "r0w0", "high"),
            ("zoom $0 63 0", (1u64 << 63) + 127, 63, "r0w63", "r0w62"),
            ("cell $0 2 0", 25, 3, "r0w0", "high"),
            ("conj $0 0 0", 1, 0, "r0w3", "r0w4"),
            ("shadow $0 0 0", 0, 59, "r0w59", "r0w58"),
            ("plus $0 0 0", 1, 0, "low", "r0w1"),
            ("plus $0 0 0", 1, 63, "carry1w62", "low"),
            ("minus $0 1 0", 0, 0, "high", "r0w0"),
            ("minus $0 1 0", 0, 63, "par1w63", "high"),
            ("neg $0 0 0", u64::MAX, 63, "par1w63", "high"),
            ("plus 18446744073709551615 $0 0", 0, 63, "carry1w62", "high"),
            ("minus 0 $0 0", u64::MAX, 63, "carry1w62", "low"),
            (
                "neg 9223372036854775808 0 0",
                1u64 << 63,
                63,
                "carry1w62",
                "high",
            ),
            ("plane 1 0 0", 0x5555555555555555u64, 63, "same10", "same01"),
            ("no11 0 0 0", 7932808202039, 63, "noPair11", "same01"),
            ("meet $0 0 0", 0, 63, "r0w63", "low"),
            ("and $0 0 0", 0, 63, "meet01", "meet10"),
            ("or $0 0 0", 1, 63, "union01", "union10"),
            ("xor $0 0 0", 1, 63, "xor01", "xor10"),
            ("shr $0 42 0", 0, 63, "low", "r0w63"),
            ("shl $0 1 0", 2, 63, "r0w62", "r0w61"),
        ] {
            let graph = crate::program(&format!("plane 63 0 0\n{src}")).unwrap();
            let line = src.replace("$0", "1");
            let goals = crate::goals(&format!("plane 63 0 0 1\n{line} {expected}")).unwrap();
            let t = Target::new(&graph, &goals).unwrap();
            let names = views(&t.names);
            let mut bodies = views(&t.bodies);
            let rows = views(&t.rows);
            let mut st = State {
                arena: vec![
                    App {
                        id: 0,
                        args: vec![],
                    },
                    App {
                        id: 1,
                        args: vec![],
                    },
                    App {
                        id: 2,
                        args: vec![0; 64],
                    },
                ],
                stack: vec![],
                heap: vec![],
                hyp: Some(2),
            };
            for w in 0..64 {
                let id = t
                    .names
                    .iter()
                    .position(|s| s == &format!("r1w{w}"))
                    .unwrap();
                let bit = ((expected >> w) & 1) as usize;
                st.arena.push(App {
                    id,
                    args: vec![bit, 1 - bit],
                });
            }
            let selected = st.arena[3 + col].id - 3;
            st.arena.push(App {
                id: 2,
                args: (3..67).collect(),
            });
            let check_as = |table: &[Cursor], stated: &[omega64mm0_core::Goal], proof: &State| {
                let spec = Expected {
                    source: Cursor(t.text.as_bytes()),
                    names: &names,
                    bodies: table,
                    rows: &rows,
                    graph: &graph,
                    goals: stated,
                    aux: &t.aux,
                    hyp: Cursor(t.hyp.as_bytes()),
                };
                spec.compare(
                    names.len() + t.aux.len() + 1,
                    true,
                    proof,
                    67,
                    0,
                    &mut [0; 128],
                )
            };
            if matches!(graph[1].op, 7 | 8) {
                let mut other = goals.clone();
                other[1].out ^= 1;
                st.arena[3].args.swap(0, 1);
                assert_eq!(check_as(&bodies, &other, &st), Err(MATCH), "{src}");
                st.arena[3].args.swap(0, 1);
            }
            let check = |table: &[Cursor]| check_as(table, &goals, &st);
            assert_eq!(check(&bodies), Ok(()), "{src}");
            if matches!(src, "step 511 1 1024" | "hit 511 1 1024") {
                // Unused head bits cannot turn an illegal operand into a miss.
                for pos in 60..64 {
                    let mut other = goals.clone();
                    other[1].y |= 1u64 << pos;
                    assert_eq!(check_as(&bodies, &other, &st), Err(MATCH));
                    other[1].y = 1;
                    other[1].z |= 1u64 << pos;
                    assert_eq!(check_as(&bodies, &other, &st), Err(MATCH));
                }
            }
            if graph[1].op == 3 && col == 56 {
                // Input bits 6 and 7 are both zero, yet the projection must use 7.
                let mut altered = bodies.clone();
                let k = 25 + col - 3;
                assert_eq!(t.bodies[k], "b7");
                altered[k] = Cursor(b"b6");
                assert_eq!(check(&altered), Err(MATCH));
            }
            if src == "step 1025 1025 1025" {
                for id in (3..5).chain(9..13).chain(89..113) {
                    let mut altered = bodies.clone();
                    let k = id - 3;
                    altered[k] = Cursor(match t.bodies[k].as_str() {
                        "f" => b"t",
                        "t" => b"f",
                        "( low f t )" => b"( high f t )",
                        "( high f t )" => b"( low f t )",
                        _ => panic!("unexpected lane table {}", t.names[id]),
                    });
                    if check(&altered) != Err(MATCH) {
                        accepted.push(match id {
                            3 => "low",
                            4 => "high",
                            9..=12 => "union",
                            89..=96 => "sum",
                            97..=104 => "borrow",
                            _ => "carry",
                        });
                    }
                }
                for (name, left, right) in [
                    ("d1w0", "sum000", "sum001"),
                    ("b1w0", "borrow010", "borrow110"),
                    ("b1w8", "borrow001", "borrow101"),
                    ("s1w8", "c1w7", "c1w6"),
                    ("c1w7", "carry111", "carry110"),
                    ("m1l1", "b1w18", "b1w8"),
                    ("m1l1", "m1l0", "low"),
                    ("d1w10", "low", "b1w8"),
                ] {
                    let k = t.names.iter().position(|s| s == name).unwrap() - 3;
                    let changed = t.bodies[k].replacen(left, right, 1);
                    assert_ne!(changed, t.bodies[k]);
                    let mut altered = bodies.clone();
                    altered[k] = Cursor(changed.as_bytes());
                    if check(&altered) != Err(MATCH) {
                        accepted.push(name);
                    }
                }
            }
            if col == 0 && matches!(graph[1].op, 4 | 6 | 17) {
                let (from, to) = match graph[1].op {
                    4 => ("r0w63", "r0w62"),
                    6 => ("zero1d29", "zero1d28"),
                    _ => ("r0w5", "r0w4"),
                };
                for (name, old, new) in [
                    ("ct1n0", from, to),
                    ("ct1n0", "t f", "f t"),
                    ("ct1n1", "ct1n0", "low"),
                    ("nz1d29", "r0w59", "r0w60"),
                    ("zero1d29", "nz1d29", "nz1d28"),
                ] {
                    if graph[1].op != 6 && !name.starts_with("ct") {
                        continue;
                    }
                    let k = t.names.iter().position(|s| s == name).unwrap() - 3;
                    let changed = t.bodies[k].replacen(old, new, 1);
                    assert_ne!(changed, t.bodies[k]);
                    let mut altered = bodies.clone();
                    altered[k] = Cursor(changed.as_bytes());
                    if check(&altered) != Err(MATCH) {
                        accepted.push(name);
                    }
                }
            }
            if col == 63 && matches!(graph[1].op, 22 | 24 | 32) {
                for (name, from, to) in [
                    ("carry1w62", "carry1w61", "carry1w60"),
                    ("par1w63", "xor10", "xor01"),
                    ("inv1w63", "t f", "f t"),
                ] {
                    if graph[1].op == 22 && name == "inv1w63" {
                        continue;
                    }
                    let k = t.names.iter().position(|s| s == name).unwrap() - 3;
                    let changed = t.bodies[k].replacen(from, to, 1);
                    assert_ne!(changed, t.bodies[k]);
                    let mut altered = bodies.clone();
                    altered[k] = Cursor(changed.as_bytes());
                    if check(&altered) != Err(MATCH) {
                        accepted.push(name);
                    }
                }
            }
            let replacement = t.bodies[selected].replacen(old, new, 1);
            assert_ne!(replacement, t.bodies[selected], "{src}");
            bodies[selected] = Cursor(replacement.as_bytes());
            if check(&bodies) != Err(MATCH) {
                accepted.push(src);
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
    }

    #[test]
    fn full_auxiliary_schedule_at_word_and_division_boundaries() {
        let mut accepted = Vec::new();
        for (source, out) in [
            ("times 7 0 0", 0),
            ("times 3 9223372036854775808 0", 1u64 << 63),
            ("div 18446744073709551615 1 0", u64::MAX),
            ("mod 18446744073709551615 18446744073709551615 0", 0),
            ("div 0 2 0", 0),
            ("quot 1 7 0", 0),
            ("rem 12 4 0", 4),
            ("rem 1 18446744073709551615 0", 1),
            ("dot 32768 32768 0", 1073741824),
            ("spin 1 1 0", 1),
            ("mulq 1 1 0", u64::MAX),
            ("crt 1 3 0", 55),
            ("tick 55 34 0", 8),
        ] {
            let graph = crate::program(source).unwrap();
            let goals = crate::goals(&format!("{source} {out}")).unwrap();
            let t = Target::new(&graph, &goals).unwrap();
            let names = views(&t.names);
            let bodies = views(&t.bodies);
            let rows = views(&t.rows);
            let spec = Expected {
                source: Cursor(t.text.as_bytes()),
                names: &names,
                bodies: &bodies,
                rows: &rows,
                graph: &graph,
                goals: &goals,
                aux: &t.aux,
                hyp: Cursor(t.hyp.as_bytes()),
            };
            assert_eq!(
                spec.check_source(&name_order(spec.names)),
                Ok(()),
                "{source}"
            );
            let last = t.aux.len() - 1;
            let mut truncated = rows.clone();
            truncated.remove(last);
            let mut lines: Vec<_> = t.text.lines().collect();
            lines.remove(lines.len() - 2);
            let edited = lines.join("\n") + "\n";
            let mut bad = spec;
            bad.source = Cursor(edited.as_bytes());
            bad.aux = &t.aux[..last];
            bad.rows = &truncated;
            if bad.check_source(&name_order(bad.names)) != Err(MATCH) {
                accepted.push(source);
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
    }

    #[test]
    fn result_definitions_must_project_the_selected_step() {
        let mut accepted = vec![];
        for (source, out) in [
            ("div 17 5 0", 3),
            ("mod 17 5 0", 2),
            ("quot 17 5 0", 3),
            ("rem 17 5 0", 2),
            ("times 3 3 0", 9),
            ("dot 32768 32768 0", 1073741824),
            ("spin 1 1 0", 1),
            ("mulq 1 1 0", u64::MAX),
            ("crt 1 3 0", 55),
            ("tick 55 34 0", 8),
        ] {
            let graph = crate::program(source).unwrap();
            let goals = crate::goals(&format!("{source} {out}")).unwrap();
            let t = Target::new(&graph, &goals).unwrap();
            let names = views(&t.names);
            let mut bodies = views(&t.bodies);
            let rows = views(&t.rows);
            let mut st = State {
                arena: vec![
                    App {
                        id: 0,
                        args: vec![],
                    },
                    App {
                        id: 1,
                        args: vec![],
                    },
                    App {
                        id: 2,
                        args: vec![0; 64],
                    },
                ],
                stack: vec![],
                heap: vec![],
                hyp: Some(2),
            };
            for w in 0..64 {
                let id = t
                    .names
                    .iter()
                    .position(|s| s == &format!("r0w{w}"))
                    .unwrap();
                let bit = ((out >> w) & 1) as usize;
                st.arena.push(App {
                    id,
                    args: vec![bit, 1 - bit],
                });
            }
            let last = st.arena[66].id - 3;
            st.arena.push(App {
                id: 2,
                args: (3..67).collect(),
            });
            let check = |table: &[Cursor]| {
                let spec = Expected {
                    source: Cursor(t.text.as_bytes()),
                    names: &names,
                    bodies: table,
                    rows: &rows,
                    graph: &graph,
                    goals: &goals,
                    aux: &t.aux,
                    hyp: Cursor(t.hyp.as_bytes()),
                };
                spec.compare(names.len() + t.aux.len(), true, &st, 67, 0, &mut [0; 128])
            };
            assert_eq!(check(&bodies), Ok(()), "{source}");
            // Both operations have the same low digit, independent of the flag.
            let replacement = t.bodies[last]
                .replace("add", "tmp")
                .replace("sub", "add")
                .replace("tmp", "sub");
            assert_ne!(replacement, t.bodies[last]);
            bodies[last] = Cursor(replacement.as_bytes());
            if check(&bodies) != Err(MATCH) {
                accepted.push(source);
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
    }

    #[test]
    fn actual_arithmetic_columns_are_bound_even_when_the_replacement_reduces_to_ok() {
        let graph = crate::program("times 0 0 0").unwrap();
        let goals = crate::goals("times 0 0 0 0").unwrap();
        let target = Target::new(&graph, &goals).unwrap();
        let names = views(&target.names);
        let bodies = views(&target.bodies);
        let mut st = State {
            arena: vec![
                App {
                    id: 0,
                    args: vec![],
                },
                App {
                    id: 1,
                    args: vec![],
                },
                App {
                    id: 113,
                    args: vec![0, 1, 1, 1],
                },
                App {
                    id: 119,
                    args: vec![1, 0, 1, 1],
                },
                App {
                    id: 2,
                    args: vec![0; 64],
                },
                App {
                    id: 2,
                    args: vec![2; 64],
                },
            ],
            heap: vec![],
            stack: vec![],
            hyp: Some(4),
        };
        let compare = |st: &State, text: &str| {
            let spec = Expected {
                source: Cursor(&[]),
                names: &names,
                bodies: &bodies,
                rows: &[Cursor(text.as_bytes())],
                graph: &graph,
                goals: &goals,
                aux: &target.aux,
                hyp: Cursor(target.hyp.as_bytes()),
            };
            spec.compare(names.len(), true, st, 5, 0, &mut [0; 128])
        };
        assert_eq!(compare(&st, &target.rows[0]), Ok(()));
        let mut projections = vec![0; 129];
        projections[119] = 1;
        let mut altered = target.rows[0].clone();
        let last = altered.rfind("add000 ok bad").unwrap();
        altered.replace_range(last..last + "add000 ok bad".len(), "add110 bad ok");
        st.arena[5].args[63] = 3;
        assert!(conversion::close_board(&st.arena, &projections, 5, &mut 512).is_ok());
        assert_eq!(compare(&st, &altered), Err(MATCH));
    }

    #[test]
    fn generated_terms_follow_references_and_result_columns() {
        let graph = crate::program("meet 0 0 0\nmeet 0 $0 0\nmeet 0 0 0").unwrap();
        let goals = crate::goals("meet 0 0 0 0\nmeet 0 0 0 0\nmeet 0 0 0 0").unwrap();
        let make = || Target::new(&graph, &goals).unwrap();
        let check = |t: &Target| {
            let names = views(&t.names);
            Expected {
                source: Cursor(t.text.as_bytes()),
                names: &names,
                bodies: &views(&t.bodies),
                rows: &views(&t.rows),
                graph: &graph,
                goals: &goals,
                aux: &t.aux,
                hyp: Cursor(t.hyp.as_bytes()),
            }
            .check_source(&name_order(&names))
        };
        let mut t = make();
        assert_eq!(check(&t), Ok(()));
        assert_eq!(t.names.len(), 129 + 2 * 64);
        // Keep the views and source in agreement on every mutation.
        let mut lines = t.text.lines().collect::<Vec<_>>();
        lines.swap(131, 132);
        t.text = lines.join("\n") + "\n";
        t.names.swap(129, 130);
        t.bodies.swap(126, 127);
        assert_eq!(check(&t), Err(MATCH));
        let mut t = make();
        let last = t
            .text
            .lines()
            .find(|s| s.starts_with("def r1w63 "))
            .unwrap();
        t.text = t.text.replace(&format!("{last}\n"), "");
        t.names.pop();
        t.bodies.pop();
        assert_eq!(check(&t), Err(MATCH));
        for (i, from, to) in [(0, "r0w63", "meet00"), (2, "meet00", "r0w0")] {
            let mut t = make();
            let old = t.rows[i].clone();
            t.rows[i] = old.replacen(from, to, 1);
            assert_ne!(old, t.rows[i]);
            t.text = t
                .text
                .replace(&old[2..old.len() - 2], &t.rows[i][2..t.rows[i].len() - 2]);
            assert_eq!(check(&t), Err(MATCH));
        }
    }

    #[test]
    fn source_signatures_and_auxiliary_names_use_the_original_graph() {
        let graph = crate::program("times 18446744073709551615 3 0\ndiv 1 $0 0").unwrap();
        let goals = crate::goals(
            "times 18446744073709551615 3 0 18446744073709551613\ndiv 1 18446744073709551613 0 0",
        )
        .unwrap();
        let target = Target::new(&graph, &goals).unwrap();
        let names = views(&target.names);
        let bodies = views(&target.bodies);
        let rows = views(&target.rows);
        let spec = Expected {
            source: Cursor(target.text.as_bytes()),
            names: &names,
            bodies: &bodies,
            rows: &rows,
            graph: &graph,
            goals: &goals,
            aux: &target.aux,
            hyp: Cursor(target.hyp.as_bytes()),
        };
        assert_eq!(spec.check_source(&name_order(spec.names)), Ok(()));
        let ids = name_order(&names);
        let mut changed = Vec::new();
        for (id, replacement) in [
            (3, "below"),
            (4, "above"),
            (5, "copy00"),
            (25, "t0"),
            (128, "other111"),
        ] {
            let from = &target.names[id];
            let text =
                target
                    .text
                    .replacen(&format!("def {from} "), &format!("def {replacement} "), 1);
            assert_ne!(text, target.text);
            let mut revised = names.clone();
            revised[id] = Cursor(replacement.as_bytes());
            let mut bad = spec;
            bad.source = Cursor(text.as_bytes());
            bad.names = &revised;
            if bad.check_source(&name_order(&revised)) != Err(MATCH) {
                changed.push(from);
            }
        }
        for (id, from, to, body) in [
            (
                5,
                "def meet00 (f t: bit): bit = $ low f t $;",
                "def meet00 (f t: bit): bit = $ high f t $;",
                "( high f t )",
            ),
            (25, "bit = $ b0 $;", "bit = $ b1 $;", "b1"),
            (
                128,
                "$ sum111 ( borrow111 b0 b1 ) ( borrow111 b2 b3 ) $;",
                "$ sum111 ( borrow110 b0 b1 ) ( borrow111 b2 b3 ) $;",
                "( sum111 ( borrow110 b0 b1 ) ( borrow111 b2 b3 ) )",
            ),
        ] {
            let text = target.text.replacen(from, to, 1);
            assert_ne!(text, target.text);
            let mut revised = bodies.clone();
            revised[id - 3] = Cursor(body.as_bytes());
            let mut bad = spec;
            bad.source = Cursor(text.as_bytes());
            bad.bodies = &revised;
            if bad.check_source(&ids) != Err(MATCH) {
                changed.push(&target.names[id]);
            }
        }
        assert!(changed.is_empty(), "{changed:?}");
        // Same byte prefix, but the final fixed body claims an extra declaration.
        let end = target.bodies[125].strip_suffix(" )").unwrap();
        let swallowed = format!("{end} $;\ndef more (f t: bit): bit = $ low f t )");
        let mut revised = bodies.clone();
        revised[125] = Cursor(swallowed.as_bytes());
        let mut text = target.text.clone();
        text.insert_str(
            omega64mm0_core::text::SELECTORS.len(),
            "def more (f t: bit): bit = $ low f t $;\n",
        );
        let mut bad = spec;
        bad.source = Cursor(text.as_bytes());
        bad.bodies = &revised;
        assert_eq!(bad.check_source(&ids), Err(MATCH), "crossed fixed boundary");
        let n = ids.len();
        assert_eq!(spec.check_source(&ids[..n - 1]), Err(MATCH));
        let mut forged = ids.clone();
        forged.push(ids[0]);
        assert_eq!(spec.check_source(&forged), Err(MATCH));
        for (position, replacement) in [
            (0, ids[1]),
            (n - 1, ids[n - 2]),
            (n / 2, n),
            (0, usize::MAX),
        ] {
            let mut forged = ids.clone();
            forged[position] = replacement;
            assert_eq!(spec.check_source(&forged), Err(MATCH));
        }
        let mut descending = ids.clone();
        descending.swap(n - 1, n - 2);
        assert_eq!(spec.check_source(&descending), Err(MATCH));
        let mut mismatches = Vec::new();
        for (from, to) in [
            ("provable sort prop;", "sort prop;"),
            ("sort bit;", "sort bit;\naxiom injected: $ ok $;"),
            ("term ok: bit;", "term alt: bit;"),
            ("term bad: bit;", "term none: bit;"),
            ("term board", "term box"),
            ("(b0 b1 b2 ", "(b1 b0 b2 "),
            ("b62 b63: bit): prop;", "b62: bit): prop;"),
            ("b63: bit): prop;", "b63: bit): bit;"),
        ] {
            let altered = target.text.replacen(from, to, 1);
            assert_ne!(altered, target.text);
            let mut bad = spec;
            bad.source = Cursor(altered.as_bytes());
            if bad.check_source(&name_order(bad.names)) != Err(MATCH) {
                mismatches.push(from);
            }
        }
        for (k, name) in ["bad", "ok", "box"].iter().enumerate() {
            let mut altered = names.clone();
            altered[k] = Cursor(name.as_bytes());
            let mut bad = spec;
            bad.names = &altered;
            if bad.check_source(&name_order(bad.names)) != Err(MATCH) {
                mismatches.push(*name);
            }
        }
        for alias in [
            "ok", "bad", "board", "bit", "prop", "f", "t", "b0", "b63", "low x", "a\naxiom", "",
            "_", "\u{03bb}", "0gate", "low;",
        ] {
            let altered = target
                .text
                .replacen("def low ", &format!("def {alias} "), 1);
            assert_ne!(altered, target.text);
            let mut revised = names.clone();
            revised[3] = Cursor(alias.as_bytes());
            let mut bad = spec;
            bad.source = Cursor(altered.as_bytes());
            bad.names = &revised;
            if bad.check_source(&name_order(bad.names)) != Err(MATCH) {
                mismatches.push(alias);
            }
        }
        let premise = &target.hyp[2..target.hyp.len() - 2];
        for (case, other) in [
            ("wrong first", premise.replacen("ok", "bad", 1)),
            ("wrong middle", format!("board{} bad{}", " ok".repeat(32), " ok".repeat(31))),
            ("computed ok", premise.replacen("ok", "( low ok bad )", 1)),
            ("wrong last", format!("board{} bad", " ok".repeat(63))),
            ("short", format!("board{}", " ok".repeat(63))),
            ("long", format!("board{}", " ok".repeat(65))),
        ] {
            let altered = target.text.replace(premise, &other);
            let hyp = format!("( {other} )");
            let mut bad = spec;
            bad.source = Cursor(altered.as_bytes());
            bad.hyp = Cursor(hyp.as_bytes());
            if bad.check_source(&name_order(bad.names)) != Err(MATCH) {
                mismatches.push(case);
            }
        }
        assert!(mismatches.is_empty(), "{mismatches:?}");
        let mut duplicates = Vec::new();
        for (idx, other) in [
            (4, 3),
            (25, 5),
            (names.len() - 1, 4),
            (names.len() - 1, names.len() - 2),
        ] {
            let mut revised = names.clone();
            revised[idx] = names[other];
            let from = &target.names[idx];
            let to = &target.names[other];
            let altered = target
                .text
                .replacen(&format!("def {from} "), &format!("def {to} "), 1);
            assert_ne!(altered, target.text);
            let mut bad = spec;
            bad.names = &revised;
            bad.source = Cursor(altered.as_bytes());
            if bad.check_source(&name_order(bad.names)) != Err(MATCH) {
                duplicates.push((from, to));
            }
        }
        assert!(duplicates.is_empty(), "{duplicates:?}");
        for (from, to) in [
            ("_b7 b8 _b9", "b7 _b8 _b9"),
            ("b0 b1 b2 b3:", "b0 b2 b1 b3:"),
            ("calc0n0add", "calc0n0sub"),
            ("calc1n0sub", "calc1n1sub"),
            (
                "y18446744073709551614v18446744073709551613",
                "y18446744073709551614v0",
            ),
            ("x1y18446744073709551613v4", "x1y18446744073709551613v3"),
            ("link1s1r0", "link1s0r0"),
            ("link1s1r0", "link1s1r1"),
            ("row1op", "row0op"),
        ] {
            let changed = target.text.replacen(from, to, 1);
            assert!(changed != target.text, "{from}");
            let mut bad = spec;
            bad.source = Cursor(changed.as_bytes());
            assert_eq!(
                bad.check_source(&name_order(bad.names)),
                Err(MATCH),
                "{from}"
            );
        }
        let mut changed = graph.clone();
        let mut bad = spec;
        changed[1].refs = 0;
        bad.graph = &changed;
        assert_eq!(bad.check_source(&name_order(bad.names)), Err(MATCH));
        let mut bad = spec;
        bad.aux = &target.aux[1..];
        assert_eq!(bad.check_source(&name_order(bad.names)), Err(MATCH));
        let mut accepted = vec![];
        // Both top bits of the preceding result are set. The row and bit
        // still have to match, even if the two applications select the same leaf.
        let mut st = State {
            arena: vec![
                App {
                    id: 0,
                    args: vec![],
                },
                App {
                    id: 1,
                    args: vec![],
                },
                App {
                    id: 2,
                    args: vec![0; 64],
                },
            ],
            stack: vec![],
            heap: vec![],
            hyp: Some(2),
        };
        for w in 0..64 {
            let id = target
                .names
                .iter()
                .position(|s| s == &format!("r0w{w}"))
                .unwrap();
            let bit = ((goals[0].out >> w) & 1) as usize;
            st.arena.push(App {
                id,
                args: vec![bit, 1 - bit],
            });
        }
        let root = st.arena.len();
        st.arena.push(App {
            id: 2,
            args: (3..root).collect(),
        });
        let id = names.len() + 2;
        assert_eq!(spec.compare(id, true, &st, root, 0, &mut [0; 128]), Ok(()));
        let changed = target.rows[2].replace("r0w63", "r0w62");
        let mut changed_rows = rows.clone();
        changed_rows[2] = Cursor(changed.as_bytes());
        let mut bad = spec;
        bad.rows = &changed_rows;
        st.arena[root].args[63] = 65;
        assert_eq!(
            bad.compare(id, true, &st, root, 0, &mut [0; 128]),
            Err(MATCH)
        );
        for (a, b) in [
            (0, None),
            (1, None),
            (2, None),
            (0, Some(1)),
            (2, Some(3)),
            (5, None),
        ] {
            let mut lines: Vec<_> = target.text.lines().collect();
            let first = lines
                .iter()
                .position(|s| s.starts_with("theorem "))
                .unwrap();
            let mut aux = target.aux.clone();
            let mut ordered = rows.clone();
            if let Some(b) = b {
                lines.swap(first + a, first + b);
                aux.swap(a, b);
                ordered.swap(a, b);
            } else {
                lines.remove(first + a);
                aux.remove(a);
                ordered.remove(a);
            }
            let edited = lines.join("\n") + "\n";
            let mut bad = spec;
            bad.source = Cursor(edited.as_bytes());
            bad.rows = &ordered;
            bad.aux = &aux;
            if bad.check_source(&name_order(bad.names)).is_ok() {
                accepted.push((a, b));
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
    }

    #[test]
    fn file_requires_an_actual_theorem() {
        let target = Target {
            names: vec![],
            bodies: vec![],
            rows: vec![],
            aux: vec![],
            hyp: String::new(),
            text: String::new(),
        };
        let mut b = b"MM0B\x01\x02\0\0".to_vec();
        for word in [0u32, 0, 48, 48, 48, 0, 0, 0, 4, 0] {
            b.extend(word.to_le_bytes());
        }
        b.extend([0x44, 2, 0x44, 2, 0, 0, 0, 0, 0]);
        assert!(verify(&target, &[], &[], &b).is_err());
    }

    fn check_request_inputs(spec: &[u8], proof: &[u8]) {
        use omega64mm0_core::{
            file::{verify_rendered, verify_request, Reject},
            input,
        };
        let src = b"meet 0 0 0";
        let goal = b"meet 0 0 0 0";
        let mut work = vec![0; CAP];
        let mut check = |p: &[u8], g: &[u8], s: &[u8], b: &[u8]| {
            verify_request::<Target>(p, g, s, b, &mut work)
        };
        assert_eq!(check(src, goal, spec, proof).unwrap(), (1, 1));
        assert_eq!(
            check(b"# same node\nmeet 0x0 00 0", goal, spec, proof).unwrap(),
            (1, 1)
        );
        assert!(matches!(
            check(b"meet $ 0 0", goal, spec, proof),
            Err(Reject::Source(input::Error::Syntax(1)))
        ));
        assert!(matches!(
            check(src, b"meet 0 0 0", spec, proof),
            Err(Reject::Goal(input::Error::Syntax(1)))
        ));
        assert!(matches!(
            check(b"meet 1 0 0", goal, spec, proof),
            Err(Reject::Render(_))
        ));
        assert!(matches!(
            check(src, b"meet 0 0 0 1", spec, proof),
            Err(Reject::Check("selector MM0 mismatch"))
        ));
        assert!(matches!(
            check(src, goal, &spec[1..], proof),
            Err(Reject::Check("selector MM0 mismatch"))
        ));
        let mut changed = spec.to_vec();
        changed[0] ^= 1;
        assert!(matches!(
            check(src, goal, &changed, proof),
            Err(Reject::Check("selector MM0 mismatch"))
        ));
        assert!(matches!(
            check(src, goal, spec, &proof[..proof.len() - 1]),
            Err(Reject::Check(_))
        ));
        // Even with the complete matching specification, tables and proof
        // for meet(0,0), the renderer cannot change the decoded meet(1,0).
        let original =
            Target::new(&input::program(src).unwrap(), &input::goals(goal).unwrap()).unwrap();
        let graph = input::program(b"meet 1 0 0").unwrap();
        let goals = input::goals(b"meet 1 0 0 0").unwrap();
        assert_eq!(
            verify_rendered(&graph, &goals, spec, proof, &original, &mut work),
            Err(MATCH)
        );
    }

    // Extend the six-term fixture with the rest of the fixed declarations.
    // Each body is encoded once in prefix order and once in stack order.
    fn complete_meet(target: &Target, short: &[u8]) -> (Vec<u8>, usize, usize, usize) {
        fn cmd(dst: &mut Vec<u8>, op: u8, n: u8) {
            if n == 0 {
                dst.push(op);
            } else {
                dst.extend([op + 64, n]);
            }
        }
        fn expression<'a>(
            t: &Target,
            it: &mut impl Iterator<Item = &'a str>,
            prefix: &mut Vec<u8>,
            stack: &mut Vec<u8>,
        ) {
            let token = it.next().unwrap();
            if token == "(" {
                let name = it.next().unwrap();
                let id = t.names.iter().position(|s| s == name).unwrap() as u8;
                cmd(prefix, 0x30, id);
                expression(t, it, prefix, stack);
                expression(t, it, prefix, stack);
                assert_eq!(it.next(), Some(")"));
                cmd(stack, 0x10, id);
            } else {
                let idx = match token {
                    "f" => 0,
                    "t" => 1,
                    _ => token.strip_prefix('b').unwrap().parse().unwrap(),
                };
                cmd(prefix, 0x32, idx);
                cmd(stack, 0x12, idx);
            }
        }
        let mut b = short[..96].to_vec();
        let mut proofs = short[938..965].to_vec();
        let nt = target.names.len();
        b[8..12].copy_from_slice(&(nt as u32).to_le_bytes());
        for at in (52..96).step_by(8) {
            let offset = u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
            b[at..at + 4].copy_from_slice(&(offset + (nt as u32 - 6) * 8).to_le_bytes());
        }
        b.resize(48 + 8 * nt, 0);
        b.extend(&short[96..728]);
        for id in 6..nt {
            let n = match id {
                25..=88 => 64,
                113..=128 => 4,
                _ => 2,
            };
            let at = 48 + 8 * id;
            let off = b.len() as u32;
            b[at] = n as u8;
            b[at + 2] = 129;
            b[at + 4..at + 8].copy_from_slice(&off.to_le_bytes());
            b.extend((1u64 << 56).to_le_bytes().repeat(n + 1));
            let mut tokens = target.bodies[id - 3].split_ascii_whitespace();
            let mut stack = Vec::new();
            expression(target, &mut tokens, &mut b, &mut stack);
            assert_eq!(tokens.next(), None);
            b.push(0);
            b.resize(b.len().next_multiple_of(8), 0);
            proofs.extend([0x45, (stack.len() + 3) as u8]);
            proofs.extend(stack);
            proofs.push(0);
        }
        let theorem = b.len();
        b[20..24].copy_from_slice(&(theorem as u32).to_le_bytes());
        b.extend(0u32.to_le_bytes());
        b.extend((theorem as u32 + 8).to_le_bytes());
        b.extend(&short[736..938]);
        let proof = b.len();
        b[24..28].copy_from_slice(&(proof as u32).to_le_bytes());
        b.extend(proofs);
        let statement = b.len();
        b.extend(&short[965..]);
        (b, theorem, proof, statement)
    }

    #[test]
    fn packed_directories_are_bound_to_ordered_definitions_and_proofs() {
        let graph = [omega64mm0_core::Node {
            op: 21,
            refs: 0,
            x: 0,
            y: 0,
            z: 0,
        }];
        let goals = crate::goals("meet 0 0 0 0").unwrap();
        let verify = |target: &Target, bytes: &[u8]| super::verify(target, &graph, &goals, bytes);
        let board = format!("( board{} )", " ok".repeat(64));
        let mut target = Target {
            names: ["ok", "bad", "board", "low"].map(String::from).to_vec(),
            bodies: vec!["f".into()],
            rows: vec![board.clone()],
            aux: vec![],
            text: {
                let preamble = include_str!("../../../spec/selectors.mm0")
                    .split_once("def low")
                    .unwrap()
                    .0;
                let term = &board[2..board.len() - 2];
                format!("{preamble}def low (f _t: bit): bit = $ f $;\ntheorem row0op21ref0x0y0z0: $ {term} $ > $ {term} $;\n")
            },
            hyp: board,
        };
        let mut b = b"MM0B\x01\x02\0\0".to_vec();
        for word in [4u32, 1, 48, 648, 725, 0, 0, 0, 4, 0] {
            b.extend(word.to_le_bytes());
        }
        for (arity, res, off) in [(0u16, 1u16, 80u32), (0, 1, 88), (64, 0, 96), (2, 129, 616)] {
            b.extend(arity.to_le_bytes());
            b.extend(res.to_le_bytes());
            b.extend(off.to_le_bytes());
        }
        for _ in 0..66 {
            b.extend((1u64 << 56).to_le_bytes());
        }
        b.extend([0; 8]);
        for _ in 0..3 {
            b.extend((1u64 << 56).to_le_bytes());
        }
        b.extend([0x32, 0, 0, 0, 0, 0, 0, 0]);
        b.extend(0u32.to_le_bytes());
        b.extend(656u32.to_le_bytes());
        b.extend([0x71, 2]);
        b.extend([0x30; 64]);
        b.extend([0x36, 0x32, 0]);
        b.extend([
            0x44, 2, 0x44, 2, 0x45, 2, 0x45, 2, 0x45, 2, 0x45, 4, 0x12, 0,
        ]);
        b.extend([0x46, 72, 0x11]);
        b.extend([0x12; 63]);
        b.extend([0x50, 2, 0x16, 0x52, 1, 0, 0, 0, 0, 0, 0]);
        // Reflexivity on the board hypothesis cannot certify meet.
        assert_eq!(verify(&target, &b), Err(MATCH));
        let reflexive = b;

        // The stripped declaration and conversion for 64 meet00 applications.
        target
            .names
            .extend(["high".to_owned(), "meet00".to_owned()]);
        target
            .bodies
            .extend(["t".to_owned(), "( low f t )".to_owned()]);
        target.rows[0] = format!("( board{} )", " ( meet00 ok bad )".repeat(64));
        let fixed = include_str!("../../../spec/selectors.mm0")
            .split_once("def meet01")
            .unwrap()
            .0;
        let hyp = &target.hyp[2..target.hyp.len() - 2];
        let row = &target.rows[0][2..target.rows[0].len() - 2];
        target.text = format!("{fixed}theorem row0op21ref0x0y0z0: $ {hyp} $ > $ {row} $;\n");
        let mut b = b"MM0B\x01\x02\0\0".to_vec();
        for word in [6u32, 1, 48, 728, 938, 0, 0, 0, 4, 0] {
            b.extend(word.to_le_bytes());
        }
        for (arity, res, off) in [
            (0u16, 1u16, 96u32),
            (0, 1, 104),
            (64, 0, 112),
            (2, 129, 632),
            (2, 129, 664),
            (2, 129, 696),
        ] {
            b.extend(arity.to_le_bytes());
            b.extend(res.to_le_bytes());
            b.extend(off.to_le_bytes());
        }
        b.extend((1u64 << 56).to_le_bytes().repeat(66));
        b.extend([0; 8]);
        for code in [
            [0x32, 0, 0, 0, 0],
            [0x72, 1, 0, 0, 0],
            [0x70, 3, 0x32, 0x72, 1],
        ] {
            b.extend((1u64 << 56).to_le_bytes().repeat(3));
            b.extend(code);
            b.extend([0; 3]);
        }
        b.extend(0u32.to_le_bytes());
        b.extend(736u32.to_le_bytes());
        b.extend([0x70, 2, 0x71, 5, 0x31, 0x71, 1]);
        b.extend([0x32; 63]);
        b.extend([0x36, 0x70, 2]);
        b.extend([0x72, 1].repeat(64));
        b.push(0);
        b.extend([
            0x44, 2, 0x44, 2, 0x45, 2, 0x45, 2, 0x45, 2, 0x45, 4, 0x12, 0,
        ]);
        b.extend([0x45, 5, 0x52, 1, 0, 0x45, 8, 0x12, 0x52, 1, 0x50, 3, 0]);
        b.extend([0x86, 0x5b, 1, 0x11]);
        b.extend([0x12; 63]);
        b.extend([0x50, 2, 0x16, 0x12, 0x51, 1, 0x51, 5]);
        b.extend([0x52, 3].repeat(63));
        b.extend([
            0x51, 2, 0x52, 1, 0x17, 0x1a, 0x1c, 0x12, 0x52, 2, 0x51, 3, 0x1b, 0x1c, 0x12, 0x1b,
            0x18, 0x1e, 0x1e,
        ]);
        b.extend([0x52, 7].repeat(63));
        b.extend([0; 6]);
        // A well-formed six-term prefix is no longer a full selector proof.
        assert_eq!(verify(&target, &b), Err(MATCH));
        let mut target = Target::new(&graph, &goals).unwrap();
        assert_eq!(target.names.len(), 129);
        // Give the unused wire a matching MM0 definition and binary proof.
        let mut extra = Target::new(&graph, &goals).unwrap();
        extra.names.push("r0w0".into());
        extra.bodies.push("( low f t )".into());
        extra.text = extra.text.replacen(
            "theorem ",
            "def r0w0 (f t: bit): bit = $ low f t $;\ntheorem ",
            1,
        );
        assert_eq!(verify(&extra, &complete_meet(&extra, &b).0), Err(MATCH));
        let (mut b, theorem, proof, statement) = complete_meet(&target, &b);
        assert_eq!(verify(&target, &b), Ok(()));
        check_request_inputs(target.text.as_bytes(), &b);
        let source = target.text.clone();
        // Splice the same reflexive theorem after all 129 terms, so the
        // missing meet applications are tested independently of library size.
        let mut full = b[..theorem + 8].to_vec();
        full.extend(&reflexive[656..725]);
        let start = full.len() as u32;
        full[24..28].copy_from_slice(&start.to_le_bytes());
        full.extend(&b[proof..statement]);
        full.extend(&reflexive[739..]);
        let original = std::mem::replace(&mut target.rows[0], target.hyp.clone());
        target.text = source.replace(
            &original[2..original.len() - 2],
            &target.hyp[2..target.hyp.len() - 2],
        );
        assert_ne!(source, target.text);
        assert_eq!(verify(&target, &full), Err(MATCH));
        target.rows[0] = original;
        // Rename the unused high definition without altering the stripped proof.
        for alias in [
            "low",
            "meet00",
            "row0op21ref0x0y0z0",
            "link1s0r0",
            "calc0n0addx0y0v0",
            "above",
        ] {
            target.names[4] = alias.to_string();
            target.text = source.replace("def high ", &format!("def {alias} "));
            assert_eq!(verify(&target, &b), Err(MATCH), "{alias}");
        }
        target.names[4] = "high".into();
        target.text = source.clone();
        let mut accepted = vec![];
        for (from, to) in [
            ("f _t", "_t f"),
            ("f _t", "f t"),
            ("bit = $", "prop = $"),
            ("row0op", "row1op"),
            ("op21", "op25"),
            ("ref0", "ref1"),
            ("x0", "x00"),
            ("y0", "y18446744073709551616"),
            ("z0:", "z1:"),
        ] {
            target.text = source.replace(from, to);
            assert_ne!(source, target.text);
            if verify(&target, &b) != Err(MATCH) {
                accepted.push(to);
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
        for text in [
            source.replace("$ f $", "$ t $"),
            source.replace("def low", "def high"),
            source.replacen("board ok", "board bad", 1),
            source.replace(" > $ board ( meet00", " > $ board ( meet01"),
            format!("{source}theorem extra: $ ok $;\n"),
        ] {
            target.text = text;
            assert_eq!(verify(&target, &b), Err(MATCH));
        }
        target.text = source;
        // All term declarations are valid but no theorem is left.
        let mut empty = b[..theorem].to_vec();
        empty[12..16].copy_from_slice(&0u32.to_le_bytes());
        empty[24..28].copy_from_slice(&(theorem as u32).to_le_bytes());
        empty.extend_from_slice(&b[proof..statement]);
        empty.extend([0; 5]);
        let rows = std::mem::take(&mut target.rows);
        assert_eq!(verify(&target, &empty), Err("invalid MMB header"));
        target.rows = rows;
        // UTermSave for the hypothesis also proves this declaration.
        let mut saved = b.clone();
        saved[theorem + 79] = 0x71;
        assert_eq!(verify(&target, &saved), Ok(()));
        for i in 0..b.len() {
            let mut corrupt = b.clone();
            corrupt[i] ^= 0x80;
            assert!(verify(&target, &corrupt).is_err(), "byte {i}");
            assert!(verify(&target, &b[..i]).is_err(), "length {i}");
        }
        target.rows[0].insert(1, ' ');
        assert_eq!(verify(&target, &b), Err(MATCH));
        target.rows[0].remove(1);
        target.hyp = target.hyp.replacen("ok", "bad", 1);
        assert_eq!(verify(&target, &b), Err(MATCH));
        target.hyp = target.hyp.replacen("bad", "ok", 1);
        target.bodies[0] = "t".into();
        assert_eq!(verify(&target, &b), Err(MATCH));
        target.bodies[0] = "f".into();
        b.push(0);
        assert!(verify(&target, &b).is_err());
    }

    #[test]
    fn command_boundaries_and_failed_reads() {
        for (data, value) in [
            (&[0x12][..], 0usize),
            (&[0x52, 1], 1),
            (&[0x52, 255], 255),
            (&[0x92, 0, 1], 256),
            (&[0x92, 255, 255], 65535),
            (&[0xd2, 0, 0, 1, 0], 65536),
            (&[0xd2, 0x78, 0x56, 0x34, 0x12], 0x12345678),
            (&[0xd2, 255, 255, 255, 255], 0xffffffff),
        ] {
            let mut stream = data.to_vec();
            stream.push(0x16);
            let mut cur = Cursor(&stream);
            assert_eq!(cur.command(), Ok((0x12, value)));
            assert_eq!(cur.0, [0x16]);
            for n in 0..data.len() {
                let mut cur = Cursor(&data[..n]);
                assert_eq!(cur.command(), Err(BOUNDS));
                assert_eq!(cur.0, &data[..n]);
            }
        }
        for bytes in [&[0x52, 0][..], &[0x92, 255, 0], &[0xd2, 255, 255, 0, 0]] {
            let mut cur = Cursor(bytes);
            assert_eq!(cur.command(), Err(CODE));
            assert_eq!(cur.0, bytes);
        }
    }

    #[test]
    fn statement_length_includes_the_header() {
        for bytes in [&[0x46, 1][..], &[0x46, 4, 0], &[0xc6, 255, 255, 255, 255]] {
            let mut cur = Cursor(bytes);
            assert_eq!(cur.statement(6).err(), Some(BOUNDS));
            assert_eq!(cur.0, bytes);
        }
        let bytes = [0x46, 4, 0x16, 0, 0x45, 2];
        let mut cur = Cursor(&bytes);
        assert_eq!(cur.statement(5).err(), Some("unexpected MMB declaration"));
        assert_eq!(cur.0, bytes);
        assert_eq!(cur.statement(6).unwrap().0, [0x16, 0]);
        assert!(cur.statement(5).unwrap().0.is_empty());
        assert!(cur.0.is_empty());
    }

    #[test]
    fn identity_and_order_matter() {
        assert!(conversion::discharge(Need(2, 3), Equal(2, 3)));
        assert!(!conversion::discharge(Need(2, 3), Equal(3, 2)));
        assert!(!conversion::discharge(Need(2, 3), Need(2, 3)));
        assert_eq!(
            conversion::convert(Expr(1), Proof(0)),
            Some((Proof(1), Need(1, 0)))
        );
        assert_eq!(conversion::convert(Expr(1), Expr(0)), None);
        assert_eq!(conversion::finish(Proof(1), true, true, false), None);
        assert_eq!(conversion::finish(Need(1, 1), true, true, true), None);
        assert!(!conversion::congruent_head(3, 4, 2, 2));
        assert!(!conversion::congruent_head(3, 3, 1, 2));
    }

    #[test]
    fn projection_signature_and_variable() {
        for (term, width) in [
            (24, 2),
            (25, 64),
            (88, 64),
            (89, 2),
            (112, 2),
            (113, 4),
            (128, 4),
            (129, 2),
        ] {
            assert_eq!(conversion::arity(term, term), None);
            assert_eq!(conversion::arity(term, term + 1), Some(width));
        }
        let defs = [Cursor(&[]); 25];
        let mut st = State::default();
        let e = st
            .run(Cursor(&[0x52, 63, 0]), &defs, false, &mut 3, &mut [0; 80])
            .unwrap();
        assert!(st.matches(e, "b63", &[], true).is_ok());
        assert_eq!(st.matches(e, "b62", &[], true), Err(MATCH));
        assert_eq!(
            State::default().run(Cursor(&[0x52, 64, 0]), &defs, false, &mut 3, &mut [0; 80]),
            Err("MMB stale reference")
        );
    }

    #[test]
    fn prefix_text_must_match_order_and_every_byte() {
        let names = ["ok", "bad", "board", "low", "lower"].map(str::to_string);
        let mut st = State::default();
        st.begin(5, false).unwrap();
        st.stack.extend([Expr(0), Expr(1)]);
        st.apply(3, 5).unwrap();
        st.stack.extend([Expr(1), Expr(0)]);
        st.apply(4, 5).unwrap();
        st.apply(3, 5).unwrap();
        let valid = "( low ( low f t ) ( lower t f ) )";
        assert_eq!(st.matches(4, valid, &names, false), Ok(()));
        for changed in [
            valid.replace("lower", "low"),
            valid.replace("f t", "t f"),
            valid.replace("t f", "t  f"),
            valid.replace("f t", "f\tt"),
            format!("{valid} t"),
            format!("{valid} "),
            valid[..valid.len() - 2].into(),
        ] {
            assert_eq!(
                st.matches(4, &changed, &names, false),
                Err(MATCH),
                "{changed:?}"
            );
        }
    }

    #[test]
    fn normal_forms_are_independent_of_conversion_premises() {
        // A reflexive conversion can also start from a board of bad bits.
        // The fixed-hypothesis match and the ground check both reject it.
        let mut proof = vec![0x51, 1];
        proof.extend([0x12; 63]);
        proof.extend([0x50, 2, 0x16]);
        proof.extend([0x12; 64]);
        proof.extend([0x50, 2, 0x52, 1, 0x17, 0x1a]);
        proof.extend([0x18; 64]);
        proof.push(0);
        let mut st = State::default();
        let e = st
            .run(
                Cursor(&proof),
                &[Cursor(&[]); 3],
                true,
                &mut 1000,
                &mut [0; 80],
            )
            .unwrap();
        assert_eq!(
            conversion::close_board(&st.arena, &[VAR; 3], e, &mut 64),
            Err(ReductionError::BadBit(0))
        );
        let names = ["ok", "bad", "board"].map(str::to_string);
        let premise = format!("( board{} )", " ok".repeat(64));
        assert_eq!(
            st.matches(st.hyp.unwrap(), &premise, &names, false),
            Err(MATCH)
        );
    }

    #[test]
    fn declaration_order_and_ground_normalization() {
        use conversion::{close_board, declare, reduce};
        use ReductionError::*;
        let mut defs = [VAR; 6];
        let mut body = vec![
            App {
                id: VAR,
                args: vec![],
            },
            App {
                id: VAR,
                args: vec![],
            },
        ];
        let mut fuel = 4;
        assert_eq!(declare(&body, &mut defs[..4], 3, 2, 0, &mut fuel), Ok(()));
        body.push(App {
            id: 3,
            args: vec![1, 0],
        });
        assert_eq!(declare(&body, &mut defs[..5], 4, 2, 2, &mut fuel), Ok(()));
        assert_eq!(defs, [VAR, VAR, VAR, 0, 1, VAR]);
        assert_eq!(
            declare(&body, &mut defs[..5], 4, 2, 0, &mut fuel),
            Err(Invalid)
        );
        for (id, n) in [(4, 2), (6, 2), (5, 0), (5, 4)] {
            assert_eq!(declare(&body, &mut defs, id, n, 2, &mut fuel), Err(Invalid));
        }
        assert_eq!(declare(&body, &mut defs, 5, 2, 2, &mut fuel), Err(Limit));
        assert_eq!(defs, [VAR, VAR, VAR, 0, 1, VAR]);
        assert_eq!(reduce(&body, &defs, 0, 0, &mut 1), Err(Invalid));
        let mut a = vec![
            App {
                id: 0,
                args: vec![],
            },
            App {
                id: 1,
                args: vec![],
            },
            App {
                id: 4,
                args: vec![1, 0],
            },
            App {
                id: 2,
                args: vec![2; 64],
            },
        ];
        assert_eq!(close_board(&a, &defs, 3, &mut 128), Ok(()));
        assert_eq!(close_board(&a, &defs, 3, &mut 127), Err(Limit));
        for k in 0..64 {
            a[3].args[k] = 1;
            assert_eq!(close_board(&a, &defs, 3, &mut 128), Err(BadBit(k)));
            a[3].args[k] = 2;
        }
        for child in [2, 3, usize::MAX] {
            a[2].args[1] = child;
            assert_eq!(close_board(&a, &defs, 3, &mut 128), Err(Invalid));
        }
        a[3].args.pop();
        assert_eq!(close_board(&a, &defs, 3, &mut 128), Err(Invalid));
    }

    #[test]
    fn declarations_cannot_inherit_a_failed_heap() {
        let mut st = State::default();
        let defs = [Cursor(&[]); 3];
        let mut work = [0; 80];
        let mut fuel = 1000;
        // Store a proof for the hypothesis, then truncate the stream.
        let mut prefix = vec![0x11];
        prefix.extend([0x12; 63]);
        prefix.extend([0x50, 2, 0x16]);
        assert!(st
            .run(Cursor(&prefix), &defs, true, &mut fuel, &mut work)
            .is_err());
        let reference = Cursor(&[0x52, 1, 0]);
        assert!(st
            .run(reference, &defs, true, &mut fuel, &mut work)
            .is_err());
        assert_eq!(
            State::default().run(reference, &defs, true, &mut fuel, &mut work),
            Err("MMB stale reference")
        );
    }

    #[test]
    fn one_hypothesis_and_a_conversion() {
        // Allocate ok once. Both board applications use the same allocation.
        let defs = [Cursor(&[]); 3];
        let mut proof = vec![0x11];
        proof.extend([0x12; 63]);
        proof.extend([0x50, 2, 0x16]);
        proof.extend([0x12; 64]);
        proof.extend([0x50, 2, 0x52, 1, 0x17, 0x1a]);
        let first = proof.len();
        proof.extend([0x18; 64]);
        proof.push(0);
        let check =
            |p: &[u8]| State::default().run(Cursor(p), &defs, true, &mut 1000, &mut [0; 80]);
        assert_eq!(check(&proof), Ok(2));
        for n in 0..proof.len() {
            assert!(check(&proof[..n]).is_err())
        }
        for (i, op) in [
            (0, 0x10),
            (1, 0x20),
            (66, 0x18),
            (first, 0x19),
            (first, 0x20),
            (first + 63, 0),
        ] {
            let mut bad = proof.clone();
            assert_ne!(bad[i], op);
            bad[i] = op;
            assert!(check(&bad).is_err(), "{i} {op}");
        }
        let mut second = proof.clone();
        second.insert(first - 4, 0x16);
        assert_eq!(check(&second), Err(CODE));
        proof.push(0);
        assert!(check(&proof).is_err());
    }

    #[test]
    fn congruence_checks_child_zero_first() {
        let mut st = State::default();
        for t in [0, 1, 3, 1, 0, 3] {
            st.apply(t, 4).unwrap();
        }
        st.stack = vec![Proof(6), Need(2, 5)];
        let mut p = Cursor(&[0x1a, 0x19]);
        let mut fuel = 1;
        assert_eq!(
            st.step(
                &mut p,
                &[Cursor(&[]); 4],
                true,
                &mut fuel,
                &mut [],
                &Storage
            ),
            Ok(None)
        );
        assert_eq!(st.stack, [Proof(6), Need(1, 4), Need(0, 3)]);
        assert_eq!(p.0, [0x19]);
        assert_eq!(fuel, 0);
    }

    #[test]
    fn unfolding_requires_the_whole_definition() {
        let check = |body: &[u8]| {
            let mut st = State::default();
            for t in [0, 1, 3] {
                st.apply(t, 4).unwrap();
            }
            st.stack = vec![Need(2, 0), Expr(0)];
            let mut defs = [Cursor(&[]); 4];
            defs[3] = Cursor(body);
            st.step(
                &mut Cursor(&[0x1b]),
                &defs,
                true,
                &mut 4,
                &mut [0; 8],
                &Storage,
            )?;
            Ok::<_, &'static str>(st.stack)
        };
        assert_eq!(check(&[0x32, 0]), Ok(vec![Need(0, 0)]));
        assert_eq!(check(&[0x32, 0, 0]), Err(MATCH));
        assert_eq!(check(&[0x72, 1, 0]), Err(MATCH));
    }

    #[test]
    fn only_completed_conversions_can_be_reused() {
        let mut st = State::default();
        st.apply(0, 3).unwrap();
        st.stack = vec![Need(0, 0)];
        let step = |s: &mut State, op| {
            s.step(
                &mut Cursor(&[op]),
                &[Cursor(&[]); 3],
                true,
                &mut 1,
                &mut [],
                &Storage,
            )
        };
        assert_eq!(step(&mut st, 0x1f), Err(CODE));
        assert!(st.heap.is_empty());
        for op in [0x1c, 0x18, 0x1e] {
            assert_eq!(step(&mut st, op), Ok(None));
        }
        assert_eq!(st.heap, [Equal(0, 0)]);
        st.stack.push(Need(0, 0));
        assert_eq!(step(&mut st, 0x12), Ok(None));
        assert!(st.stack.is_empty());
        st.stack.push(Need(0, 1));
        assert_eq!(step(&mut st, 0x12), Err(MATCH));
    }

    #[test]
    fn application_commits_only_a_complete_ordered_suffix() {
        let mut st = State::default();
        st.apply(0, 3).unwrap();
        st.apply(1, 3).unwrap();
        let before = st.stack.clone();
        assert_eq!(st.apply(113, 114), Err("MMB stack underflow"));
        assert_eq!(st.stack, before);
        assert_eq!(st.arena.len(), 2);
        st.stack.insert(0, Need(0, 1));
        st.apply(3, 4).unwrap();
        assert_eq!(st.stack, [Need(0, 1), Expr(2)]);
        assert_eq!(st.arena[2].args, [0, 1]);
        st.stack.extend([Expr(0); 64]);
        st.apply(2, 3).unwrap();
        assert_eq!(st.arena[3].args, [0; 64]);
        let original = st.stack.clone();
        assert_eq!(st.apply(3, 4), Err("expected bit"));
        assert_eq!(st.stack, original);
        assert_eq!(st.arena.len(), 4);
    }

    #[test]
    fn unification_preserves_identity_and_closes_the_hypothesis() {
        let mut st = State::default();
        for t in [0, 0, 3] {
            st.apply(t, 4).unwrap();
        }
        // Children 0 and 1 are different allocations of the same constant.
        let check = |bytes: &[u8], h, fuel: &mut usize| {
            unify(&st.arena, Cursor(bytes), &[], 2, h, fuel, &mut [0; 8])
        };
        let valid = [0x70, 3, 0x31, 0x30, 0x36, 0x32, 0, 0xff];
        let mut fuel = 6;
        assert_eq!(check(&valid, Some(0), &mut fuel), Ok(7));
        assert_eq!(fuel, 0);
        assert_eq!(check(&valid, Some(0), &mut 5), Err(LIMIT));
        assert_eq!(check(&valid, Some(1), &mut 6), Err(MATCH));
        assert_eq!(check(&valid, None, &mut 6), Err(MATCH));
        assert_eq!(check(&[0x70, 3, 0x31, 0x32, 0], None, &mut 4), Err(MATCH));
        assert_eq!(check(&[0x70, 3, 0x30, 0x30, 0], Some(0), &mut 4), Err(CODE));
        for n in 0..7 {
            assert!(check(&valid[..n], Some(0), &mut 6).is_err());
        }
    }

    #[test]
    fn workspace_is_bounded_and_local_to_one_unifier() {
        let mut st = State::default();
        for t in [0, 1, 3] {
            st.apply(t, 4).unwrap();
        }
        let mut work = [usize::MAX; 3];
        let check = |bytes: &[u8], work: &mut [usize]| {
            unify(&st.arena, Cursor(bytes), &[], 2, None, &mut 4, work)
        };
        // Save the application, then match its children in order.
        let good = [0x71, 3, 0x30, 0x70, 1, 0];
        assert_eq!(check(&good, &mut work[..2]), Err(LIMIT));
        assert_eq!(check(&good, &mut work), Ok(good.len()));
        assert_eq!(work[0], 2);
        assert_eq!(check(&[0x32, 0], &mut work), Err(MATCH));
        assert_eq!(check(&[0x71, 3, 0x70, 1, 0x30, 0], &mut work), Err(MATCH));
        assert_eq!(check(&good, &mut work), Ok(good.len()));
    }

    #[test]
    fn declaration_binding_preserves_the_parameter_order() {
        let check = |params: &[usize], decl: &[u8], mut fuel| {
            let mut projections = [VAR; 4];
            let r = State::default().bind(
                Cursor(&[0x12, 0]),
                Cursor(decl),
                &[Cursor(&[]); 3],
                false,
                params,
                &mut projections,
                &mut fuel,
                &mut [0; 8],
                &Storage,
            );
            (r, projections[3])
        };
        assert_eq!(check(&[0, 1], &[0x32, 0, 0xff], 5), (Ok((0, 2)), 0));
        assert_eq!(check(&[1, 0], &[0x72, 1, 0], 5), (Err(CODE), VAR));
        assert_eq!(check(&[0, 1], &[0x72, 1, 0], 5), (Err(MATCH), VAR));
        assert_eq!(check(&[0, 1], &[0x32, 0], 4), (Err(LIMIT), VAR));
    }

    #[test]
    fn binding_checks_the_same_root_even_for_reflexive_proofs() {
        let check = |bad, params: &[usize], mut fuel| {
            let mut stmt = if bad { vec![0x51, 1] } else { vec![0x11] };
            stmt.extend([0x12; 63]);
            stmt.extend([0x50, 2, 0x16, 0x52, 1, 0]);
            // Save the conclusion and match the hypothesis by allocation.
            let mut decl = vec![0x71, 2];
            for _ in 0..64 {
                if bad {
                    decl.extend([0x70, 1]);
                } else {
                    decl.push(0x30);
                }
            }
            decl.extend([0x36, 0x32, 0]);
            State::default().bind(
                Cursor(&stmt),
                Cursor(&decl),
                &[Cursor(&[]); 3],
                true,
                params,
                &mut [VAR; 3],
                &mut fuel,
                &mut [0; 80],
                &Storage,
            )
        };
        // 68 proof commands, 68 unification commands and 64 leaf visits.
        assert_eq!(check(false, &[], 200), Ok((1, 69)));
        assert_eq!(check(false, &[], 199), Err(LIMIT));
        assert_eq!(check(false, &[0], 200), Err(CODE));
        assert_eq!(check(true, &[], 200), Err("MM0 normal form contains bad"));
    }

    #[test]
    fn budget_precedes_decoding_even_for_term_applications() {
        let check = |bytes: &[u8], mut fuel| {
            State::default().run(
                Cursor(bytes),
                &[Cursor(&[]); 3],
                false,
                &mut fuel,
                &mut [0; 80],
            )
        };
        // A tag promising an operand but missing its byte.
        assert_eq!(check(&[0x50], 0), Err(LIMIT));
        assert_eq!(check(&[0x50], 1), Err(BOUNDS));
        assert_eq!(check(&[0x12, 0x50], 1), Err(LIMIT));
        assert_eq!(check(&[0x12, 0x50], 2), Err(BOUNDS));
    }

    #[test]
    fn ordered_definitions_and_unification() {
        let defs = [Cursor(&[]); 3];
        let mut s = State::default();
        let low = Cursor(&[0x12, 0]);
        assert_eq!(s.run(low, &defs, false, &mut 0, &mut [0; 80]), Err(LIMIT));
        let mut s = State::default();
        let e = s.run(low, &defs, false, &mut 2, &mut [0; 80]).unwrap();
        assert_eq!(
            unify(
                &s.arena,
                Cursor(&[0x32, 0]),
                &[0, 1],
                e,
                None,
                &mut 2,
                &mut [0; 8]
            ),
            Ok(2)
        );
        assert_eq!(
            unify(
                &s.arena,
                Cursor(&[0x72, 1, 0]),
                &[0, 1],
                e,
                None,
                &mut 2,
                &mut [0; 8]
            ),
            Err(MATCH)
        );
        for p in [
            &[0x52, 2, 0][..],
            &[0x50, 3, 0],
            &[0x12, 0x16, 0],
            &[0x20, 0],
        ] {
            assert!(State::default()
                .run(Cursor(p), &defs, false, &mut 10, &mut [0; 80])
                .is_err());
        }
        assert!(Cursor(&[0x46, 1]).statement(6).is_err());
        assert!(Cursor(&[0xd0, 3, 0]).command().is_err());
    }
}
