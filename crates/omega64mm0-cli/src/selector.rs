//! Reconstruct a selector specification from caller-owned nodes and goals.
//! Only the orientation of the final comparison reads the proposed output.
use omega64mm0_core::conversion::{filter_terms, first_live, increment};
use omega64mm0_core::text::Aux;
use omega64mm0_core::{Goal, Node};
use std::fmt::Write;

pub(super) struct Target {
    pub names: Vec<String>,
    pub bodies: Vec<String>,
    pub rows: Vec<String>,
    pub aux: Vec<Aux>,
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

// Each step has its own board conversion, including the last carry.
// Only inputs select the trace. No candidate output is available here.
use omega64mm0_core::conversion::{word, Step};

#[derive(Default)]
struct Trace(Vec<Step>);

impl Trace {
    // verus-boundary 17dccde5a968addfb1cf8c1e56f0fe32d1dd016b5bd037331b569da02899543c Stores the core's complete arithmetic witness in the ordered trace. Vector allocation remains external.
    fn push(&mut self, a: u64, b: u64, sub: bool) -> usize {
        let index = self.0.len();
        self.0.push(word(a, b, sub));
        index
    }

    // verus-boundary 6dd4f708c5bef338af8e94c4a596fe3c9e0815d76c955e81a0e1c5a5c21ea32d Reconstructs the ordered trial, restore and quotient witnesses. The division proof for the native relation is separate.
    fn divide(&mut self, mut x: u64, y: u64) -> (usize, usize) {
        let mut q = 0;
        let top = y.leading_zeros().saturating_sub(x.leading_zeros());
        for k in (0..=top).rev() {
            let d = y << k;
            let trial = self.push(x, d, true);
            let restore = self.0[trial].overflow;
            let r = if restore {
                self.push(self.0[trial].value, d, false)
            } else {
                trial
            };
            x = self.0[r].value;
            let qi = self.push(q, if restore { 0 } else { 1u64 << k }, false);
            q = self.0[qi].value;
            if k == 0 {
                return (qi, r);
            }
        }
        unreachable!()
    }

    // Signed 16-bit multiplier bits have weights 1,...,2^14,-2^15.
    // verus-boundary 894180c38ccc7ca32bea89682c41b15662319c8a4fc82fd7339b7c43e4579e54 Reconstructs the ordered shifted terms of a word or signed lane product.
    fn product(&mut self, mut acc: u64, a: u64, b: u64, signed: bool, negative: bool) -> usize {
        let mut mask = if signed { b & 65535 } else { b };
        loop {
            let shift = mask.trailing_zeros();
            let term = if mask == 0 { 0 } else { a << shift };
            let j = self.push(acc, term, negative ^ (signed && shift == 15));
            acc = self.0[j].value;
            mask &= mask.wrapping_sub(1);
            if mask == 0 {
                return j;
            }
        }
    }

    // verus-boundary bc804844cc699f0092f8e6ef0ec0ce20a3901d0133842fb54ef835bbb7facdc0 Maps bound word inputs to arithmetic steps and the result step. Whole trace translation is outside the Verus core.
    fn compute(&mut self, n: Node, [x, y, z]: [u64; 3]) -> Option<usize> {
        if !matches!(n.op, 10 | 13 | 33) && (n.refs & 4 != 0 || z != 0) {
            return None;
        }
        let result = match n.op {
            23 => self.product(0, x, y, false, false),
            9 | 10 | 33 if z < 4 => {
                let mut acc = 0;
                let mut index = 0;
                for a in 0..4 {
                    let b = a ^ z;
                    let real =
                        |word: u64, lane: u64| (word >> ((3 - lane) * 16)) as i16 as i64 as u64;
                    let minus = a != 0 && b != 0 && (a == b || b == ((a + 1) % 3) + 1);
                    let conjugate = n.op != 33 && a != 0;
                    index = self.product(acc, real(x, a), real(y, b), true, minus ^ conjugate);
                    acc = self.0[index].value;
                }
                index
            }
            11 | 12 if x != 0 && y != 0 => {
                let m = self.push(x, 1, true);
                let (q, r) = self.divide(self.0[m].value, y);
                if n.op == 11 {
                    q
                } else {
                    self.push(self.0[r].value, 1, false)
                }
            }
            30 | 31 if y != 0 => {
                let (q, r) = self.divide(x, y);
                if n.op == 30 {
                    q
                } else {
                    r
                }
            }
            13 if x < 3 && y < 4 && z < 5 => {
                let a = self.product(0, x, 40, false, false);
                let b = self.product(self.0[a].value, y, 45, false, false);
                let c = self.product(self.0[b].value, z, 36, false, false);
                self.divide(self.0[c].value, 60).1
            }
            14 if y != 0 => {
                let (mut a, mut b, mut count) = (x, y, 0);
                loop {
                    let (_, r) = self.divide(a, b);
                    let j = self.push(count, 1, false);
                    count = self.0[j].value;
                    (a, b) = (b, self.0[r].value);
                    if b == 0 {
                        break j;
                    }
                }
            }
            _ => return None,
        };
        Some(result)
    }
}

impl Target {
    // verus-boundary be61b0c81fd846c09f0310f2bd659f38f0d36543be56681b5c64eb0f3c39cdd6 Serializes auxiliary labels and records the link or arithmetic inputs checked by the core. Trace selection is external.
    fn arithmetic(
        &mut self,
        i: usize,
        n: Node,
        values: [u64; 3],
        checks: &mut Vec<(Aux, String, String)>,
        used: &mut usize,
    ) -> Result<(), String> {
        for (slot, src) in [n.x, n.y, n.z].into_iter().enumerate() {
            if n.refs >> slot & 1 != 0 {
                let mut p = String::from("( board");
                for w in 0..64 {
                    let args = if values[slot] >> w & 1 == 0 {
                        "ok bad"
                    } else {
                        "bad ok"
                    };
                    write!(p, " ( r{src}w{w} {args} )").unwrap();
                }
                p.push_str(" )");
                *used += p.len();
                checks.push((Aux::Link(i, slot), format!("link{i}s{slot}r{src}"), p));
            }
        }
        if matches!(n.op, 7 | 8 | 15 | 28 | 29) {
            return Ok(());
        }
        let mut trace = Trace::default();
        let answer = trace
            .compute(n, values)
            .ok_or_else(|| format!("invalid arithmetic operands at row {i}"))?;
        for (j, s) in trace.0.iter().enumerate() {
            let mut p = String::from("( board");
            let flag = if s.sub { "sub" } else { "add" };
            for w in 0..64 {
                let (suffix, index) = s.position(w).ok_or("invalid arithmetic column")?;
                let bits = format!("{suffix:03b}");
                let mut options = ["bad"; 4];
                options[index] = "ok";
                write!(p, " ( {flag}{bits} {} )", options.join(" ")).unwrap();
                if j == answer {
                    self.gate(format!("r{i}w{w}"), format!("( {flag}{bits} f f t t )"));
                }
            }
            p.push_str(" )");
            *used += p.len();
            if *used + self.text.len() > MAX {
                return Err("resource limit: selector arithmetic".into());
            }
            checks.push((
                Aux::Calc(i, j, s.a, s.b, s.sub),
                format!("calc{i}n{j}{flag}x{}y{}v{}", s.a, s.b, s.value),
                p,
            ));
        }
        Ok(())
    }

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
    // verus-boundary 2c1eeafc0abd8fa8c7a0ba350515cdd0d47fefa3a1c78c3e4037d022858f58ea Rebuilds MM0 lane wiring from bound source nodes. The separate Verus check establishes the input domain only.
    fn lanes(&mut self, i: usize, g: &Goal) {
        let triple = |op: &str, x: &str, y: &str, c: &str| {
            choose(
                x,
                &table(&format!("{op}0"), y, c),
                &table(&format!("{op}1"), y, c),
            )
        };
        let input = |w| bit(g.x, w).to_owned();
        let mut miss = String::from("low");
        let mut values: Vec<_> = (0..64).map(input).collect();
        for lane in 0..6 {
            let mask = 511u64 << (10 * lane);
            let sub = g.z & mask != 0;
            let add = g.y & mask != 0;
            let mut borrow = String::from("low");
            let mut carry = String::from("low");
            for j in 0..9 {
                let w = 10 * lane + j;
                let x = input(w);
                let d = bit(g.z, w);
                if g.op == 7 {
                    let a = bit(g.y, w);
                    let diff = if sub {
                        self.gate(format!("d{i}w{w}"), triple("sum", &x, d, &borrow))
                    } else {
                        x.clone()
                    };
                    values[w] = if add {
                        self.gate(format!("s{i}w{w}"), triple("sum", &diff, a, &carry))
                    } else {
                        diff.clone()
                    };
                    if add && j < 8 {
                        carry = self.gate(format!("c{i}w{w}"), triple("carry", &diff, a, &carry));
                    }
                }
                if sub {
                    // When d and the incoming borrow agree, x cannot change the outgoing borrow.
                    let out = if d == "low" {
                        choose(
                            &borrow,
                            "( borrow000 f t )",
                            &choose(&x, "( borrow001 f t )", "( borrow101 f t )"),
                        )
                    } else {
                        choose(
                            &borrow,
                            &choose(&x, "( borrow010 f t )", "( borrow110 f t )"),
                            "( borrow111 f t )",
                        )
                    };
                    borrow = self.gate(format!("b{i}w{w}"), out);
                }
            }
            if sub {
                miss = self.gate(format!("m{i}l{lane}"), table("union", &miss, &borrow));
            }
        }
        for (w, next) in values.iter().enumerate() {
            let body = match g.op {
                8 if w == 0 => choose(&miss, "t", "f"),
                8 => choose("low", "f", "t"),
                _ if next == &input(w) => choose(next, "f", "t"),
                _ => choose(&miss, &choose(next, "f", "t"), &choose(&input(w), "f", "t")),
            };
            self.gate(format!("r{i}w{w}"), body);
        }
    }

    // verus-boundary 5df65add235ba403028313e5e72a1c28c84db7c59caf13601628cc0f676a918b Formats MM0 gates. The core verifies filter IDs for plane and No11. Text, table lookup and the other translations remain external.
    fn lower(&mut self, i: usize, node: Node, g: &Goal) -> Result<(), String> {
        let Node { op, refs, x, y, z } = node;
        let invalid = || format!("invalid selector operands at row {i}");
        if matches!(op, 7 | 8) {
            if !omega64mm0_core::valid_lane_inputs(g.x, g.y, g.z) {
                return Err(invalid());
            }
            self.lanes(i, g);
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
            || (op == 19 && (refs != 0 || x != 0 || y != 0))
            || (matches!(op, 28 | 29) && g.y >= 64)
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
                    let mut p = choose("high", "f", "t");
                    for id in filter_terms(op, g.x, g.y, w as u64).ok_or_else(invalid)? {
                        if id != 0 {
                            p = choose(&self.names[id as usize], "f", &p);
                        }
                    }
                    p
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
                        w.checked_sub(g.y as usize)
                    } else {
                        Some(w + g.y as usize)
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

    // verus-boundary c4b2c6e38dcc8bfa13225af5df5a7de9d4431767e86d73f61e4faa12bccbe454 Reconstructs the specification and ordered auxiliary inputs from bound rows. Full translation is external.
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
            aux: vec![],
            hyp: format!("( board{} )", " ok".repeat(64)),
            text: include_str!("../../../spec/selectors.mm0").into(),
        };
        for (idx, line) in target.text.lines().skip(7).enumerate() {
            if !(20..84).contains(&idx) {
                let signature = if idx >= 108 {
                    " (b0 b1 b2 b3: bit): bit = $ "
                } else {
                    " (f t: bit): bit = $ "
                };
                let (name, body) = line
                    .strip_prefix("def ")
                    .and_then(|s| s.strip_suffix(" $;"))
                    .and_then(|s| s.split_once(signature))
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
        if target.names.len() != 129 {
            return Err("incomplete MM0 tables".into());
        }
        let mut checks = Vec::new();
        let mut used = 0;
        // Only terminal literal pairs can omit the 64 intermediate names.
        let mut direct = vec![None; graph.len()];
        let mut referenced = vec![false; graph.len()];
        for n in graph {
            for (slot, src) in [n.x, n.y, n.z].into_iter().enumerate() {
                if n.refs >> slot & 1 != 0 {
                    *referenced
                        .get_mut(src as usize)
                        .ok_or("invalid selector edge")? = true;
                }
            }
        }
        for (i, &node) in graph.iter().enumerate() {
            if !omega64mm0_core::binds(goals, i, &node) {
                return Err(format!("selector graph mismatch at row {i}"));
            }
            let g = goals[i];
            if !referenced[i] && node.refs == 0 && node.z == 0 {
                direct[i] = match node.op {
                    21 | 25 => Some("meet"),
                    26 => Some("union"),
                    27 => Some("xor"),
                    _ => None,
                };
                if direct[i].is_some() {
                    continue;
                }
            }
            if matches!(node.op, 9..=14 | 23 | 30 | 31 | 33) {
                target.arithmetic(i, node, [g.x, g.y, g.z], &mut checks, &mut used)?;
            } else {
                if (matches!(node.op, 7 | 8 | 15) && node.refs != 0)
                    || (matches!(node.op, 28 | 29) && node.refs & 2 != 0)
                {
                    target.arithmetic(i, node, [g.x, g.y, g.z], &mut checks, &mut used)?;
                }
                target.lower(i, node, &g)?;
            }
        }
        for (aux, name, p) in checks {
            target.aux.push(aux);
            writeln!(
                target.text,
                "theorem {name}: $ {} $ > $ {} $;",
                &target.hyp[2..target.hyp.len() - 2],
                &p[2..p.len() - 2]
            )
            .unwrap();
            target.rows.push(p);
            if target.text.len() > MAX {
                return Err("resource limit: selector specification".into());
            }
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
                if let Some(table) = direct[i] {
                    write!(goal, " ( {table}{}{} {args} )", x >> w & 1, y >> w & 1).unwrap();
                } else {
                    write!(goal, " ( r{i}w{w} {args} )").unwrap();
                }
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
            ("plus 63 1 0\nshr 1 $0 0", "plus 63 1 0 64\nshr 1 64 0 0"),
            ("plus 1 1 0\nplane 1 $0 0", "plus 1 1 0 2\nplane 1 2 0 0"),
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
    fn arithmetic_steps_do_not_read_the_claim() {
        for (src, expected) in [
            ("times 9223372036854775808 2 0", 0u64),
            ("quot 64 8 0", 7u64),
            ("rem 64 8 0", 8u64),
            ("div 64 8 0", 8u64),
            ("mod 64 8 0", 0u64),
            ("crt 1 3 0", 55u64),
            ("tick 55 34 0", 8u64),
            ("dot 0x8000800080008000 0x8000800080008000 0", 4294967296u64),
            ("spin 1 1 0", 1u64),
            ("mulq 1 1 0", 18446744073709551615u64),
        ] {
            let p = program(src).unwrap();
            let mut g = [Goal {
                op: p[0].op,
                x: p[0].x,
                y: p[0].y,
                z: p[0].z,
                out: expected,
            }];
            let a = Target::new(&p, &g).unwrap();
            assert!(a.rows.len() > 1, "{src}");
            g[0].out ^= 1;
            let b = Target::new(&p, &g).unwrap();
            assert_eq!(a.bodies, b.bodies);
            assert_eq!(a.rows[..a.rows.len() - 1], b.rows[..b.rows.len() - 1]);
            assert_ne!(a.rows.last(), b.rows.last());
        }
        for src in [
            "dot 1 1 2",
            "spin 0 0 4",
            "mulq 0 0 4",
            "div 2 0 0",
            "quot 0 1 0",
            "rem 0 1 0",
            "mod 1 0 0",
            "crt 0 4 0",
            "crt 0 0 5",
            "crt 3 0 0",
            "tick 0 0 0",
            "times 0 0 1",
        ] {
            assert!(
                Target::new(&program(src).unwrap(), &goals(&format!("{src} 0")).unwrap()).is_err(),
                "{src}"
            );
        }
    }

    #[test]
    fn fixed_filters_select_the_expected_cells() {
        let t = Target::new(
            &program("no11 0 0 0").unwrap(),
            &goals("no11 0 0 0 7932808202039").unwrap(),
        )
        .unwrap();
        // Interpret the actual two-argument definitions. Each filter
        // complements a primitive by exchanging its two arguments.
        let mut keep = [false; 25];
        keep[0] = true;
        for (id, live) in keep.iter_mut().enumerate().skip(17) {
            let terms: Vec<_> = t.bodies[id - 3].split_ascii_whitespace().collect();
            let ["(", inner, "t", "f", ")"] = terms[..] else {
                panic!("expected complemented selector at {id}");
            };
            let primitive = t.names.iter().position(|name| name == inner).unwrap();
            *live = match t.bodies[primitive - 3].as_str() {
                "( low f t )" => true,
                "( high f t )" => false,
                _ => panic!("not a primitive selector"),
            };
            assert_eq!(*live, matches!(id, 17 | 20..=23));
        }
        let accepts = |ids: [u8; 6]| ids.iter().all(|&id| keep[id as usize]);
        for w in 0..64 {
            assert_eq!(
                accepts(filter_terms(19, 0, 0, w).unwrap()),
                w & (w >> 1) == 0
            );
            for x in 0..64 {
                for y in 0..64 {
                    assert_eq!(
                        filter_terms(15, x, y, w).map(accepts),
                        (y & !x == 0).then_some(w & x == y)
                    );
                }
            }
        }
        for (op, x, y, w) in [(19, 1, 0, 0), (15, 64, 0, 0), (15, 0, 0, 64), (16, 0, 0, 0)] {
            assert!(filter_terms(op, x, y, w).is_none());
        }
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
    fn terminal_table_and_linked_lane_obligations() {
        let p = program("meet 3 6 0\nstep $0 0 1\nhit $1 $0 $1\nxor 3 6 0").unwrap();
        let mut g = goals("meet 3 6 0 2\nstep 2 0 1 1\nhit 1 2 1 1\nxor 3 6 0 5").unwrap();
        let t = Target::new(&p, &g).unwrap();
        assert_eq!(t.rows.len(), 8);
        for (i, src) in [0, 1, 0, 1].iter().enumerate() {
            assert_eq!(t.rows[i], t.rows[4 + src]);
        }
        assert!(t.rows[7].starts_with("( board ( xor10 bad ok ) ( xor11 ok bad ) ( xor01 bad ok )"));
        g[3].out ^= 1;
        let wrong = Target::new(&p, &g).unwrap();
        assert_eq!(t.bodies, wrong.bodies);
        assert_ne!(t.rows[7], wrong.rows[7]);
        g[2].y = 0;
        assert!(Target::new(&p, &g).is_err());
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
