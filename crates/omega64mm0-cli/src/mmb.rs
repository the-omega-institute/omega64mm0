//! MM0B v1, stripped public selector profile. Each statement has a fresh heap.
//! Expression IDs are allocation identities, including in Ref and Refl.
use crate::selector::Target;

type Check<T> = Result<T, &'static str>;
use omega64mm0_core::reader::{Cursor, BOUNDS, CODE};
use omega64mm0_core::unify::{arguments, unify, CAP, LIMIT, MATCH};

use omega64mm0_core::conversion::{self, App, Entry, ReductionError, VAR};
use Entry::*;
#[derive(Default)]
struct State {
    arena: Vec<App>,
    stack: Vec<Entry>,
    heap: Vec<Entry>,
    hyp: Option<usize>,
}

impl State {
    // verus-boundary 0e5c411bc6b10b220aba4cb6d8abbfe8a32ae4f5417db8185dedc980bc68e169 Reads the current MMB instruction stack.
    fn pop(&mut self) -> Check<Entry> {
        self.stack.pop().ok_or("MMB stack underflow")
    }

    // verus-boundary cfaea88aeed1750fd15f8380a6361f96f2f9913f170f2cb202f8fb2d1907c909 Decodes an expression handle from the MMB stack.
    fn expr(&mut self) -> Check<usize> {
        match self.pop()? {
            Expr(x) => Ok(x),
            _ => Err("expected expression"),
        }
    }

    // verus-boundary 752efb899682b4383765729fa0e1233cdaab6ef54002f8eab3d8d07ba03bf494 Decodes a pending conversion pair from the MMB stack.
    fn need(&mut self) -> Check<(usize, usize)> {
        match self.pop()? {
            Need(a, b) => Ok((a, b)),
            _ => Err("expected conversion"),
        }
    }

    // verus-boundary 0b3d010dd769af2bc80b16476e803c3f9a21d8b365aaca30aa585b2f1943a256 Allocates argument storage and commits the suffix checked by unify::arguments.
    fn apply(&mut self, t: usize, prior: usize) -> Check<()> {
        let n = conversion::arity(t, prior).ok_or("MMB forward reference")?;
        let mut args = vec![0; n];
        let base = arguments(&self.arena, &self.stack, t, prior, &mut args)?;
        self.stack.truncate(base);
        self.stack.push(Expr(self.arena.len()));
        self.arena.push(App { id: t, args });
        Ok(())
    }

    // verus-boundary 44a780e2ada79c4db01fb8d4fe8a6a29ff81e60dda0310e5a0a0d1496cfe4040 Dispatches the bounded MMB stream and provides workspace for verified prefix unification.
    fn run(
        &mut self,
        mut p: Cursor,
        defs: &[Cursor],
        thm: bool,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<usize> {
        if !thm {
            let arity = conversion::arity(defs.len(), usize::MAX).ok_or(CODE)?;
            for v in 0..arity {
                self.arena.push(App {
                    id: VAR,
                    args: vec![],
                });
                self.heap.push(Expr(v));
            }
        }
        loop {
            *fuel = fuel.checked_sub(1).ok_or(LIMIT)?;
            if self.arena.len() + self.stack.len() + self.heap.len() > CAP {
                return Err(LIMIT);
            }
            let (cmd, n) = p.command()?;
            match (cmd, n) {
                (0, 0) if p.0.is_empty() && self.stack.len() == 1 => {
                    let top = self.pop()?;
                    let board = match top {
                        Proof(e) | Expr(e) => self.arena[e].id == 2,
                        _ => false,
                    };
                    return conversion::finish(top, thm, board, self.hyp.is_some())
                        .ok_or("invalid final proof stack");
                }
                (0x10 | 0x11, _) => {
                    self.apply(n, defs.len())?;
                    if cmd == 0x11 {
                        self.heap.push(*self.stack.last().ok_or(CODE)?);
                    }
                }
                (0x12, _) => match *self.heap.get(n).ok_or("MMB stale reference")? {
                    e @ Equal(..) => {
                        if !conversion::discharge(self.pop()?, e) {
                            return Err(MATCH);
                        }
                    }
                    e => self.stack.push(e),
                },
                (0x1f, 0) => {
                    let e = *self.stack.last().ok_or(CODE)?;
                    if matches!(e, Need(..)) {
                        return Err(CODE);
                    }
                    self.heap.push(e);
                }
                (0x16, 0) if thm && self.hyp.is_none() => {
                    let h = self.expr()?;
                    if self.arena[h].id != 2 {
                        return Err("expected board");
                    }
                    self.hyp = Some(h);
                    self.heap.push(Proof(h));
                }
                (0x17, 0) if thm => {
                    let proof = self.pop()?;
                    let target = self.pop()?;
                    let (result, pending) = conversion::convert(target, proof).ok_or(CODE)?;
                    let Expr(a) = target else { return Err(CODE) };
                    if self.arena[a].id != 2 {
                        return Err("expected board");
                    }
                    self.stack.push(result);
                    self.stack.push(pending);
                }
                (0x18 | 0x19, 0) => {
                    if let Some(pending) =
                        conversion::reflexive_or_symmetric(cmd, self.pop()?).ok_or(MATCH)?
                    {
                        self.stack.push(pending);
                    }
                }
                (0x1a, 0) => {
                    let (a, b) = self.need()?;
                    let (x, y) = (&self.arena[a], &self.arena[b]);
                    if !conversion::congruent_head(x.id, y.id, x.args.len(), y.args.len()) {
                        return Err(MATCH);
                    }
                    self.stack
                        .extend(x.args.iter().zip(&y.args).rev().map(|(&i, &j)| Need(i, j)));
                }
                (0x1b, 0) => {
                    let rhs = self.expr()?;
                    let (a, b) = self.need()?;
                    let x = &self.arena[a];
                    if x.id < 3 {
                        return Err("primitive unfold");
                    }
                    unify(
                        &self.arena,
                        *defs.get(x.id).ok_or(CODE)?,
                        &x.args,
                        rhs,
                        None,
                        fuel,
                        work,
                    )?;
                    self.stack.push(Need(rhs, b));
                }
                (0x1c, 0) => {
                    let (a, b) = self.need()?;
                    self.stack.push(Equal(a, b));
                    self.stack.push(Need(a, b));
                }
                (0x1e, 0) => {
                    let e = self.pop()?;
                    if !matches!(e, Equal(..)) {
                        return Err(CODE);
                    }
                    self.heap.push(e);
                }
                _ => return Err(CODE),
            }
        }
    }

    // Compare prefix expressions without expanding shared DAGs to strings.
    // verus-boundary 616c3cd24fecc5ccea18869faae0a0ca5f3897c6f5d3f4cd97b8874ba33e08df Compares prefix tokens including projection variables against bound declaration bodies.
    fn matches(&self, e: usize, text: &str, names: &[String], wide: bool) -> Check<()> {
        let mut words = text.split_ascii_whitespace();
        let mut pending = vec![Some(e)];
        while let Some(next) = pending.pop() {
            let Some(i) = next else {
                if words.next() != Some(")") {
                    return Err(MATCH);
                }
                continue;
            };
            let x = &self.arena[i];
            if x.id == VAR {
                let var = if wide {
                    format!("b{i}")
                } else if i == 0 {
                    "f".into()
                } else {
                    "t".into()
                };
                if words.next() != Some(var.as_str()) {
                    return Err(MATCH);
                }
            } else {
                if !x.args.is_empty() {
                    if words.next() != Some("(") {
                        return Err(MATCH);
                    }
                    pending.push(None);
                }
                if words.next() != Some(&names[x.id]) {
                    return Err(MATCH);
                }
                pending.extend(x.args.iter().rev().copied().map(Some));
            }
        }
        if words.next().is_some() {
            return Err(MATCH);
        }
        Ok(())
    }
}

// The stripped profile lays out terms, then theorems, in declaration order.
// No hidden axioms, local declarations, detached tables or debug sections.
// verus-boundary e9163e47b407ad41a7f454a77b76293597086cc2ae5fff0f532d270a3435a20b Binds MMB declarations to expected text and dispatches proof checks and independent normalization. File layout, allocation and arena construction remain external.
pub(super) fn verify(target: &Target, bytes: &[u8]) -> Check<()> {
    let mut header = Cursor(bytes);
    let nt = target.names.len();
    let nh = target.rows.len();
    if header.take(8)? != b"MM0B\x01\x02\0\0"
        || header.number(4)? != nt
        || header.number(4)? != nh
        || header.number(4)? != 48
    {
        return Err("invalid MMB header");
    }
    let thms = header.number(4)?;
    let proof = header.number(4)?;
    if header.take(20)? != [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]
        || thms < 48 + nt * 8
        || thms > bytes.len()
        || proof > bytes.len()
        || proof < thms.saturating_add(8 * nh)
    {
        return Err(BOUNDS);
    }
    let mut p = Cursor(&bytes[proof..]);
    for _ in 0..2 {
        if !p.statement(4)?.0.is_empty() {
            return Err(CODE);
        }
    }
    let mut defs = Vec::with_capacity(nt);
    let mut work = vec![0; CAP];
    let mut projections = vec![VAR; nt];
    let mut data = 48 + nt * 8;
    let mut fuel = bytes.len().saturating_mul(64);
    for i in 0..nt + nh {
        let thm = i >= nt;
        if i == nt {
            if data != thms {
                return Err(BOUNDS);
            }
            header = Cursor(&bytes[thms..]);
            data += nh * 8;
        }
        let (arity, result) = match i {
            0 | 1 => (0, 1),
            2 => (64, 0),
            _ if thm => (0, 0),
            _ => (conversion::arity(i, nt).ok_or(CODE)?, 129),
        };
        if header.number(2)? != arity || header.number(2)? != result || header.number(4)? != data {
            return Err("invalid MMB signature");
        }
        let mut u = Cursor(bytes.get(data..proof).ok_or(BOUNDS)?);
        for _ in 0..arity {
            if u.take(8)? != (1u64 << 56).to_le_bytes() {
                return Err("invalid MMB argument");
            }
        }
        if !thm && u.take(8)? != (((result & 1) as u64) << 56).to_le_bytes() {
            return Err("invalid MMB result");
        }
        let stmt = p.statement(if thm { 6 } else { 5 })?;
        data = proof - u.0.len();
        if i < 3 {
            if !stmt.0.is_empty() {
                return Err(CODE);
            }
            defs.push(Cursor(&[]));
            continue;
        }
        let mut st = State::default();
        let e = st.run(stmt, &defs, thm, &mut fuel, &mut work)?;
        let params: Vec<usize> = (0..arity).collect();
        let len = unify(&st.arena, u, &params, e, st.hyp, &mut fuel, &mut work)?;
        if thm {
            st.matches(st.hyp.ok_or(MATCH)?, &target.hyp, &target.names, false)?;
            st.matches(e, &target.rows[i - nt], &target.names, false)?;
            conversion::close_board(&st.arena, &projections, e, &mut fuel).map_err(
                |err| match err {
                    ReductionError::Limit => LIMIT,
                    ReductionError::BadBit(_) => "MM0 normal form contains bad",
                    ReductionError::Invalid => "invalid MM0 ground expression",
                },
            )?;
        } else {
            st.matches(e, &target.bodies[i - 3], &target.names, arity > 2)?;
            conversion::declare(&st.arena, &mut projections[..=i], i, arity, e, &mut fuel)
                .map_err(|err| match err {
                    ReductionError::Limit => LIMIT,
                    _ => "invalid MM0 projection",
                })?;
            defs.push(Cursor(&u.0[..len]));
        }
        data += len;
        if i + 1 < nt + nh {
            let pad = (8 - data % 8) % 8;
            if u.0.get(len..len + pad) != Some(&[0; 8][..pad]) {
                return Err(BOUNDS);
            }
            data += pad;
        }
    }
    if data != proof || p.0 != [0; 5] {
        return Err("trailing or missing MMB bytes");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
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
