//! MM0B v1, stripped public selector profile. Each statement has a fresh heap.
//! Expression IDs are allocation identities, including in Ref and Refl.
use crate::selector::Target;

type Check<T> = Result<T, &'static str>;
#[cfg(test)]
use omega64mm0_core::conversion::ReductionError;
use omega64mm0_core::conversion::{self, VAR};
#[cfg(test)]
use omega64mm0_core::conversion::{App, Entry::*};
use omega64mm0_core::machine::State;
use omega64mm0_core::reader::{Cursor, BOUNDS, CODE};
#[cfg(test)]
use omega64mm0_core::unify::{unify, LIMIT};
use omega64mm0_core::unify::{CAP, MATCH};

struct Storage;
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
// verus-boundary 7a8eca4b79f7621420e88845631af3ad2235e6fad55bdf6874e47f16e7d3e707 Checks the file layout and expected MM0 text around verified statement binding.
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
        st.reserve_buffers(stmt);
        let params: Vec<usize> = (0..arity).collect();
        let prefix = if thm { nt } else { i + 1 };
        let (e, len) = st.bind(
            stmt,
            u,
            &defs,
            thm,
            &params,
            &mut projections[..prefix],
            &mut fuel,
            &mut work,
            &Storage,
        )?;
        if thm {
            st.matches(st.hyp.ok_or(MATCH)?, &target.hyp, &target.names, false)?;
            st.matches(e, &target.rows[i - nt], &target.names, false)?;
        } else {
            st.matches(e, &target.bodies[i - 3], &target.names, arity > 2)?;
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
