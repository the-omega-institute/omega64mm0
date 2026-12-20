//! MM0B v1, stripped public selector profile. Each statement has a fresh heap.
//! Expression IDs are allocation identities, including in Ref and Refl.
type Check<T> = Result<T, &'static str>;
use omega64mm0_core::conversion;
use omega64mm0_core::conversion::ReductionError;
use omega64mm0_core::conversion::VAR;
use omega64mm0_core::conversion::{App, Entry::*};
use omega64mm0_core::machine::State;
use omega64mm0_core::reader::Cursor;
use omega64mm0_core::reader::{BOUNDS, CODE};
use omega64mm0_core::unify::MATCH;
use omega64mm0_core::unify::{unify, LIMIT};
trait Statement {
    fn apply(&mut self, t: usize, prior: usize) -> Check<()>;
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
    fn apply(&mut self, t: usize, prior: usize) -> Check<()> {
        let n = conversion::arity(t, prior).ok_or("MMB forward reference")?;
        self.application(t, prior, vec![0; n], false)
    }
    fn run(
        &mut self,
        p: Cursor,
        defs: &[Cursor],
        thm: bool,
        fuel: &mut usize,
        work: &mut [usize],
    ) -> Check<usize> {
        self.execute(p, defs, thm, fuel, work)
    }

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

fn views(strings: &[String]) -> Vec<Cursor<'_>> {
    strings.iter().map(|s| Cursor(s.as_bytes())).collect()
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
    for (term, name) in [(0, "ok"), (1, "bad")] {
        let mut leaf = State::default();
        leaf.apply(term, 5).unwrap();
        assert_eq!(leaf.matches(0, name, &names, false), Ok(()));
        for i in 0..name.len() {
            let mut bytes = name.as_bytes().to_vec();
            bytes[i] ^= 1;
            let text = std::str::from_utf8(&bytes).unwrap();
            assert_eq!(leaf.matches(0, text, &names, false), Err(MATCH));
        }
        assert_eq!(leaf.matches(0, &name[..name.len() - 1], &names, false), Err(MATCH));
    }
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
fn repeated_arguments_preserve_spelling_and_limits() {
    let names = [Cursor(b"pair"), Cursor(b"row")];
    let arena = [
        App { id: VAR, args: vec![] },
        App { id: VAR, args: vec![] },
        App { id: 0, args: vec![0, 1] },
        App { id: 0, args: vec![1, 0] },
        App { id: 1, args: vec![2, 2, 2, 3] },
    ];
    let valid = b"( row ( pair f t ) ( pair f t ) ( pair f t ) ( pair t f ) )";
    let check = |s: &[u8], capacity| {
        omega64mm0_core::text::matches(&arena, 4, Cursor(s), &names, 2, &mut vec![0; capacity])
    };
    assert_eq!(check(valid, 7), Ok(()));
    assert_eq!(check(valid, 6), Err(LIMIT));
    for i in 0..valid.len() {
        let mut changed = *valid;
        changed[i] ^= 1;
        assert_eq!(check(&changed, 7), Err(MATCH), "byte {i}");
        assert_eq!(check(&valid[..i], 7), Err(MATCH), "truncated at {i}");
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
fn first_bad_bit_precedes_a_cheaper_later_failure() {
    use conversion::{close_board, ReductionError::*};
    let mut bits = vec![0; 64];
    bits[21] = 2; // Reaches bad through a projection.
    bits[42] = 1; // Direct bad leaf.
    let arena = [
        App {
            id: 0,
            args: vec![],
        },
        App {
            id: 1,
            args: vec![],
        },
        App {
            id: 3,
            args: vec![0, 1],
        },
        App { id: 2, args: bits },
    ];
    for (budget, error) in [(22, Limit), (23, BadBit(21)), (64, BadBit(21))] {
        let mut fuel = budget;
        assert_eq!(
            close_board(&arena, &[VAR, VAR, VAR, 1], 3, &mut fuel),
            Err(error)
        );
        assert_eq!(fuel, budget.saturating_sub(23));
    }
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
    for mut available in [0, 1, 64, 127, 128, 129, usize::MAX] {
        let budget = available;
        let result = close_board(&a, &defs, 3, &mut available);
        assert_eq!(result, if budget < 128 { Err(Limit) } else { Ok(()) });
        assert_eq!(available, budget.saturating_sub(128));
    }
    for k in 0..64 {
        a[3].args[k] = 1;
        let cost = 2 * k + 1;
        for mut available in [cost - 1, cost, 128] {
            let budget = available;
            let expected = if budget < cost { Limit } else { BadBit(k) };
            assert_eq!(close_board(&a, &defs, 3, &mut available), Err(expected));
            assert_eq!(available, budget.saturating_sub(cost));
        }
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
    let check = |p: &[u8]| State::default().run(Cursor(p), &defs, true, &mut 1000, &mut [0; 80]);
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
fn congruence_can_cross_the_entry_limit_by_63_slots() {
    use omega64mm0_core::unify::CAP;
    // Three applications, two saved entries and two stack entries precede
    // congruence. Saving another copy of the proof costs exactly one slot.
    for spare in [63, 62, 0] {
        let mut code = vec![0x11];
        code.extend([0x12; 63]);
        code.extend([0x50, 2, 0x16]);
        code.extend([0x12; 64]);
        code.extend([0x50, 2, 0x52, 1]);
        code.resize(code.len() + CAP - 7 - spare, 0x1f);
        code.extend([0x17, 0x1a]);
        code.extend([0x18; 64]);
        code.push(0);
        let mut st = State::default();
        let mut fuel = code.len();
        let result = st.execute(Cursor(&code), &[Cursor(&[]); 3], true, &mut fuel, &mut []);
        if spare == 63 {
            assert_eq!(result, Ok(2));
            assert_eq!(fuel, 3); // three commands each have a one-byte operand
        } else {
            assert_eq!(result, Err(LIMIT));
            assert_eq!(st.arena.len() + st.heap.len() + st.stack.len(), CAP + 63 - spare);
            assert_eq!(st.stack.len(), 65);
            assert_eq!(fuel, 68); // 64 reflexivities and end remain unread
        }
    }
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
        st.step(&mut p, &[Cursor(&[]); 4], true, &mut fuel, &mut [],),
        Ok(None)
    );
    assert_eq!(st.stack, [Proof(6), Need(1, 4), Need(0, 3)]);
    assert_eq!(p.0, [0x19]);
    assert_eq!(fuel, 0);
}

#[test]
fn unfolding_requires_the_whole_definition() {
    let check = |body: &[u8], rhs, mut fuel| {
        let mut st = State::default();
        for t in [0, 1, 3] {
            st.apply(t, 4).unwrap();
        }
        st.stack = vec![Need(2, 0), Expr(rhs)];
        let mut defs = [Cursor(&[]); 4];
        defs[3] = Cursor(body);
        st.step(&mut Cursor(&[0x1b]), &defs, true, &mut fuel, &mut [0; 8])?;
        Ok::<_, &'static str>((st.stack, fuel))
    };
    // One unfold, one reference and one terminator, even with a separate operand.
    for (body, rhs) in [(&[0x32, 0][..], 0), (&[0x72, 1, 0][..], 1)] {
        assert_eq!(check(body, rhs, 2), Err(LIMIT));
        assert_eq!(check(body, rhs, 3), Ok((vec![Need(rhs, 0)], 0)));
        assert_eq!(check(body, rhs, 4), Ok((vec![Need(rhs, 0)], 1)));
    }
    assert_eq!(check(&[0x32, 0, 0], 0, 4), Err(MATCH));
    assert_eq!(check(&[0x72, 1, 0], 0, 4), Err(MATCH));
}

#[test]
fn only_completed_conversions_can_be_reused() {
    let mut st = State::default();
    st.apply(0, 3).unwrap();
    st.stack = vec![Need(0, 0)];
    let step =
        |s: &mut State, op| s.step(&mut Cursor(&[op]), &[Cursor(&[]); 3], true, &mut 1, &mut []);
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
        );
        (r, projections[3])
    };
    assert_eq!(check(&[0, 1], &[0x32, 0, 0xff], 5), (Ok((0, 2)), 0));
    assert_eq!(check(&[1, 0], &[0x72, 1, 0], 5), (Err(CODE), VAR));
    assert_eq!(check(&[0, 1], &[0x72, 1, 0], 5), (Err(MATCH), VAR));
    assert_eq!(check(&[0, 1], &[0x32, 0], 4), (Err(LIMIT), VAR));
}

#[test]
fn binding_charges_through_the_first_failed_stage() {
    // Two proof commands produce a constant. It can match its declaration,
    // but cannot serve as a projection of either parameter.
    for (decl, spent, error) in [
        (&[0x32, 0][..], 3, MATCH),
        (&[0x30][..], 4, BOUNDS),
        (&[0x30, 0][..], 5, "invalid MM0 projection"),
    ] {
        for budget in [spent - 1, spent, spent + 1] {
            let mut fuel = budget;
            let mut projections = [VAR; 4];
            let result = State::default().bind(
                Cursor(&[0x10, 0]),
                Cursor(decl),
                &[Cursor(&[]); 3],
                false,
                &[0, 1],
                &mut projections,
                &mut fuel,
                &mut [0; 8],
            );
            assert_eq!(result, Err(if budget < spent { LIMIT } else { error }));
            assert_eq!(fuel, budget.saturating_sub(spent));
            assert_eq!(projections, [VAR; 4]);
        }
    }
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
        )
    };
    // 68 proof commands, 68 unification commands and 64 leaf visits.
    assert_eq!(check(false, &[], 200), Ok((1, 69)));
    assert_eq!(check(false, &[], 199), Err(LIMIT));
    assert_eq!(check(false, &[0], 200), Err(CODE));
    assert_eq!(check(true, &[], 200), Err("MM0 normal form contains bad"));
}

#[test]
fn reference_run_preserves_the_paid_prefix_and_first_fault() {
    let defs = [Cursor(&[]); 4];
    for (tail, error) in [
        (&[0x52, 0][..], CODE),
        (&[0x52], BOUNDS),
        (&[0x52, 2, 0x52, 0], "MMB stale reference"),
    ] {
        let code = [&[0x12, 0x52, 1, 0x12][..], tail].concat();
        for budget in 0..=5 {
            let mut st = State::default();
            let mut fuel = budget;
            let result = st.run(Cursor(&code), &defs, false, &mut fuel, &mut []);
            assert_eq!(result, Err(if budget < 4 { LIMIT } else { error }));
            assert_eq!(fuel, budget.saturating_sub(4));
            assert_eq!(st.stack, [Expr(0), Expr(1), Expr(0)][..budget.min(3)]);
            assert_eq!(st.heap, [Expr(0), Expr(1)]);
        }
    }
    let mut st = State::default();
    let mut fuel = 5;
    let input = Cursor(&[0x52, 1, 0x12, 0x50, 3, 0]);
    assert_eq!(st.run(input, &defs, false, &mut fuel, &mut []), Ok(2));
    assert_eq!(st.arena[2].args, [1, 0]);
    assert_eq!(fuel, 1);
}

#[test]
fn reference_run_pushes_proofs_but_discharges_equalities() {
    let defs = [Cursor(&[]); 3];
    let mut code = vec![0x11];
    code.extend([0x12; 63]);
    // Save the board at 1, its proof at 2, and the completed equality at 3.
    code.extend([0x51, 2, 0x16, 0x52, 1, 0x52, 2, 0x17, 0x1c, 0x18, 0x1e]);
    let run = |tail: &[u8], extra: usize| {
        let mut st = State::default();
        let mut fuel = 72 + extra;
        let bytes = [code.as_slice(), tail].concat();
        let result = st.run(Cursor(&bytes), &defs, true, &mut fuel, &mut []);
        assert_eq!(st.heap, [Expr(0), Expr(1), Proof(1), Equal(1, 1)]);
        (result, st.stack, fuel)
    };
    assert_eq!(run(&[0], 1), (Ok(1), vec![Proof(1)], 0));
    let bad = &[0x52, 2, 0x52, 3, 0];
    assert_eq!(run(bad, 1), (Err(LIMIT), vec![Proof(1), Proof(1)], 0));
    assert_eq!(run(bad, 3), (Err(MATCH), vec![Proof(1)], 1));
    let good = &[0x52, 1, 0x52, 2, 0x17, 0x52, 3];
    assert_eq!(run(good, 4), (Err(LIMIT), vec![Proof(1), Proof(1)], 0));
}

#[test]
fn reference_run_checks_occupancy_before_the_next_command() {
    use omega64mm0_core::unify::CAP;
    // Two variables already occupy four slots across arena and heap.
    let mut code = vec![0x12; CAP - 4];
    code.extend([0x52, 1, 0x52, 0]);
    let mut st = State::default();
    let mut fuel = CAP;
    let result = st.run(Cursor(&code), &[Cursor(&[]); 3], false, &mut fuel, &mut []);
    assert_eq!(result, Err(LIMIT));
    assert_eq!(fuel, 3);
    assert_eq!(st.stack.len(), CAP - 3);
    assert_eq!(st.stack.last(), Some(&Expr(1)));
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

use omega64mm0_core::{verify_strict, GENESIS};
const TARGET: &str = include_str!("../../../tests/smoke.mm0");
const SCRIPT: &str = include_str!("../../../tests/smoke.mm1");
// Independent test encoder for a 64-column meet proof. This fixture has no
// program input. It constructs both the prefix unifier and stack proof.
struct Terms {
    names: Vec<String>,
    bodies: Vec<String>,
}
fn genesis_terms() -> Terms {
    let genesis = std::str::from_utf8(GENESIS).unwrap();
    let mut names = vec!["ok".into(), "bad".into(), "board".into()];
    let mut bodies = Vec::new();
    for def in genesis.lines().skip(5) {
        names.push(def.split_ascii_whitespace().nth(1).unwrap().into());
        let body = def
            .split(" $ ")
            .nth(1)
            .unwrap()
            .strip_suffix(" $;")
            .unwrap();
        bodies.push(if body.contains(' ') {
            format!("( {body} )")
        } else {
            body.into()
        });
    }
    Terms { names, bodies }
}

fn fixture() -> (String, Vec<u8>, usize, usize, usize) {
    nested_meet(1)
}

fn nested_meet(depth: usize) -> (String, Vec<u8>, usize, usize, usize) {
    let mut genesis = std::str::from_utf8(GENESIS).unwrap().to_string();
    let mut target = genesis_terms();
    let term = if depth == 1 {
        5 // meet00 is low f t
    } else {
        let body = format!("{}f{}", "( low ".repeat(depth), " t )".repeat(depth));
        let inner = &body[2..body.len() - 2];
        genesis.push_str(&format!("def wide (f t: bit): bit = $ {inner} $;\n"));
        target.names.push("wide".into());
        target.bodies.push(body);
        129
    };
    let spec = format!(
        "{genesis}theorem example: $ board{} $ > $ board{} $;\n",
        " ok".repeat(64),
        format!(" ( {} ok bad )", target.names[term as usize]).repeat(64)
    );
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
    b.extend([0x70, 2, 0x71, term, 0x31, 0x71, 1]);
    b.extend([0x32; 63]);
    b.extend([0x36, 0x70, 2]);
    b.extend([0x72, 1].repeat(64));
    b.push(0);
    b.extend([
        0x44, 2, 0x44, 2, 0x45, 2, 0x45, 2, 0x45, 2, 0x45, 4, 0x12, 0,
    ]);
    b.extend([0x45, 5, 0x52, 1, 0, 0x45, 8, 0x12, 0x52, 1, 0x50, 3, 0]);
    let start = b.len();
    b.extend([0x86, 0, 0, 0x11]);
    b.extend([0x12; 63]);
    b.extend([0x50, 2, 0x16, 0x12, 0x51, 1, 0x51, term]);
    b.extend([0x52, 3].repeat(63));
    b.extend([0x51, 2, 0x52, 1, 0x17, 0x1a, 0x1c, 0x12]);
    // Save each low application, then unfold from the outside in.
    b.extend([0x52, 2, 0x51, 3].repeat(depth));
    b.push(0x1b);
    for child in (1..depth).rev() {
        b.extend([0x52, 4 + child as u8, 0x1b]);
    }
    b.extend([0x1c, 0x12, 0x1b, 0x18, 0x1e, 0x1e]);
    b.extend([0x52, 6 + depth as u8].repeat(63));
    b.push(0);
    let size = (b.len() - start) as u16;
    b[start + 1..start + 3].copy_from_slice(&size.to_le_bytes());
    b.extend([0; 5]);

    let (bytes, th, pr, st) = complete_meet(&target, &b);
    (spec, bytes, th, pr, st)
}

// Extend the six-term fixture with the rest of the fixed declarations.
// Each body is encoded once in prefix order and once in stack order.
fn complete_meet(target: &Terms, short: &[u8]) -> (Vec<u8>, usize, usize, usize) {
    fn cmd(dst: &mut Vec<u8>, op: u8, n: u8) {
        if n == 0 {
            dst.push(op);
        } else {
            dst.extend([op + 64, n]);
        }
    }
    fn expression<'a>(
        t: &Terms,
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
fn noncompact_definition_charges_every_unfold_command() {
    let (text, mut b, theorem, _, statement) = nested_meet(31);
    let verify = |bytes: &[u8]| verify_strict(GENESIS, text.as_bytes(), bytes);
    assert_eq!(verify(&b), Ok(1));
    let dir = 48 + 8 * 129 + 4;
    let offset = u32::from_le_bytes(b[dir..dir + 4].try_into().unwrap());
    let body = offset as usize + 3 * 8;
    assert_eq!(theorem - body, 128);
    // 31 low, 32 arguments and end occupy 126 bytes, followed by two pad bytes.
    let mut defs = [Cursor(&[]); 130];
    defs[129] = Cursor(&b[body..body + 126]);
    for (mut fuel, expected, left) in [(64, Err(LIMIT), 0), (65, Ok(None), 0), (66, Ok(None), 1)] {
        let mut st = State::default();
        let mut p = Cursor(&b[statement..]).statement(6).unwrap();
        let mut prefix = b.len();
        while p.0[0] != 0x1b {
            assert_eq!(st.step(&mut p, &defs, true, &mut prefix, &mut []), Ok(None));
        }
        let rest = &p.0[1..];
        let result = st.step(&mut p, &defs, true, &mut fuel, &mut [0; 64]);
        assert_eq!((result, fuel, p.0), (expected, left, rest));
    }
    b[theorem - 1] = 1;
    assert_eq!(verify(&b), Err(BOUNDS));
    b[theorem - 1] = 0;
    for wrong in [offset - 8, offset + 8] {
        b[dir..dir + 4].copy_from_slice(&wrong.to_le_bytes());
        assert_eq!(verify(&b), Err("invalid MMB signature"));
    }
}

#[test]
fn fixed_prefix_and_complete_consumption() {
    let (target, b, theorem, proof, statement) = fixture();
    let verify = |bytes: &[u8]| verify_strict(GENESIS, target.as_bytes(), bytes);
    assert_eq!(verify(&b), Ok(1));
    assert_eq!(
        verify_strict(&GENESIS[1..], target.as_bytes(), &b),
        Err("GENESIS_MISMATCH")
    );
    assert!(verify_strict(GENESIS, GENESIS, &b).is_err());
    let mut empty = b[..theorem].to_vec();
    empty[12..16].copy_from_slice(&0u32.to_le_bytes());
    empty[24..28].copy_from_slice(&(theorem as u32).to_le_bytes());
    empty.extend_from_slice(&b[proof..statement]);
    empty.extend([0; 5]);
    assert!(verify(&empty).is_err());
    let mut saved = b.clone();
    saved[theorem + 79] = 0x71;
    assert_eq!(verify(&saved), Ok(1));
    for i in 0..b.len() {
        let mut corrupt = b.clone();
        corrupt[i] ^= 0x80;
        assert!(verify(&corrupt).is_err(), "byte {i}");
        assert!(verify(&b[..i]).is_err(), "length {i}");
    }
    let mut over = b;
    over.push(0);
    assert!(verify(&over).is_err());
}

fn two_meet_rows() -> (String, Vec<u8>, usize) {
    let (mut text, data, th, proof, statement) = fixture();
    let second = text.len();
    text.push_str(&text[GENESIS.len()..].replacen("example:", "another:", 1));
    let body = &data[th + 8..proof];
    let mut bytes = data[..th].to_vec();
    bytes[12..16].copy_from_slice(&2u32.to_le_bytes());
    for i in 0..2 {
        bytes.extend(0u32.to_le_bytes());
        bytes.extend(((th + 16 + i * body.len().next_multiple_of(8)) as u32).to_le_bytes());
    }
    bytes.extend(body);
    bytes.resize(bytes.len().next_multiple_of(8), 0);
    bytes.extend(body);
    let offset = bytes.len() as u32;
    bytes[24..28].copy_from_slice(&offset.to_le_bytes());
    bytes.extend(&data[proof..statement]);
    bytes.extend(data[statement..data.len() - 5].repeat(2));
    bytes.extend([0; 5]);
    (text, bytes, second)
}

#[test]
fn two_row_reference_requires_matching_labels() {
    use omega64mm0_core::{reference::check, text::Expected};
    let (text, proof, _) = two_meet_rows();
    let terms = genesis_terms();
    let names: Vec<_> = terms.names.iter().map(|s| Cursor(s.as_bytes())).collect();
    let bodies: Vec<_> = terms.bodies.iter().map(|s| Cursor(s.as_bytes())).collect();
    let premise = format!("( board{} )", " ok".repeat(64));
    let conclusion = format!("( board{} )", " ( meet00 ok bad )".repeat(64));
    assert_eq!(names.len(), 129);
    assert!(names.iter().all(|name| name.0.len() <= 11));
    // Exercise the spelling limit independently of the operation in the body.
    let long = format!("row4095op33ref0x{0}y{0}z{0}", u64::MAX);
    assert_eq!(long.len(), 78);
    for (stem, other, expected) in [
        ("sample", "sample", Ok(2)),
        ("sample", "other", Err("MISSING_WITNESS_PROOF")),
        ("row001", "row001", Ok(2)),
        (long.as_str(), long.as_str(), Ok(2)),
        (long.as_str(), "row001", Err("MISSING_WITNESS_PROOF")),
    ] {
        let witness = format!("{stem}_witness");
        let sound = format!("{other}_sound");
        let source = text
            .replacen("example:", &format!("{witness}:"), 1)
            .replacen("another:", &format!("{sound}:"), 1);
        let t = Expected {
            source: Cursor(source.as_bytes()),
            names: &names,
            bodies: &bodies,
            rows: &[Cursor(conclusion.as_bytes()); 2],
            labels: &[Cursor(witness.as_bytes()), Cursor(sound.as_bytes())],
            hyp: Cursor(premise.as_bytes()),
        };
        assert_eq!(verify_strict(GENESIS, source.as_bytes(), &proof), expected);
        assert_eq!(check(t, &proof), expected.map(|_| ()));
    }
}

#[test]
fn references_expire_between_successful_theorems() {
    use omega64mm0_core::{reference::check, text::Expected};
    let (text, bytes, _) = two_meet_rows();
    let terms = genesis_terms();
    let names: Vec<_> = terms.names.iter().map(|s| Cursor(s.as_bytes())).collect();
    let bodies: Vec<_> = terms.bodies.iter().map(|s| Cursor(s.as_bytes())).collect();
    let premise = format!("( board{} )", " ok".repeat(64));
    let conclusion = format!("( board{} )", " ( meet00 ok bad )".repeat(64));
    let t = Expected {
        source: Cursor(text.as_bytes()),
        names: &names,
        bodies: &bodies,
        rows: &[Cursor(conclusion.as_bytes()); 2],
        labels: &[Cursor(b"example"), Cursor(b"another")],
        hyp: Cursor(premise.as_bytes()),
    };
    let verify = |b: &[u8], expected| {
        assert_eq!(verify_strict(GENESIS, text.as_bytes(), b), expected);
        assert_eq!(check(t, b), expected.map(|_| ()));
    };
    verify(&bytes, Ok(2));

    // The first proof saves ok at 0 and reuses a completed equality at 7.
    let start = u32::from_le_bytes(bytes[24..28].try_into().unwrap()) as usize;
    let mut stream = Cursor(&bytes[start + 4..]);
    for _ in 0..names.len() {
        stream.statement(5).unwrap();
    }
    let first = stream.statement(6).unwrap();
    let second = stream.statement(6).unwrap();
    assert_eq!(first.0, second.0);
    assert_eq!(stream.0, [0; 5]);
    let at = bytes.len() - stream.0.len() - second.0.len();
    assert_eq!(&bytes[at..at + 2], [0x11, 0x12]);

    // The board and its premise have been saved. One Ref follows the
    // premise, then this fixture saves a new bit with a two-byte command.
    let defs = vec![Cursor(&[]); names.len()];
    let offset = 68;
    assert_eq!(&second.0[offset..offset + 2], [0x51, 1]);
    for (command, error, read) in [
        ([0x52, 7], "MMB stale reference", 2),
        ([0x7f, 7], CODE, 2),
        ([0x52, 0], CODE, 0),
    ] {
        let mut bad = bytes.clone();
        bad[at + offset..at + offset + 2].copy_from_slice(&command);
        verify(&bad, Err(error));
        let body = &bad[at..at + second.0.len()];
        for budget in [67usize, 68, 69] {
            let expected = if budget == 67 { LIMIT } else { error };
            let mut st = State::default();
            let mut fuel = budget;
            let mut p = Cursor(body);
            for _ in 0..67 {
                assert_eq!(st.step(&mut p, &defs, true, &mut fuel, &mut []), Ok(None));
            }
            assert_eq!(st.heap.len(), 2);
            assert_eq!(p.0, &body[offset..]);
            let stack = st.stack.clone();
            assert_eq!(st.step(&mut p, &defs, true, &mut fuel, &mut []), Err(expected));
            assert_eq!(p.0, &body[offset + usize::from(budget > 67) * read..]);
            assert_eq!(fuel, budget.saturating_sub(68));
            assert_eq!(st.stack, stack);
            let mut replay = State::default();
            let mut left = budget;
            assert_eq!(
                replay.execute(Cursor(body), &defs, true, &mut left, &mut []),
                Err(expected)
            );
            assert_eq!(left, fuel);
            assert_eq!(replay.heap, st.heap);
            assert_eq!(replay.stack, stack);
        }
    }

    // After saving only index 0, index 7 must still be unavailable.
    let mut later = bytes.clone();
    later[at + 1..at + 3].copy_from_slice(&[0x52, 7]);
    verify(&later, Err("MMB stale reference"));

    for reference in [&[0x12][..], &[0x52, 7]] {
        let mut bad = bytes.clone();
        bad[at..at + reference.len()].copy_from_slice(reference);
        verify(&bad, Err("MMB stale reference"));
        for budget in [0, 1, 2] {
            let mut st = State::default();
            let mut fuel = budget;
            let mut body = Cursor(&bad[at..at + second.0.len()]);
            let result = st.step(&mut body, &[], true, &mut fuel, &mut []);
            let error = if budget == 0 {
                LIMIT
            } else {
                "MMB stale reference"
            };
            assert_eq!(result, Err(error));
            assert_eq!(fuel, budget.saturating_sub(1));
            assert_eq!(
                body.0.len(),
                second.0.len() - usize::from(budget > 0) * reference.len()
            );
            assert!(st.heap.is_empty() && st.stack.is_empty() && st.arena.is_empty());
            assert_eq!(st.hyp, None);
        }
    }
}

#[test]
fn repeated_premise_is_checked_against_the_original_source() {
    let (text, bytes, second) = two_meet_rows();
    assert_eq!(verify_strict(GENESIS, text.as_bytes(), &bytes), Ok(2));
    let dollar = second + text[second..].find("$ board ok").unwrap();
    for i in [dollar, dollar + 8] {
        let mut changed = text.as_bytes().to_vec();
        changed[i] = b'x';
        assert!(verify_strict(GENESIS, &changed, &bytes).is_err());
    }
    assert!(verify_strict(GENESIS, &text.as_bytes()[..dollar + 4], &bytes).is_err());
}

#[test]
fn changed_target_cannot_reuse_a_proof() {
    let (target, bytes, ..) = fixture();
    for (from, to) in [
        ("def low", "def foo"),
        ("f _t", "_t f"),
        ("f _t", "f t"),
        ("bit = $", "prop = $"),
        ("meet00 ok bad", "meet01 ok bad"),
        ("meet00 ok bad", "meet00 bad ok"),
        ("board ok", "board bad"),
        ("example:", "low:"),
        ("example:", "_:"),
        ("example:", "abc_witness:"),
        ("example:", "abc_sound:"),
        ("theorem example", "axiom example"),
        ("theorem example", "def example"),
        ("ok ok ok $ >", "ok ok $ >"),
    ] {
        let changed = target.replacen(from, to, 1);
        assert_ne!(changed, target);
        assert!(
            verify_strict(GENESIS, changed.as_bytes(), &bytes).is_err(),
            "{from} => {to}"
        );
    }
    let legal = target.replacen("example:", "__:", 1);
    assert_eq!(verify_strict(GENESIS, legal.as_bytes(), &bytes), Ok(1));
    for tail in ["axiom hidden: $ ok $;\n", "\n", "-- trailing\n"] {
        assert!(verify_strict(GENESIS, format!("{target}{tail}").as_bytes(), &bytes).is_err());
    }
}

#[test]
fn script_and_target_agree_on_every_conversion() {
    let mut script = String::from(std::str::from_utf8(GENESIS).unwrap());
    for line in TARGET.strip_prefix(&script).unwrap().lines() {
        let (name, body) = line
            .strip_prefix("theorem ")
            .unwrap()
            .split_once(": ")
            .unwrap();
        let (premise, conclusion) = body.strip_suffix(';').unwrap().split_once(" > ").unwrap();
        script.push_str(&format!(
            "pub theorem {name} (h: {premise}): {conclusion} = 'h;\n"
        ));
    }
    assert_eq!(script, SCRIPT);
}

#[test]
fn arithmetic_examples_cover_the_word_and_final_flag() {
    let mut lines = TARGET
        .strip_prefix(std::str::from_utf8(GENESIS).unwrap())
        .unwrap()
        .lines();
    for (name, op, left, right, result, overflow) in [
        ("add56", "add", 56u64, 8u64, 64u64, false),
        ("wrap", "add", u64::MAX, 1, 0, true),
        ("sub64", "sub", 64, 8, 56, false),
        ("neg1", "sub", 0, 1, u64::MAX, true),
    ] {
        let sub = op == "sub";
        let actual = if sub {
            left.overflowing_sub(right)
        } else {
            left.overflowing_add(right)
        };
        assert_eq!(actual, (result, overflow));
        let mut carry = 0;
        let mut sum_board = String::new();
        let mut pair_board = String::new();
        for i in 0..64 {
            let x = (left >> i) & 1;
            let y = (right >> i) & 1;
            let z = (result >> i) & 1;
            let abc = format!("{x}{y}{carry}");
            let total = if sub {
                x as i64 - (y + carry) as i64
            } else {
                (x + y + carry) as i64
            };
            assert_eq!(total.rem_euclid(2), z as i64);
            carry = u64::from(!(0..=1).contains(&total));
            let args = if z == 0 { "ok bad" } else { "bad ok" };
            sum_board.push_str(&format!(" ( sum{abc} {args} )"));
            let mut pair = ["bad"; 4];
            pair[(2 * z + carry) as usize] = "ok";
            pair_board.push_str(&format!(" ( {op}{abc} {} )", pair.join(" ")));
        }
        assert_eq!(carry, u64::from(overflow));
        for (suffix, board) in [("witness", sum_board), ("sound", pair_board)] {
            assert_eq!(
                lines.next().unwrap(),
                format!(
                    "theorem {name}_{suffix}: $ board{} $ > $ board{board} $;",
                    " ok".repeat(64)
                )
            );
        }
    }
    assert_eq!(lines.next(), None);
}

#[test]
fn genesis_columns_match_the_exact_truth_tables() {
    let lines: Vec<_> = std::str::from_utf8(GENESIS)
        .unwrap()
        .lines()
        .skip(2)
        .collect();
    assert_eq!(lines[3], "def low (f _t: bit): bit = $ f $;");
    assert_eq!(lines[4], "def high (_f t: bit): bit = $ t $;");
    for k in 0..8 {
        let bits = format!("{k:03b}");
        let x = (k >> 2) as i32;
        let y = ((k >> 1) & 1) as i32;
        let i = (k & 1) as i32;
        for (id, name, selected) in [
            (89, "sum", (x + y + i) % 2 == 1),
            (97, "borrow", x < y + i),
            (105, "carry", x + y + i >= 2),
        ] {
            let selector = if selected { "high" } else { "low" };
            assert_eq!(
                lines[id + k],
                format!("def {name}{bits} (f t: bit): bit = $ {selector} f t $;")
            );
        }
        for (id, name, flag) in [(113, "add", "carry"), (121, "sub", "borrow")] {
            assert_eq!(lines[id+k],format!("def {name}{bits} (b0 b1 b2 b3: bit): bit = $ sum{bits} ( {flag}{bits} b0 b1 ) ( {flag}{bits} b2 b3 ) $;"));
        }
    }
}

#[test]
fn genesis_reference_checks_each_body_and_its_source() {
    use omega64mm0_core::{reference::check, text::Expected};
    let (target, proof, ..) = fixture();
    let terms = genesis_terms();
    let names: Vec<_> = terms.names.iter().map(|s| Cursor(s.as_bytes())).collect();
    let bodies: Vec<_> = terms.bodies.iter().map(|s| Cursor(s.as_bytes())).collect();
    let premise = format!("( board{} )", " ok".repeat(64));
    let conclusion = format!("( board{} )", " ( meet00 ok bad )".repeat(64));
    let t = Expected {
        source: Cursor(target.as_bytes()),
        names: &names,
        bodies: &bodies,
        rows: &[Cursor(conclusion.as_bytes())],
        labels: &[Cursor(b"example")],
        hyp: Cursor(premise.as_bytes()),
    };
    assert_eq!(check(t, &proof), Ok(()));
    // User labels are bounded by their actual source, not by the fixed
    // prefix. A borrowed label or formula with no matching bytes must fail.
    let long = "a".repeat(target.len() + 5);
    let labels = [Cursor(long.as_bytes())];
    let renamed = target.replacen("example:", &format!("{long}:"), 1);
    let extended = Expected {
        source: Cursor(renamed.as_bytes()),
        labels: &labels,
        ..t
    };
    assert_eq!(check(extended, &proof), Ok(()));
    assert_eq!(verify_strict(GENESIS, renamed.as_bytes(), &proof), Ok(1));
    assert_eq!(extended.check_source().unwrap().len(), names.len() + 1);
    assert_eq!(check(Expected { labels: &labels, ..t }, &proof), Err(MATCH));
    assert_eq!(check(Expected { rows: &labels, ..t }, &proof), Err(MATCH));
    let repeated = [labels[0]; 16];
    let wrong = Expected {
        labels: &repeated,
        rows: &repeated,
        ..t
    };
    assert_eq!(wrong.check_source(), Err(MATCH));
    let mut fixed = names.clone();
    fixed[3] = labels[0];
    assert_eq!(
        check(Expected { names: &fixed, ..t }, &proof),
        Err("ARITHMETIC_TABLE_MISMATCH")
    );
    // The proof has no theorem names. A consistent rename in both the
    // target and its views must still pass the strict pairing policy.
    for name in ["abc_witness", "abc_sound", "_witness", "_sound", "__"] {
        let renamed = target.replacen("example:", &format!("{name}:"), 1);
        let with_label = Expected {
            source: Cursor(renamed.as_bytes()),
            labels: &[Cursor(name.as_bytes())],
            ..t
        };
        let expected = if name == "__" {
            Ok(())
        } else {
            Err("MISSING_WITNESS_PROOF")
        };
        assert_eq!(
            verify_strict(GENESIS, renamed.as_bytes(), &proof).map(|_| ()),
            expected
        );
        assert_eq!(check(with_label, &proof), expected, "{name}");
    }
    // A consistent rename of a sum and both callers still selects the
    // same bit. Reject it at the reference table, before reading the file.
    for k in 0..8 {
        let mut renamed = names.clone();
        let mut calls = bodies.clone();
        let name = format!("sum{k:03b}");
        let add = terms.bodies[110 + k].replace(&name, "alt000");
        let sub = terms.bodies[118 + k].replace(&name, "alt000");
        renamed[89 + k] = Cursor(b"alt000");
        calls[110 + k] = Cursor(add.as_bytes());
        calls[118 + k] = Cursor(sub.as_bytes());
        assert_eq!(
            check(Expected { names: &renamed, bodies: &calls, ..t }, &proof),
            Err("ARITHMETIC_TABLE_MISMATCH"),
            "name {name}"
        );
        // A quotient witness names the borrow directly. Renaming both
        // the definition and its caller preserves the projection value.
        let mut renamed = names.clone();
        let mut calls = bodies.clone();
        let name = format!("borrow{k:03b}");
        let sub = terms.bodies[118 + k].replace(&name, "othername");
        assert_ne!(sub, terms.bodies[118 + k]);
        renamed[97 + k] = Cursor(b"othername");
        calls[118 + k] = Cursor(sub.as_bytes());
        assert_eq!(
            check(Expected { names: &renamed, bodies: &calls, ..t }, &proof),
            Err("ARITHMETIC_TABLE_MISMATCH"),
            "name {name}"
        );
    }
    for id in (5..89).chain(113..129) {
        let mut renamed = names.clone();
        renamed[id] = Cursor(b"alt000");
        assert_eq!(
            check(Expected { names: &renamed, ..t }, &proof),
            Err("ARITHMETIC_TABLE_MISMATCH"),
            "name {id}"
        );
    }
    let mut extra_digit = names.clone();
    extra_digit[26] = Cursor(b"transpose10");
    assert_eq!(
        check(Expected { names: &extra_digit, ..t }, &proof),
        Err("ARITHMETIC_TABLE_MISMATCH")
    );
    for i in 0..126 {
        let mut bad = bodies.clone();
        // Each replacement is another well-formed expression of the same arity.
        let body = &terms.bodies[i];
        let altered = match i {
            0 | 1 => terms.bodies[1 - i].clone(),
            2..=13 | 86..=109 if body.contains(" low ") => body.replace(" low ", " high "),
            2..=13 | 86..=109 => body.replace(" high ", " low "),
            14..=21 => body.replace(" t f ", " f t "),
            30 => "b10".to_owned(), // transpose8 must select b1, not its longer prefix match.
            22..=85 => terms.bodies[22 + ((i - 22 + 1) % 64)].clone(),
            110..=117 => body.replace("carry", "borrow"),
            _ => body.replace("borrow", "carry"),
        };
        assert_ne!(body, &altered);
        bad[i] = Cursor(altered.as_bytes());
        assert_eq!(
            check(Expected { bodies: &bad, ..t }, &proof),
            Err("ARITHMETIC_TABLE_MISMATCH"),
            "body {i}"
        );
    }
    let changed = target.replacen("$ low f t $", "$ high f t $", 1);
    assert_ne!(target, changed);
    assert!(check(
        Expected {
            source: Cursor(changed.as_bytes()),
            ..t
        },
        &proof
    )
    .is_err());
    assert!(check(t, &proof[..proof.len() - 1]).is_err());
}
