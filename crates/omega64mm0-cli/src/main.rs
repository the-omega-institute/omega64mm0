#![forbid(unsafe_code)]
mod mmb;
mod selector;
use omega64mm0_core::{check_closed, file, input, verify, Failure, Goal, Node};
use std::{env, fs::File, io::Read};

// verus-boundary 44cd049dae56b99e8807b5f30c0694066bbcfe2360a1b1bf5e0f0691ce8d1412 Opens a caller file and limits bytes read by the OS.
fn read(path: &str, max: usize) -> Result<Vec<u8>, String> {
    let mut data = Vec::new();
    File::open(path)
        .and_then(|f| f.take(max as u64 + 1).read_to_end(&mut data))
        .map_err(|e| format!("{path} {e}"))?;
    if data.len() > max {
        return Err(format!("resource limit: oversized input {path}"));
    }
    Ok(data)
}

// verus-boundary 055fa04184f1d89a171b144e5fba0d33f498fe6d4fca9bafc325a80ff7acad14 Passes the complete goal buffer to the core and formats diagnostics.
fn goals(text: &str) -> Result<Vec<Goal>, String> {
    input::goals(text.as_bytes()).map_err(goal_error)
}

// verus-boundary 2ef0f3ab73e53cbd6ff769945146e0e7513aae9d392dc0e6b2292ee0ba1da457 Formats goal input diagnostics.
fn goal_error(err: input::Error) -> String {
    match err {
        input::Error::Syntax(line) => format!("invalid target at line {line}"),
        input::Error::Limit => "resource limit: goal rows".into(),
    }
}

// verus-boundary ad1f5f90b129421c69421d6a5f740580395a3be472f4e429c233fdf4ba18766f Passes the complete program buffer to the core and formats diagnostics.
fn program(text: &str) -> Result<Vec<Node>, String> {
    input::program(text.as_bytes()).map_err(source_error)
}

// verus-boundary 2c212481f488a6f83ea5ddae164a71bbb3ceb27551be8079842cbcc84494bae7 Formats program input diagnostics.
fn source_error(err: input::Error) -> String {
    match err {
        input::Error::Syntax(line) => format!("invalid source on line {line}"),
        input::Error::Limit => "resource limit: source rows".into(),
    }
}

// Match the canonical MM0 subset without admitting arbitrary user definitions.
// verus-boundary 62edfd0213406409993b751167c1564240125b9848431a9d551434098aaf2193 Formats one word in MM0 prefix syntax for the external text comparison.
fn word(x: u64, delta: Option<u64>) -> String {
    let mut v = String::new();
    for k in 0..64 {
        let b = ((x >> k) & 1) as usize;
        v.push_str(match delta {
            None => ["lo ", "hi "][b],
            Some(d) => ["d00 ", "d01 ", "d10 ", "d11 "][2 * b + ((d >> k) & 1) as usize],
        });
        v.push_str("( ");
    }
    v.push_str("nil");
    v.push_str(&" )".repeat(64));
    v
}

// verus-boundary 322fd340a1053513e4878728fed9d6c4a450ad894259b757759682b1fa97580b Compares the submitted MM0 bytes with canonical statements using Rust strings.
fn check_spec(spec: &[u8], rows: &[Goal]) -> Result<(), String> {
    if rows.is_empty() {
        return Err("empty target".into());
    }
    let Some(mut rest) = spec.strip_prefix(include_bytes!("../../../spec/genesis.mm0")) else {
        return Err("genesis mismatch".into());
    };
    for (i, g) in rows.iter().enumerate() {
        let args = [g.op, g.x, g.y, g.z]
            .map(|n| format!("( {} )", word(n, None)))
            .join(" ");
        let out = word(g.out, None);
        let trace = word(g.x, Some(g.x ^ g.out));
        let statement = format!(
            "theorem row{i}: $ observe {args} ( {out} ) $ > $ observe {args} ( {trace} ) $;\n"
        );
        let Some(tail) = rest.strip_prefix(statement.as_bytes()) else {
            return Err(format!("MM0 target mismatch at row {i}"));
        };
        rest = tail;
    }
    if !rest.is_empty() {
        return Err("trailing specification".into());
    }
    Ok(())
}

// verus-boundary e7d9487f7b5f8e830dea777ccdeb1a9dd9df068e97debf220c5cf5a36646fe74 Reads bounded files, checks text encoding and reports the result of the four-buffer verification.
fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    if let [_, mode, source, goal, spec, proof] = args.as_slice() {
        if mode == "--selectors" {
            let src = read(source, 512 * 1024)?;
            std::str::from_utf8(&src).map_err(|_| "source encoding")?;
            let expected = read(goal, 512 * 1024)?;
            std::str::from_utf8(&expected).map_err(|_| "target encoding")?;
            let (conversions, rows) = file::verify_request::<selector::Target>(
                &src,
                &expected,
                &read(spec, 16 * 1024 * 1024)?,
                &read(proof, 32 * 1024 * 1024)?,
                &mut vec![0; omega64mm0_core::unify::CAP],
            )
            .map_err(|e| match e {
                file::Reject::Source(err) => source_error(err),
                file::Reject::Goal(err) => goal_error(err),
                file::Reject::Render(msg) => msg,
                file::Reject::Check(msg) => msg.into(),
            })?;
            println!(
                "MMB verified {} selector conversions for {} rows (fixed board premise), all conclusion bits independently reduced to ok",
                conversions, rows
            );
            return Ok(());
        }
    }
    let (source,goal,spec,cert)=match &args[..] {
        [_,mode,src,goal,spec,cert] if mode=="--closed" => (Some(src),goal,spec,Some(cert)),
        [_,mode,goal,spec] if mode=="--conditional" => (None,goal,spec,None),
        [_,goal,spec,cert] if !goal.starts_with("--") => (None,goal,spec,Some(cert)),
        _=>return Err("usage: omega64mm0-cli --selectors SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.mmb | --closed SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.o64p | --conditional TARGET.goal SPEC.mm0 | TARGET.goal SPEC.mm0 PROOF.o64p".into()),
    };
    let rows =
        goals(std::str::from_utf8(&read(goal, 512 * 1024)?).map_err(|_| "target encoding")?)?;
    let report = if let Some(cert) = cert {
        let bytes = read(cert, (2 + 6 * 4096) * 8)?;
        if bytes.len() % 8 != 0 {
            return Err("partial proof word".into());
        }
        let p: Vec<_> = bytes
            .chunks_exact(8)
            .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
            .collect();
        if let Some(path) = source {
            let graph = program(
                std::str::from_utf8(&read(path, 512 * 1024)?).map_err(|_| "source encoding")?,
            )?;
            check_closed(&graph, &rows, &p).map_err(|e| match e {
                Failure::Limit => "resource limit: derivation".to_string(),
                other => format!("closed proof rejected {other:?}"),
            })?;
            "closed"
        } else {
            if !verify(&rows, &p) {
                return Err("native proof rejected".into());
            }
            "prototype"
        }
    } else {
        "conditional only (one open observation per row)"
    };
    check_spec(&read(spec, 1024 + rows.len() * 5200)?, &rows)?;
    println!("{report} {} observations", rows.len());
    Ok(())
}
// verus-boundary f58e433f5a8c927f423ec8a9a4d35f524f6b8856ac0a17c669f4baef2a6687e2 Maps the CLI result to stderr and process exit.
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn open_rewrite_does_not_close_a_false_sum() {
        let graph = program("plus 0 0 0").unwrap();
        let rows = goals("plus 0 0 0 1").unwrap();
        let zero = word(0, None);
        let args = format!("( {} ) ( {zero} ) ( {zero} ) ( {zero} )", word(22, None));
        let line = format!(
            "theorem row0: $ observe {args} ( {} ) $ > $ observe {args} ( {} ) $;\n",
            word(1, None),
            word(0, Some(1))
        );
        let mut bytes = include_bytes!("../../../spec/genesis.mm0").to_vec();
        bytes.extend_from_slice(line.as_bytes());
        assert_eq!(check_spec(&bytes, &rows), Ok(()));
        let cert = [omega64mm0_core::CLOSED, 1, 22, 0, 0, 0, 0, 1];
        assert_eq!(check_closed(&graph, &rows, &cert), Err(Failure::Rule(0)));
        assert!(check_spec(&bytes, &goals("plus 0 0 0 0").unwrap()).is_err());
        bytes.extend_from_slice(line.as_bytes());
        assert!(check_spec(&bytes, &rows).is_err());
        bytes[0] ^= 1;
        assert_eq!(check_spec(&bytes, &rows).unwrap_err(), "genesis mismatch");
    }

    #[test]
    fn source_and_goal_field_boundaries() {
        let src = "# comment\r\n\n\tplus 00 0xFf 0#first\r\nspin $0 0xffffffffffffffff $00";
        let rows = program(src).unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!((rows[0].op, rows[0].y), (22, 255));
        assert_eq!(
            (rows[1].refs, rows[1].x, rows[1].y, rows[1].z),
            (5, 0, u64::MAX, 0)
        );
        let goal = goals("plus +00\t255 0 255\r\nspin 255 18446744073709551615 255 1").unwrap();
        assert_eq!(goal.len(), 2);
        assert_eq!(
            (goal[1].op, goal[1].x, goal[1].y, goal[1].z, goal[1].out),
            (10, 255, u64::MAX, 255, 1)
        );
        for bad in [
            "0x10000000000000000",
            "$18446744073709551616",
            "0x+1",
            "$+1",
            "1_0",
            "00x1",
            "1\u{b}",
        ] {
            assert_eq!(
                program(&format!("#\n \nmeet 0 {bad} 0")).unwrap_err(),
                "invalid source on line 3"
            );
        }
        for bad in [
            "plus 0 0 0",
            "plus 0 0 0 1#",
            "plus 0 0 0 $0",
            "plus 0 0 0 0x10",
            "plus 0 0 0 18446744073709551616",
            "",
            "plusx 0 0 0 0",
        ] {
            assert_eq!(
                goals(&format!("plus 0 0 0 0\n{bad}\n")).unwrap_err(),
                "invalid target at line 2"
            );
        }
        assert_eq!(goals(&"meet 0 0 0 0\n".repeat(4096)).unwrap().len(), 4096);
        assert_eq!(
            goals(&"meet 0 0 0 0\n".repeat(4097)).unwrap_err(),
            "resource limit: goal rows"
        );
    }

    #[test]
    fn raw_input_limits_and_opcode_ordinals() {
        for (i, op) in omega64mm0_core::OPS.iter().enumerate() {
            let graph = program(&format!("{op} 0 0 0")).unwrap();
            let target = goals(&format!("{op} 0 0 0 0")).unwrap();
            assert_eq!((graph[0].op, target[0].op), (i as u64 + 1, i as u64 + 1));
        }
        let mut data = b"meet 0 0 0".to_vec();
        data.resize(524288, b' ');
        assert_eq!(input::program(&data).unwrap().len(), 1);
        data.push(b' ');
        assert!(matches!(input::program(&data), Err(input::Error::Limit)));
        data[11] = b'0';
        assert_eq!(input::goals(&data[..524288]).unwrap().len(), 1);
        assert!(matches!(input::goals(&data), Err(input::Error::Limit)));
    }

    #[test]
    fn decode_original_slots() {
        let s = "# test\n plus 0x7f 1 0\ntranspose $0 0 0 # edge";
        let graph = program(s).unwrap();
        assert_eq!(graph.len(), 2);
        assert_eq!(graph[0].x, 127);
        assert_eq!((graph[1].op, graph[1].refs, graph[1].x), (3, 1, 0));
        for b in [
            "plus 1 1",
            "no11 0 0 0 0",
            "plus +1 1 0",
            "plus 18446744073709551616 0 0",
            "plus $0x1 0 0",
            "plus $ 1 0",
            "plus 0x 1 0",
        ] {
            assert!(program(b).is_err(), "{b}");
        }
        assert!(program(&"plus 0 0 0\n".repeat(4096)).is_ok());
        assert_eq!(
            program(&"plus 0 0 0\n".repeat(4097)).unwrap_err(),
            "resource limit: source rows"
        );
        let bad = program("plus $1 1 0").unwrap();
        assert_eq!(
            check_closed(
                &bad,
                &goals("plus 0 1 0 1").unwrap(),
                &[omega64mm0_core::CLOSED, 1, 22, 1, 1, 1, 0, 1]
            ),
            Err(Failure::Premise(0))
        );
    }
}
