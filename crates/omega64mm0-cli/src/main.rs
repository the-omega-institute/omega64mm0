#![forbid(unsafe_code)]
mod mmb;
mod selector;
use omega64mm0_core::{check_closed, verify, Failure, Goal, Node, OPS};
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
// verus-boundary 80b240ad51e53885f2084ec8566615a93434df6cfad35c3cebcb04a591cfcc51 Decodes caller text and decimal integers into bounded goal rows.
fn goals(text: &str) -> Result<Vec<Goal>, String> {
    let mut rows = vec![];
    for (i, l) in text.lines().enumerate() {
        let fields: Vec<_> = l.split_ascii_whitespace().collect();
        let bad = || format!("invalid target at line {}", i + 1);
        let [name, x, y, z, out] = fields[..] else {
            return Err(bad());
        };
        let op = OPS.iter().position(|n| *n == name).ok_or_else(bad)? as u64 + 1;
        let num = |s: &str| s.parse::<u64>().map_err(|_| bad());
        rows.push(Goal {
            op,
            x: num(x)?,
            y: num(y)?,
            z: num(z)?,
            out: num(out)?,
        });
        if rows.len() > 4096 {
            return Err("resource limit: goal rows".into());
        }
    }
    Ok(rows)
}

// verus-boundary 60060d02b0c1fb373cfaedfddad3007fdcd6bf12e9e11b3c54534cc18cea59eb Decodes caller source text into literal or ordinal slots for the verified reference checks.
fn program(text: &str) -> Result<Vec<Node>, String> {
    let mut graph = Vec::new();
    for (i, raw) in text.lines().enumerate() {
        let mut fields = raw.split('#').next().unwrap().split_ascii_whitespace();
        let Some(name) = fields.next() else { continue };
        if graph.len() >= 4096 {
            return Err("resource limit: source rows".into());
        }
        let bad = || format!("invalid source on line {}", i + 1);
        let op = OPS.iter().position(|&n| n == name).ok_or_else(bad)? as u64 + 1;
        let mut refs = 0u64;
        let mut slot = |tag| {
            let raw = fields.next().ok_or_else(bad)?;
            let (s, base) = if let Some(r) = raw.strip_prefix('$') {
                refs |= tag;
                (r, 10)
            } else if let Some(h) = raw.strip_prefix("0x") {
                (h, 16)
            } else {
                (raw, 10)
            };
            if s.starts_with('+') {
                return Err(bad());
            }
            u64::from_str_radix(s, base).map_err(|_| bad())
        };
        let (x, y, z) = (slot(1u64)?, slot(2u64)?, slot(4u64)?);
        if fields.next().is_some() {
            return Err(bad());
        }
        graph.push(Node { op, refs, x, y, z });
    }
    Ok(graph)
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

// verus-boundary 0875327d9590c815306ec1186e0cdf04ba7672ea60e3487e135de122e622e005 Reads files, compares the submitted specification and passes independent graph and goal inputs to verification.
fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    if let [_, mode, source, goal, spec, proof] = args.as_slice() {
        if mode == "--selectors" {
            let graph = program(
                std::str::from_utf8(&read(source, 512 * 1024)?).map_err(|_| "source encoding")?,
            )?;
            let rows = goals(
                std::str::from_utf8(&read(goal, 512 * 1024)?).map_err(|_| "target encoding")?,
            )?;
            let target = selector::Target::new(&graph, &rows)?;
            if target.text.as_bytes() != read(spec, 16 * 1024 * 1024)? {
                return Err("selector MM0 mismatch".into());
            }
            mmb::verify(&target, &graph, &rows, &read(proof, 32 * 1024 * 1024)?)?;
            println!(
                "MMB verified {} selector conversions for {} rows (fixed board premise), all conclusion bits independently reduced to ok",
                target.rows.len(), rows.len()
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
