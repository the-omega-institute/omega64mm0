#![forbid(unsafe_code)]
use omega64mm0_core::{check_closed, verify, Failure, Goal, Node, OPS};
use std::{env, fs::File, io::Read};

// verus-boundary 5fb0f90af78d52c5daa5164f533069baf75ec0f2f818d764bd1e4fd17b4b6654 Opens a caller file and limits bytes read by the OS.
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
// verus-boundary ec0ac5abb32014fa34835c523a94a38c115584095d2ad3efc418ba1afd08bb8b Decodes caller text and decimal integers into bounded goal rows.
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

fn program(text:&str)->Result<Vec<Node>,String>{
    let mut graph=Vec::new();
    for (i,raw) in text.lines().enumerate() {
        let mut fields=raw.split('#').next().unwrap().split_ascii_whitespace();
        let Some(name)=fields.next() else {continue};
        if graph.len()>=4096 {return Err("resource limit: source rows".into());}
        let bad=|| format!("invalid source on line {}",i+1);
        let op=OPS.iter().position(|&n| n==name).ok_or_else(bad)? as u64+1;
        let mut refs=0u64;
        let mut slot=|tag| {
            let raw=fields.next().ok_or_else(bad)?;
            let (s,base)=if let Some(r)=raw.strip_prefix(' MM0 subset without admitting arbitrary user definitions.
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

// verus-boundary 88abd7ab15fd68ccbdb464f2408ca5307ed68df66f9feb03f4de2102d4503057 Compares the submitted MM0 bytes with canonical statements using Rust strings.
fn check_spec(spec: &[u8], rows: &[Goal]) -> Result<(),String> {
    if rows.is_empty(){return Err("empty target".into());}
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
    if !rest.is_empty(){ return Err("trailing specification".into()); }
    Ok(())
}

// verus-boundary 15282081ea6d364928040380c43bb0cfb1e2d7d38a710c64336e24555b587783 Reads paths and proof bytes and prints the verified count.
fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    let (source,goal,spec,cert)=match &args[..] {
        [_,mode,src,goal,spec,cert] if mode=="--closed" => (Some(src),goal,spec,Some(cert)),
        [_,mode,goal,spec] if mode=="--conditional" => (None,goal,spec,None),
        [_,goal,spec,cert] if !goal.starts_with("--") => (None,goal,spec,Some(cert)),
        _=>return Err("usage: omega64mm0-cli --closed SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.o64p | --conditional TARGET.goal SPEC.mm0 | TARGET.goal SPEC.mm0 PROOF.o64p".into()),
    };
    let rows=goals(std::str::from_utf8(&read(goal,512*1024)?).map_err(|_|"target encoding")?)?;
    let report=if let Some(cert)=cert {
        let bytes=read(cert,(2+6*4096)*8)?;
        if bytes.len()%8!=0 {return Err("partial proof word".into());}
        let p:Vec<_>=bytes.chunks_exact(8).map(|v|u64::from_le_bytes(v.try_into().unwrap())).collect();
        if let Some(path)=source {
            let graph=program(std::str::from_utf8(&read(path,512*1024)?).map_err(|_|"source encoding")?)?;
            check_closed(&graph,&rows,&p).map_err(|e|match e {
                Failure::Limit=>"resource limit: derivation".to_string(),
                other=>format!("closed proof rejected {other:?}"),
            })?;
            "closed"
        } else {
            if !verify(&rows,&p){return Err("native proof rejected".into());}
            "prototype"
        }
    } else {
        "conditional only (one open observation per row)"
    };
    check_spec(&read(spec,1024+rows.len()*5200)?,&rows)?;
    println!("{report} {} observations",rows.len());
    Ok(())
}
// verus-boundary f58e433f5a8c927f423ec8a9a4d35f524f6b8856ac0a17c669f4baef2a6687e2 Maps the CLI result to stderr and process exit.
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
) {
                refs|=tag;
                (r,10)
            } else if let Some(h)=raw.strip_prefix("0x") {(h,16)} else {(raw,10)};
            if s.starts_with('+') {return Err(bad());}
            u64::from_str_radix(s,base).map_err(|_|bad())
        };
        let (x,y,z)=(slot(1u64)?,slot(2u64)?,slot(4u64)?);
        if fields.next().is_some(){return Err(bad());}
        graph.push(Node{op,refs,x,y,z});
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

// verus-boundary 88abd7ab15fd68ccbdb464f2408ca5307ed68df66f9feb03f4de2102d4503057 Compares the submitted MM0 bytes with canonical statements using Rust strings.
fn check_spec(spec: &[u8], rows: &[Goal], proof: &[u64]) -> bool {
    let Some(mut rest) = spec.strip_prefix(include_bytes!("../../../spec/genesis.mm0")) else {
        return false;
    };
    for (i, g) in rows.iter().enumerate() {
        let args = [g.op, g.x, g.y, g.z]
            .map(|n| format!("( {} )", word(n, None)))
            .join(" ");
        let out = word(g.out, None);
        let trace = word(g.x, Some(proof[6 + i * 5]));
        let statement = format!(
            "theorem row{i}: $ observe {args} ( {out} ) $ > $ observe {args} ( {trace} ) $;\n"
        );
        let Some(tail) = rest.strip_prefix(statement.as_bytes()) else {
            return false;
        };
        rest = tail;
    }
    rest.is_empty()
}

// verus-boundary 15282081ea6d364928040380c43bb0cfb1e2d7d38a710c64336e24555b587783 Reads paths and proof bytes and prints the verified count.
fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().collect();
    let [_, goal, spec, cert] = &args[..] else {
        return Err("usage: omega64mm0-cli TARGET.goal SPEC.mm0 PROOF.o64p".into());
    };
    let rows =
        goals(std::str::from_utf8(&read(goal, 512 * 1024)?).map_err(|_| "target encoding")?)?;
    let bytes = read(cert, (2 + 5 * 4096) * 8)?;
    if bytes.len() % 8 != 0 {
        return Err("partial proof word".into());
    }
    let p: Vec<_> = bytes
        .chunks_exact(8)
        .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
        .collect();
    if !verify(&rows, &p) {
        return Err("native proof rejected".into());
    }
    if !check_spec(&read(spec, 1024 + rows.len() * 5200)?, &rows, &p) {
        return Err("MM0 target mismatch".into());
    }
    println!("verified {} observations", rows.len());
    Ok(())
}
// verus-boundary f58e433f5a8c927f423ec8a9a4d35f524f6b8856ac0a17c669f4baef2a6687e2 Maps the CLI result to stderr and process exit.
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
