#![forbid(unsafe_code)]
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

use omega64mm0_core::{verify_strict, GENESIS};

// verus-boundary 25ff2622c19ad10a4bdfd76069b37f131cf229a2e01e67576437d67f89c40cd5 Reads the three files and passes their bytes to verify_strict. Formats the conditional result.
fn run() -> Result<(), String> {
    let usage =
        "usage: omega64mm0-cli verify --genesis FILE --target FILE --proof FILE --require-witness";
    let mut args = env::args().skip(1);
    if args.next().as_deref() != Some("verify") {
        return Err(usage.into());
    }
    let mut paths = [None, None, None];
    let mut witness = false;
    while let Some(key) = args.next() {
        if key == "--require-witness" && !witness {
            witness = true;
            continue;
        }
        let slot = match key.as_str() {
            "--genesis" => 0,
            "--target" => 1,
            "--proof" => 2,
            _ => return Err(usage.into()),
        };
        if paths[slot].is_some() {
            return Err(usage.into());
        }
        paths[slot] = Some(args.next().ok_or(usage)?);
    }
    if !witness {
        return Err(usage.into());
    }
    let genesis = read(paths[0].as_deref().ok_or(usage)?, GENESIS.len())?;
    let target = read(paths[1].as_deref().ok_or(usage)?, 16777216)?;
    let proof = read(paths[2].as_deref().ok_or(usage)?, 33554432)?;
    let count = verify_strict(&genesis, &target, &proof)?;
    println!("verified conversions={count} premise=board(64*ok)");
    Ok(())
}

// verus-boundary 82f19c4502fb358c62c88ee3f577c959345bd9fbecc0c1c54f2ea29127a38d5b Maps the verifier outcome to stderr and process status.
fn main() -> std::process::ExitCode {
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::FAILURE
        }
    }
}
