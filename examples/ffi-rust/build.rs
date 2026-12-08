// Writes the sources of the C library of grammar/Calc.hpeg with peg-hs ffi,
// builds a static library from them with ghc -staticlib, and links it
// (ADR 0111). PEG_HS names peg-hs (default: peg-hs on PATH), and GHC names
// ghc (default: ghc-9.10.3).
use std::env;
use std::path::PathBuf;
use std::process::Command;

fn run(cmd: &mut Command) {
    let status = cmd
        .status()
        .unwrap_or_else(|e| panic!("cannot run {:?}: {}", cmd.get_program(), e));
    if !status.success() {
        panic!("{:?} failed: {}", cmd, status);
    }
}

fn main() {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let peg_hs = env::var("PEG_HS").unwrap_or_else(|_| "peg-hs".to_string());
    let ghc = env::var("GHC").unwrap_or_else(|_| "ghc-9.10.3".to_string());
    let lib = out.join("calc-ffi");

    run(Command::new(&peg_hs)
        .args(["ffi", "--prefix", "calc", "grammar/Calc.hpeg", "-o"])
        .arg(&lib));
    run(Command::new(&ghc)
        .args(["-staticlib", "-O1", "-v0"])
        .arg(format!("-i{}", lib.join("src").display()))
        .arg("-outputdir")
        .arg(out.join("build"))
        .arg("-o")
        .arg(out.join("libcalc.a"))
        .arg(lib.join("src/PegHsFfi/Export.hs")));

    println!("cargo:rerun-if-changed=grammar/Calc.hpeg");
    println!("cargo:rerun-if-env-changed=PEG_HS");
    println!("cargo:rerun-if-env-changed=GHC");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=calc");
    // The libraries that the runtime of GHC needs, by the OS. On Linux, the
    // code of GHC is not position independent, so the executable is not
    // either.
    let libraries: &[&str] = match env::var("CARGO_CFG_TARGET_OS").unwrap().as_str() {
        "macos" => &["iconv", "ffi"],
        _ => {
            println!("cargo:rustc-link-arg=-no-pie");
            &["gmp", "m", "rt", "dl", "pthread"]
        }
    };
    for l in libraries {
        println!("cargo:rustc-link-lib=dylib={}", l);
    }
}
