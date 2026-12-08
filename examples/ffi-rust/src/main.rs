// Parses a file with the C library of grammar/Calc.hpeg (ADR 0111) and
// writes the CBOR of peg-hs parse --format cbor to standard output. A return
// value other than 0 of calc_parse_cbor is the exit status.
//
//   calc-ffi INPUT
use std::io::Write;
use std::os::raw::{c_char, c_int};
use std::process::exit;

// The declarations of calc.h, which peg-hs ffi writes.
extern "C" {
    fn hs_init(argc: *mut c_int, argv: *mut *mut *mut c_char);
    fn hs_exit();
    fn calc_parse_cbor(
        input: *const u8,
        len: usize,
        out: *mut *mut u8,
        out_len: *mut usize,
        error_offset: *mut usize,
    ) -> c_int;
    fn calc_free(p: *mut u8);
}

/// The CBOR of the input, or the return value and the offset of the error.
fn parse(input: &[u8]) -> Result<Vec<u8>, (c_int, usize)> {
    let mut out: *mut u8 = std::ptr::null_mut();
    let mut out_len: usize = 0;
    let mut error_offset: usize = 0;
    let rc = unsafe {
        calc_parse_cbor(
            input.as_ptr(),
            input.len(),
            &mut out,
            &mut out_len,
            &mut error_offset,
        )
    };
    if rc != 0 {
        return Err((rc, error_offset));
    }
    let cbor = unsafe { std::slice::from_raw_parts(out, out_len) }.to_vec();
    unsafe { calc_free(out) };
    Ok(cbor)
}

fn main() {
    let path = match std::env::args().nth(1) {
        Some(p) => p,
        None => {
            eprintln!("usage: calc-ffi INPUT");
            exit(64);
        }
    };
    let input = std::fs::read(&path).unwrap_or_else(|e| {
        eprintln!("calc-ffi: cannot read {}: {}", path, e);
        exit(66);
    });
    // One thread calls the library, between hs_init and hs_exit.
    unsafe { hs_init(std::ptr::null_mut(), std::ptr::null_mut()) };
    let result = parse(&input);
    unsafe { hs_exit() };
    match result {
        Ok(cbor) => std::io::stdout().write_all(&cbor).unwrap(),
        Err((rc, offset)) => {
            if rc == 1 {
                eprintln!("calc-ffi: {}: not UTF-8 at byte offset {}", path, offset);
            }
            exit(rc);
        }
    }
}
