# [ADR 0156](../adr/0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md) Benchmark: SyntaxError Ctx Cycle Fix and Hot Runtime Evaluation

This benchmark compares the baseline runtime (`15de52bed41babfc759814c6434820023634e05a`) against the primary cycle fix and the measurement-gated runtime optimizations of [ADR 0156](../adr/0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md).
All `mimoid` measurements used `mimoid` `1a5382d5de3ea2524eae9316a2e36bf46745b841` on Apple Silicon (`aarch64-apple-darwin`) with `LIBPEGHS_DIR=.../mimoid/languages/.libpeghs/7b924e0` and `Emet.hpeg` generated from `emet` `ef2faa5`.
The representative inputs are `081e5307b4da6cd4.emet` (2 B, syntax error), `a275c32349f9fcf0.emet` (4,273 B, no error), and `92b581dc8bb18a45.emet` (20,000 B, syntax error).

## Heap Retention and RSS (`diag_parse_rss.c`)

Breaking the `SyntaxError` to `Ctx` reference cycle in `wholeError` and `labeledWith` (`primary`) eliminated all heap retention on `peghs_phase_parse` and `peghs_parse_cbor_direct`.
Adding the `ctxDepth == 0` fast path in `evalBody#` (`primary_eval`) preserved `final_heap_in_use=0` on every tested case and reduced `ru_maxrss` slightly further on the 4 KB and 20 KB inputs.

| Variant | Case | Calls | `ru_maxrss` (B) | `ru_maxrss` vs 1x | `final_heap_in_use` (B) |
| --- | --- | ---: | ---: | ---: | ---: |
| `base` (`15de52b`) | `20 KB parse` | 1 | 472,629,248 | baseline | 183,360,264 |
| `base` (`15de52b`) | `20 KB parse` | 2 | 864,026,624 | +82.8% | 366,720,528 |
| `base` (`15de52b`) | `20 KB direct` | 2 | 503,136,256 | n/a | 0 |
| `primary` | `20 KB parse` | 1 | 437,534,720 | baseline | 0 |
| `primary` | `20 KB parse` | 2 | 440,795,136 | +0.75% | 0 |
| `primary` | `20 KB parse` | 6 | 440,795,136 | +0.75% | 0 |
| `primary` | `2 B parse` | 2 | 13,303,808 | n/a | 0 |
| `primary` | `4 KB parse` | 2 | 471,236,608 | n/a | 0 |
| `primary` | `20 KB direct` | 2 | 442,433,536 | n/a | 0 |
| `primary_eval` | `20 KB parse` | 1 | 437,059,584 | baseline | 0 |
| `primary_eval` | `20 KB parse` | 2 | 440,320,000 | +0.75% | 0 |
| `primary_eval` | `20 KB parse` | 6 | 440,320,000 | +0.75% | 0 |
| `primary_eval` | `2 B parse` | 2 | 13,303,808 | n/a | 0 |
| `primary_eval` | `4 KB parse` | 2 | 471,121,920 | n/a | 0 |
| `primary_eval` | `20 KB direct` | 2 | 441,876,480 | n/a | 0 |

On `20 KB direct` (2 calls), `primary_eval` lowered `ru_maxrss` from 503,136,256 B (`base`) to 441,876,480 B (-12.2%).
On `20 KB parse`, `base` leaked 183,339,784 B per call, whereas `primary` and `primary_eval` held steady at `final_heap_in_use=0` with 6x `ru_maxrss` within +0.75% of 1x.

## Secondary Optimization Gate (`mimoid` `1a5382d`)

Each secondary change from [ADR 0156](../adr/0156-break-syntax-error-ctx-cycle-and-optimize-hot-runtime.md) was evaluated independently on top of `primary` using `driver_bench_direct.c` and `/usr/bin/time -l` (1 warmup call plus 1 timed call).
Only `primary_eval` improved `instructions retired` and `ru_maxrss` on both `20 KB direct` and `20 KB parse`.

| Variant | Mode | `instructions retired` | Delta vs `primary` | `cycles elapsed` | `real` (s) | `user` (s) | `ru_maxrss` (B) | Decision |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `primary` | `20 KB direct` 2x | 142,671,815,013 | baseline | 38,201,373,889 | 14.05 | 12.83 | 442,417,152 | Keep (required) |
| `primary_lazy` | `20 KB direct` 2x | 142,775,111,674 | +103,296,661 (+0.07%) | 37,590,721,366 | 12.86 | 11.87 | 442,122,240 | Defer (regressed) |
| `primary_eval` | `20 KB direct` 2x | 142,527,174,445 | -144,640,568 (-0.10%) | 38,383,270,097 | 14.25 | 12.11 | 441,876,480 | Keep |
| `primary` | `20 KB parse` 2x | 111,694,736,709 | baseline | 29,598,821,857 | 9.87 | 9.31 | 440,778,752 | Keep (required) |
| `primary_lazy` | `20 KB parse` 2x | 111,920,967,252 | +226,230,543 (+0.20%) | 29,907,922,555 | 10.46 | 9.44 | 440,582,144 | Defer (regressed) |
| `primary_eval` | `20 KB parse` 2x | 111,560,915,625 | -133,821,084 (-0.12%) | 29,526,949,210 | 9.84 | 9.31 | 440,320,000 | Keep |

Item 2 (`chunkLookupRes#` unboxed `Int#` arithmetic) failed to compile under `mimoid-hs` `1a5382d` with `haskell: unknown function 'uncheckedIShiftRA#' (in 'chunkLookupRes#')` and is therefore deferred.
Item 3a (`primary_lazy`, moving `T.pack rawName` behind `cfgCount (ctxConfig c)` inside each parser closure) added a per-call `cfgCount` branch and increased `instructions retired` on both `20 KB direct` (+0.07%) and `20 KB parse` (+0.20%), so it was not adopted.
Item 3b (`primary_eval`, specializing the `ctxDepth == 0` path in `evalBody#` to avoid `IS.empty` and `IS.union` overhead) reduced `instructions retired` on both modes and was adopted.

## Notes on Baseline and Unmeasured Items

During an earlier run under concurrent background builds, `base` (`15de52b`) on `20 KB direct` 2x recorded `143,042,622,588` instructions retired, `40,975,885,179` cycles elapsed, `57.66` s real (`21.19` s user), and `503,136,256` B `ru_maxrss`.
A paired follow-up run under heavy host load showed `primary_eval` at `142,920,057,273` vs `primary` `143,286,692,865` instructions retired in run 1 (`53.17` s vs `70.71` s real), and a scheduler spike in run 2 (`143,508,257,715` / `108.40` s vs `143,038,045,212` / `52.48` s real).
The GHC 9.10.3 `-O2` benchmark across all variants was cancelled after compiling the 347 KB generated `Emet.Grammar.hs` exceeded 5 minutes on the first variant under concurrent load, so GHC `-O2` before/after numbers are unmeasured in this record.

## Parity Verification

All 1,256 `emet` fixtures (`tests/fixtures/adr0063/sources/`) matched byte-for-byte in exit code and CBOR output between `base` and `primary_eval` (`1,256/1,256` passed, `0` failed, `1,180` exit code `0`, `76` exit code `1`, total `27,207,240` CBOR bytes, `114.58` s).
The three representative fixtures (`empty`, `4 KB`, `20 KB`) also matched the `peg-hs parse --interpret --ignore-predicates --no-ast --format cbor` reference files byte-for-byte (`121` B SHA-256 prefix `58d1804c653bb945`, `651,137` B `f9cfb7c5e63c8eab`, `6,637,137` B `1daf66460358ec27`).
