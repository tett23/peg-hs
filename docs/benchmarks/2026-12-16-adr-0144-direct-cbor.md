# [ADR 0144](../adr/0144-direct-cbor-encoding-from-green-tree.md) Benchmark: Direct CBOR Encoding from Green Tree

Measured on Apple Silicon (`aarch64-osx`, GHC 9.10.3, `-O1`, `+RTS -T`) using `peg-hs-bench`.

## Before vs After (`cbor` phase)

| Grammar | Size | Input (B) | CBOR (B) | Baseline med (ms) | After med (ms) | Speedup | Baseline alloc (B) | After alloc (B) | Alloc reduction | Baseline GC (ms) | After GC (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| json | small | 8,027 | 1,728,540 | 340.159 | 123.614 | 2.75x | 180,924,632 | 8,428,264 | 21.5x | 158.280 | 0.082 |
| json | medium | 83,180 | 17,748,926 | 4,856.912 | 380.712 | 12.76x | 1,874,900,768 | 112,876,264 | 16.6x | 2,398.395 | 0.520 |
| json | large | 861,683 | 189,347,663 | 29,964.687 | 8,464.333 | 3.54x | 19,003,447,880 | 1,169,890,024 | 16.2x | 15,256.078 | 61.439 |
| peg | small | 8,474 | 543,335 | 55.367 | 43.315 | 1.28x | 54,697,880 | 0 | — | 25.474 | 0.000 |
| peg | medium | 101,688 | 6,715,466 | 1,315.339 | 297.937 | 4.41x | 683,195,112 | 41,918,016 | 16.3x | 567.532 | 0.201 |
| peg | large | 508,440 | 34,225,898 | 2,930.488 | 1,827.710 | 1.60x | 3,417,426,864 | 209,034,816 | 16.3x | 2,033.264 | 12.463 |

## Acceptance Criteria (`A2`)

- Large JSON `cbor` median time: **8,464.333 ms** (< 10,000 ms, pass)
- Large JSON `cbor` cumulative allocation: **1,169,890,024 B** (~1.09 GiB / 1.17 GB < 4.75 GB, pass)
- Large JSON `cbor` GC time: **61.439 ms** (down from 15,256.078 ms, 248x reduction)
