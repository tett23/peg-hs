# [ADR 0145](../adr/0145-speed-up-packrat-parser-runtime.md) Benchmark: Packrat Parser Runtime Optimization

Measured on Apple Silicon (`aarch64-osx`, GHC 9.10.3, `-O1` with `-O2` on `Peg.Runtime.Internal` and `Peg.Runtime.Syntax`, `+RTS -T`) using `peg-hs-bench`.

## Before vs After (`parse` phase)

| Grammar | Size | Input (B) | Tree (nodes) | Baseline med (ms) | After med (ms) | Speedup | Baseline alloc (B) | After alloc (B) | Alloc reduction | Baseline GC (ms) | After GC (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| json | small | 8,027 | 26,099 | 72.988 | 4.959 | 14.72x (-93.2%) | 20,812,176 | 12,366,992 | 1.68x (-40.6%) | 60.142 | 2.481 |
| json | medium | 83,180 | 267,756 | 1,036.027 | 123.583 | 8.38x (-88.1%) | 270,175,120 | 138,647,152 | 1.95x (-48.7%) | 784.191 | 95.348 |
| json | large | 861,683 | 2,747,263 | 9,194.173 | 1,865.867 | 4.93x (-79.7%) | 2,920,631,064 | 1,422,243,376 | 2.05x (-51.3%) | 6,680.184 | 1,571.447 |
| peg | small | 8,474 | 13,113 | 59.608 | 12.719 | 4.69x (-78.7%) | 29,281,528 | 16,617,936 | 1.76x (-43.2%) | 32.103 | 6.915 |
| peg | medium | 101,688 | 157,345 | 1,290.808 | 234.776 | 5.50x (-81.8%) | 425,855,904 | 222,787,512 | 1.91x (-47.7%) | 913.256 | 158.329 |
| peg | large | 508,440 | 786,721 | 3,852.679 | 1,649.880 | 2.34x (-57.2%) | 2,234,502,464 | 1,115,412,144 | 2.00x (-50.1%) | 2,562.046 | 1,229.935 |

## Acceptance Criteria (`A2`)

- Large JSON `parse` median time: **1,865.867 ms** (down from 9,194.173 ms, **-79.7%**, <= -50% target, pass)
- Large JSON `parse` cumulative allocation: **1,422,243,376 B** (down from 2,920,631,064 B, **-51.3%**, <= -50% target, pass)
- Large PEG `parse` median time: **1,649.880 ms** (down from 3,852.679 ms, **-57.2%**, <= -50% target, pass)
- Large PEG `parse` cumulative allocation: **1,115,412,144 B** (down from 2,234,502,464 B, **-50.1%**, <= -50% target, pass)
