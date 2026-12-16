/* The allocation area and nonmoving GC of the runtime that libpeghs starts
 * (ADR 0135 A2, ADR 0146 I3, A3).
 *
 *   peghs-rts [expected-MiB]
 *
 * parses an input once, so that the runtime is started, and checks that the
 * allocation area (-A) is expected-MiB (default 64) and that nonmoving GC
 * is enabled (useNonmoving). Run without GHCRTS for the default check, or
 * with GHCRTS="-A16m" 16 to verify that GHCRTS overrides the allocation area.
 * The program prints a line, which starts with FAIL on a failure, and then
 * exits with 1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "Rts.h"
#include "peghs.h"

int main(int argc, char **argv)
{
    unsigned long long expected_mb = 64ULL;
    if (argc > 1)
        expected_mb = strtoull(argv[1], NULL, 10);
    const char *request = "{\"grammar\":\"%module M\\nS <- 'a'\\n\"}";
    peghs_grammar *g = NULL;
    uint8_t *d = NULL, *out = NULL;
    size_t dlen = 0, olen = 0;
    if (peghs_grammar_load((const uint8_t *)request, strlen(request), &g, &d, &dlen) != 0) {
        fprintf(stderr, "load: %.*s\n", (int)dlen, (const char *)d);
        return 1;
    }
    peghs_free(d);
    int code = peghs_parse(g, (const uint8_t *)"a", 1, PEGHS_CBOR, &out, &olen);
    peghs_free(out);
    peghs_grammar_free(g);
    unsigned long long area = (unsigned long long)RtsFlags.GcFlags.minAllocAreaSize * BLOCK_SIZE;
    int nonmoving = RtsFlags.GcFlags.useNonmoving ? 1 : 0;
    int ok = code == 0 && area == expected_mb * 1024ULL * 1024ULL && nonmoving == 1;
    printf("%s ADR 0135 A2, ADR 0146 I3/A3: area %llu bytes (expected %llu MiB), nonmoving=%d\n",
           ok ? "ok" : "FAIL", area, expected_mb, nonmoving);
    return ok ? 0 : 1;
}
