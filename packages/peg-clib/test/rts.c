/* The allocation area and the garbage collector of the runtime that libpeghs
 * uses (ADR 0135 A2, ADR 0158 I1 to I3).
 *
 *   peghs-rts AREA NONMOVING [host]
 *
 * parses an input once, so that the runtime is started, and checks that the
 * allocation area (-A) is AREA MiB, and that the nonmoving GC is enabled
 * (useNonmoving) if NONMOVING is 1 and not if it is 0. GHCRTS decides which
 * values to expect. With host, the program starts the runtime with hs_init
 * before the first call of libpeghs, as a host with its own Haskell code
 * does. It prints a line, which starts with FAIL on a failure, and then exits
 * with 1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "Rts.h"
#include "peghs.h"

int main(int argc, char **argv)
{
    int host = argc == 4 && strcmp(argv[3], "host") == 0;
    if ((argc != 3 && !host) || (strcmp(argv[2], "0") != 0 && strcmp(argv[2], "1") != 0)) {
        fprintf(stderr, "usage: %s AREA NONMOVING(0|1) [host]\n", argv[0]);
        return 2;
    }
    unsigned long long expected_mb = strtoull(argv[1], NULL, 10);
    int expected_nonmoving = argv[2][0] == '1';
    if (host)
        hs_init(NULL, NULL);
    const char *request = "{\"grammar\":\"%module M\\nS <- 'a'\\n\"}";
    peghs_grammar *g = NULL;
    uint8_t *d = NULL, *out = NULL;
    size_t dlen = 0, olen = 0;
    if (peghs_grammar_load((const uint8_t *)request, strlen(request), &g, &d, &dlen) != 0) {
        printf("FAIL load: %.*s\n", (int)dlen, (const char *)d);
        return 1;
    }
    peghs_free(d);
    int code = peghs_parse(g, (const uint8_t *)"a", 1, PEGHS_CBOR, &out, &olen);
    peghs_free(out);
    peghs_grammar_free(g);
    unsigned long long area = (unsigned long long)RtsFlags.GcFlags.minAllocAreaSize * BLOCK_SIZE;
    int nonmoving = RtsFlags.GcFlags.useNonmoving ? 1 : 0;
    int ok = code == 0 && area == expected_mb * 1024ULL * 1024ULL && nonmoving == expected_nonmoving;
    printf("%s code %d, area %llu bytes (expected %llu MiB), nonmoving %d (expected %d)\n",
           ok ? "ok" : "FAIL", code, area, expected_mb, nonmoving, expected_nonmoving);
    return ok ? 0 : 1;
}
