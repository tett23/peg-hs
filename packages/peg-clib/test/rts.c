/* The allocation area of the runtime that libpeghs starts (ADR 0135, A2).
 *
 *   peghs-rts
 *
 * parses an input once, so that the runtime is started, and checks that the
 * allocation area (-A) is 64 MiB. Run it without GHCRTS: the variable is
 * read after the default of libpeghs, and would change the value. The
 * program prints a line, which starts with FAIL on a failure, and then
 * exits with 1. */
#include <stdio.h>
#include <string.h>

#include "Rts.h"
#include "peghs.h"

int main(void)
{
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
    int ok = code == 0 && area == 64ULL * 1024 * 1024;
    printf("%s ADR 0135 A2: the allocation area without GHCRTS is 64 MiB (%llu bytes)\n", ok ? "ok" : "FAIL", area);
    return ok ? 0 : 1;
}
