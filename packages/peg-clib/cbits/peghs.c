/* The C functions of libpeghs (ADR 0113). Each one starts the GHC runtime
 * once, with pthread_once, checks its arguments, and calls the function
 * that Peg.CLib exports. The runtime installs no signal handlers, has an
 * allocation area of 64 MB, as the peg-hs executable (ADR 0135), uses the
 * copying GC, as the nonmoving GC of GHC 9.10.3 can hang (ADR 0158), and is
 * never stopped. GHCRTS is read after these options, and overrides them. */
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>

#include "Rts.h"
#include "peghs.h"

/* The exports of Peg.CLib (foreign export ccall). */
extern HsInt32 peghs_hs_grammar_load(HsPtr request, HsWord64 len, HsPtr grammar, HsPtr diagnostics, HsPtr diagnostics_len);
extern void peghs_hs_grammar_free(HsStablePtr grammar);
extern HsInt32 peghs_hs_parse(HsStablePtr grammar, HsPtr input, HsWord64 len, HsInt32 format, HsPtr out, HsPtr out_len);
extern void peghs_hs_free(HsPtr bytes);
extern HsPtr peghs_hs_version(void);

static pthread_once_t peghs_once = PTHREAD_ONCE_INIT;

static void peghs_start(void)
{
    RtsConfig conf = defaultRtsConfig;
    conf.rts_opts_enabled = RtsOptsAll;
    conf.rts_opts = "--install-signal-handlers=no -A64m";
    hs_init_ghc(NULL, NULL, conf);
}

static void peghs_init(void)
{
    pthread_once(&peghs_once, peghs_start);
}

int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len)
{
    if (grammar == NULL || diagnostics == NULL || diagnostics_len == NULL || (len != 0 && request == NULL))
        return -1;
    peghs_init();
    return peghs_hs_grammar_load((HsPtr)request, (HsWord64)len, (HsPtr)grammar, (HsPtr)diagnostics,
                                 (HsPtr)diagnostics_len);
}

void peghs_grammar_free(peghs_grammar *grammar)
{
    if (grammar == NULL)
        return;
    peghs_init();
    peghs_hs_grammar_free((HsStablePtr)grammar);
}

int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len)
{
    if (grammar == NULL || out == NULL || out_len == NULL || (len != 0 && input == NULL)
        || format < PEGHS_JSON || format > PEGHS_CBOR_CST)
        return -1;
    peghs_init();
    return peghs_hs_parse((HsStablePtr)grammar, (HsPtr)input, (HsWord64)len, (HsInt32)format, (HsPtr)out,
                          (HsPtr)out_len);
}

void peghs_free(uint8_t *bytes)
{
    if (bytes == NULL)
        return;
    peghs_init();
    peghs_hs_free((HsPtr)bytes);
}

const char *peghs_version(void)
{
    peghs_init();
    return (const char *)peghs_hs_version();
}
