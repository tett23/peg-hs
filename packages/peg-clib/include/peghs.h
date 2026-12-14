/* libpeghs: the grammar interpreter of peg-hs as a C library (ADR 0113).
 *
 * A grammar is loaded from its source with peghs_grammar_load, and an input
 * is parsed with peghs_parse into the JSON or the CBOR that
 * `peg-hs parse --interpret --ignore-predicates` writes. PEGHS_JSON_CST and
 * PEGHS_CBOR_CST write the same, but with the ast always null, and do not
 * run the parse of the AST (ADR 0135). The library starts
 * the GHC runtime on the first call; do not call hs_init or hs_exit. The
 * bytes written by the functions are freed with peghs_free, and a grammar
 * with peghs_grammar_free. A grammar may be passed to peghs_parse from any
 * number of threads at once. See README.md for the return codes. */
#ifndef PEGHS_H
#define PEGHS_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct peghs_grammar peghs_grammar;

enum { PEGHS_JSON = 0, PEGHS_CBOR = 1, PEGHS_JSON_CST = 2, PEGHS_CBOR_CST = 3 };

int peghs_grammar_load(const uint8_t *request, size_t len, peghs_grammar **grammar,
                       uint8_t **diagnostics, size_t *diagnostics_len);
void peghs_grammar_free(peghs_grammar *grammar);
int peghs_parse(const peghs_grammar *grammar, const uint8_t *input, size_t len,
                int format, uint8_t **out, size_t *out_len);
void peghs_free(uint8_t *bytes);
const char *peghs_version(void);

#ifdef __cplusplus
}
#endif

#endif
