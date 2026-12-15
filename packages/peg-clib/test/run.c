/* The program of the differential test of libpeghs (ADR 0113, T2).
 *
 *   peghs-run GRAMMAR ENTRY INPUT JSON CBOR JSON_CST CBOR_CST
 *
 * loads the grammar of the file GRAMMAR with the entry ENTRY (- for the start
 * rule), parses the file INPUT into JSON and into CBOR, writes them to the
 * files JSON and CBOR, and prints the two codes of peghs_parse on one line.
 * It also parses the input into PEGHS_JSON_CST and PEGHS_CBOR_CST (ADR 0135),
 * writes them to the files JSON_CST and CBOR_CST, and adds a third word to
 * the line: same when their codes are those of
 * JSON and CBOR and their values are those of JSON and CBOR with the ast
 * null (I1 to I4), or the first difference otherwise.
 * When the grammar is not loaded, it prints the code of peghs_grammar_load
 * and the diagnostics to the standard error and exits with 1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "peghs.h"

/* The bytes of a file; exits on an error. */
static uint8_t *slurp(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        perror(path);
        exit(2);
    }
    size_t cap = 4096, n = 0;
    uint8_t *buf = malloc(cap);
    size_t r;
    while ((r = fread(buf + n, 1, cap - n, f)) > 0) {
        n += r;
        if (n == cap) {
            cap *= 2;
            buf = realloc(buf, cap);
        }
    }
    fclose(f);
    *len = n;
    return buf;
}

static void spill(const char *path, const uint8_t *bytes, size_t len)
{
    FILE *f = fopen(path, "wb");
    if (f == NULL || fwrite(bytes, 1, len, f) != len) {
        perror(path);
        exit(2);
    }
    fclose(f);
}

/* Append a JSON string of bytes of UTF-8. */
static size_t quote(char *to, const uint8_t *s, size_t len)
{
    size_t n = 0;
    to[n++] = '"';
    for (size_t i = 0; i < len; i++) {
        uint8_t c = s[i];
        if (c == '"' || c == '\\') {
            to[n++] = '\\';
            to[n++] = (char)c;
        } else if (c < 0x20) {
            n += (size_t)sprintf(to + n, "\\u%04x", c);
        } else {
            to[n++] = (char)c;
        }
    }
    to[n++] = '"';
    return n;
}

static int ends_with(const uint8_t *s, size_t len, const char *suffix, size_t slen)
{
    return len >= slen && memcmp(s + len - slen, suffix, slen) == 0;
}

static int contains(const uint8_t *s, size_t len, const char *part, size_t plen)
{
    for (size_t i = 0; i + plen <= len; i++)
        if (memcmp(s + i, part, plen) == 0)
            return 1;
    return 0;
}

/* Whether the value of a CST format is that of its format with the ast
 * null (ADR 0135 I1, I2, I3), for the code of the two. The value is
 * {cst, ast, errors}, in JSON or in CBOR. With the code 2, the two are the
 * same error; with 1, the ast of the format is null already, and the two
 * are the same; with 0, the errors are empty, and the two have the same cst,
 * a value that ends where its ast starts. */
static const char *cst_differs(int cbor, int code, const uint8_t *full, size_t flen, const uint8_t *cst, size_t clen)
{
    static const char json_null[] = ",\"ast\":null,\"errors\":";
    static const char cbor_null[] = "\x63" "ast" "\xf6" "\x66" "errors";
    static const char json_tail[] = ",\"ast\":null,\"errors\":[]}";
    static const char cbor_tail[] = "\x63" "ast" "\xf6" "\x66" "errors" "\x80";
    static const char json_empty[] = ",\"errors\":[]}";
    static const char cbor_empty[] = "\x66" "errors" "\x80";
    if (code == 2)
        return flen == clen && memcmp(full, cst, flen) == 0 ? NULL : "the-error-differs";
    if (cbor ? !contains(cst, clen, cbor_null, sizeof cbor_null - 1) : !contains(cst, clen, json_null, sizeof json_null - 1))
        return "the-ast-is-not-null";
    if (code == 1)
        return flen == clen && memcmp(full, cst, flen) == 0 ? NULL : "the-cst-or-errors-differ";
    const char *tail = cbor ? cbor_tail : json_tail;
    size_t tlen = cbor ? sizeof cbor_tail - 1 : sizeof json_tail - 1;
    const char *empty = cbor ? cbor_empty : json_empty;
    size_t elen = cbor ? sizeof cbor_empty - 1 : sizeof json_empty - 1;
    if (!ends_with(cst, clen, tail, tlen) || !ends_with(full, flen, empty, elen))
        return "the-errors-are-not-empty";
    /* The cst and the key of the ast: "{\"cst\":CST,\"ast\":" or the map of
     * three, the key cst, CST and the key ast. Both are self-delimiting. */
    size_t prefix = clen - tlen + (cbor ? 4 : 7);
    if (flen < prefix + elen || memcmp(full, cst, prefix) != 0)
        return "the-cst-differs";
    return NULL;
}

int main(int argc, char **argv)
{
    if (argc != 8) {
        fprintf(stderr, "usage: %s GRAMMAR ENTRY INPUT JSON CBOR JSON_CST CBOR_CST\n", argv[0]);
        return 2;
    }
    size_t glen, elen = strlen(argv[2]), ilen;
    uint8_t *grammar = slurp(argv[1], &glen);
    char *request = malloc(glen * 6 + elen * 6 + 64);
    size_t n = (size_t)sprintf(request, "{\"grammar\":");
    n += quote(request + n, grammar, glen);
    if (strcmp(argv[2], "-") != 0) {
        n += (size_t)sprintf(request + n, ",\"entry\":");
        n += quote(request + n, (const uint8_t *)argv[2], elen);
    }
    request[n++] = '}';

    peghs_grammar *g = NULL;
    uint8_t *diagnostics = NULL;
    size_t dlen = 0;
    int code = peghs_grammar_load((const uint8_t *)request, n, &g, &diagnostics, &dlen);
    if (code != 0) {
        fprintf(stderr, "load %d ", code);
        fwrite(diagnostics, 1, dlen, stderr);
        fputc('\n', stderr);
        return 1;
    }
    peghs_free(diagnostics);

    uint8_t *input = slurp(argv[3], &ilen);
    int codes[4];
    uint8_t *outs[4];
    size_t olens[4];
    const char *paths[4] = {argv[4], argv[5], argv[6], argv[7]};
    for (int format = PEGHS_JSON; format <= PEGHS_CBOR_CST; format++) {
        outs[format] = NULL;
        olens[format] = 0;
        codes[format] = peghs_parse(g, input, ilen, format, &outs[format], &olens[format]);
        if (codes[format] < 0) {
            fprintf(stderr, "parse %d in the format %d\n", codes[format], format);
            return 1;
        }
    }
    for (int format = PEGHS_JSON; format <= PEGHS_CBOR_CST; format++)
        spill(paths[format], outs[format], olens[format]);
    const char *differs = NULL;
    for (int format = PEGHS_JSON; format <= PEGHS_CBOR && differs == NULL; format++) {
        int cst = format + 2;
        if (codes[cst] != codes[format])
            differs = format == PEGHS_JSON ? "the-code-of-json-cst-differs" : "the-code-of-cbor-cst-differs";
        else
            differs = cst_differs(format == PEGHS_CBOR, codes[format], outs[format], olens[format], outs[cst], olens[cst]);
    }
    for (int format = PEGHS_JSON; format <= PEGHS_CBOR_CST; format++)
        peghs_free(outs[format]);
    printf("%d %d %s\n", codes[0], codes[1], differs == NULL ? "same" : differs);
    peghs_grammar_free(g);
    free(input);
    free(grammar);
    free(request);
    return 0;
}
