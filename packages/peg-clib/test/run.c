/* The program of the differential test of libpeghs (ADR 0113, T2).
 *
 *   peghs-run GRAMMAR ENTRY INPUT JSON CBOR
 *
 * loads the grammar of the file GRAMMAR with the entry ENTRY (- for the start
 * rule), parses the file INPUT into JSON and into CBOR, writes them to the
 * files JSON and CBOR, and prints the two codes of peghs_parse on one line.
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

int main(int argc, char **argv)
{
    if (argc != 6) {
        fprintf(stderr, "usage: %s GRAMMAR ENTRY INPUT JSON CBOR\n", argv[0]);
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
    int codes[2];
    const char *paths[2] = {argv[4], argv[5]};
    for (int format = PEGHS_JSON; format <= PEGHS_CBOR; format++) {
        uint8_t *out = NULL;
        size_t olen = 0;
        codes[format] = peghs_parse(g, input, ilen, format, &out, &olen);
        if (codes[format] < 0) {
            fprintf(stderr, "parse %d\n", codes[format]);
            return 1;
        }
        spill(paths[format], out, olen);
        peghs_free(out);
    }
    printf("%d %d\n", codes[0], codes[1]);
    peghs_grammar_free(g);
    free(input);
    free(grammar);
    free(request);
    return 0;
}
