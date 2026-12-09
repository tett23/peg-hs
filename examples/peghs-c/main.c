/* An example of libpeghs from C (ADR 0113): load the grammar of a file, and
 * print the JSON of an input, as `peg-hs parse --interpret
 * --ignore-predicates --format json` does.
 *
 *   sum GRAMMAR.hpeg INPUT
 *
 * The exit status is the code of peghs_parse: 0 without syntax errors, 1
 * with them, 2 for an input that is not UTF-8. See test.sh for how it is
 * linked with the static and the dynamic library. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "peghs.h"

static char *read_file(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        perror(path);
        exit(3);
    }
    fseek(f, 0, SEEK_END);
    *len = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    char *s = malloc(*len + 1);
    if (fread(s, 1, *len, f) != *len) {
        perror(path);
        exit(3);
    }
    fclose(f);
    return s;
}

int main(int argc, char **argv)
{
    if (argc != 3) {
        fprintf(stderr, "usage: %s GRAMMAR.hpeg INPUT\n", argv[0]);
        return 3;
    }
    size_t glen, ilen;
    char *grammar = read_file(argv[1], &glen);
    char *input = read_file(argv[2], &ilen);

    /* The request is a JSON object: the grammar as a string. */
    char *request = malloc(glen * 6 + 16);
    size_t n = (size_t)sprintf(request, "{\"grammar\":\"");
    for (size_t i = 0; i < glen; i++) {
        unsigned char c = (unsigned char)grammar[i];
        if (c == '"' || c == '\\')
            n += (size_t)sprintf(request + n, "\\%c", c);
        else if (c < 0x20)
            n += (size_t)sprintf(request + n, "\\u%04x", c);
        else
            request[n++] = (char)c;
    }
    n += (size_t)sprintf(request + n, "\"}");

    peghs_grammar *g;
    uint8_t *diagnostics;
    size_t dlen;
    int code = peghs_grammar_load((const uint8_t *)request, n, &g, &diagnostics, &dlen);
    if (code < 0) {
        fprintf(stderr, "peghs_grammar_load: %d\n", code);
        return 3;
    }
    /* The warnings, or the errors of a grammar that is not loaded. */
    fprintf(stderr, "%.*s\n", (int)dlen, (const char *)diagnostics);
    peghs_free(diagnostics);
    if (code != 0)
        return 3;

    uint8_t *out;
    size_t olen;
    code = peghs_parse(g, (const uint8_t *)input, ilen, PEGHS_JSON, &out, &olen);
    if (code < 0) {
        fprintf(stderr, "peghs_parse: %d\n", code);
        return 3;
    }
    printf("%.*s\n", (int)olen, (const char *)out);
    peghs_free(out);
    peghs_grammar_free(g);
    free(request);
    free(grammar);
    free(input);
    return code;
}
