/* The count of the results of libpeghs on the inputs of a conformance test
 * (ADR 0113, A4).
 *
 *   peghs-count GRAMMAR INPUT...
 *
 * loads the grammar of the file GRAMMAR, parses each input into JSON, and
 * prints the number of inputs and the numbers of the codes 0 and 1. An input
 * with another code is printed, and the program then exits with 1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "peghs.h"

static uint8_t *slurp(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        perror(path);
        exit(2);
    }
    size_t cap = 4096, n = 0, r;
    uint8_t *buf = malloc(cap);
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

int main(int argc, char **argv)
{
    if (argc < 2) {
        fprintf(stderr, "usage: %s GRAMMAR INPUT...\n", argv[0]);
        return 2;
    }
    size_t glen;
    uint8_t *grammar = slurp(argv[1], &glen);
    char *request = malloc(glen * 6 + 32);
    size_t n = (size_t)sprintf(request, "{\"grammar\":\"");
    for (size_t i = 0; i < glen; i++) {
        uint8_t c = grammar[i];
        if (c == '"' || c == '\\')
            n += (size_t)sprintf(request + n, "\\%c", c);
        else if (c < 0x20)
            n += (size_t)sprintf(request + n, "\\u%04x", c);
        else
            request[n++] = (char)c;
    }
    n += (size_t)sprintf(request + n, "\"}");

    peghs_grammar *g = NULL;
    uint8_t *diagnostics = NULL;
    size_t dlen = 0;
    int code = peghs_grammar_load((const uint8_t *)request, n, &g, &diagnostics, &dlen);
    fprintf(stderr, "%s: load %d %.*s\n", argv[1], code, (int)dlen, (const char *)diagnostics);
    peghs_free(diagnostics);
    if (code != 0)
        return 1;

    int counts[2] = {0, 0}, others = 0;
    for (int i = 2; i < argc; i++) {
        size_t ilen;
        uint8_t *input = slurp(argv[i], &ilen);
        uint8_t *out = NULL;
        size_t olen = 0;
        int c = peghs_parse(g, input, ilen, PEGHS_JSON, &out, &olen);
        if (c == 0 || c == 1) {
            counts[c]++;
        } else {
            printf("%s: %d\n", argv[i], c);
            others++;
        }
        peghs_free(out);
        free(input);
    }
    printf("%s: %d inputs, %d with 0, %d with 1, %d with others\n", argv[1], argc - 2, counts[0], counts[1], others);
    peghs_grammar_free(g);
    return others == 0 ? 0 : 1;
}
