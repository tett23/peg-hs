/* The return code of libpeghs for each input of a conformance test with the
 * interpreter (ADR 0114).
 *
 *   peghs-codes GRAMMAR < LINES
 *
 * reads lines ENTRY<TAB>PATH from the standard input, where ENTRY is a rule
 * of %entry or - for the start rule. The grammar of the file GRAMMAR is
 * loaded with peghs_grammar_load once for each entry, when the entry first
 * comes, and the input of the file PATH is parsed into JSON with
 * peghs_parse. For each line, the program writes CODE<TAB>PATH, in the
 * order of the lines. When a grammar cannot be loaded, or loads with
 * diagnostics that are not the empty array (the warnings of the predicates
 * that the interpreter ignores), the program writes the diagnostics on the
 * standard error and exits with 1. A malformed line or a file that cannot
 * be read exits with 2. */
#define _POSIX_C_SOURCE 200809L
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

/* Append the bytes as a JSON string. */
static size_t json_string(char *out, const uint8_t *s, size_t len)
{
    size_t n = 0;
    out[n++] = '"';
    for (size_t i = 0; i < len; i++) {
        uint8_t c = s[i];
        if (c == '"' || c == '\\')
            n += (size_t)sprintf(out + n, "\\%c", c);
        else if (c < 0x20)
            n += (size_t)sprintf(out + n, "\\u%04x", c);
        else
            out[n++] = (char)c;
    }
    out[n++] = '"';
    return n;
}

/* Whether the diagnostics are the empty array, around white space. */
static int empty_array(const uint8_t *d, size_t len)
{
    size_t i = 0, j = len;
    while (i < j && (d[i] == ' ' || d[i] == '\n' || d[i] == '\r' || d[i] == '\t'))
        i++;
    while (j > i && (d[j - 1] == ' ' || d[j - 1] == '\n' || d[j - 1] == '\r' || d[j - 1] == '\t'))
        j--;
    return j - i == 2 && d[i] == '[' && d[i + 1] == ']';
}

struct loaded {
    char *entry;
    peghs_grammar *grammar;
};

static peghs_grammar *load(const char *path, const uint8_t *source, size_t slen, const char *entry)
{
    size_t elen = strlen(entry);
    char *request = malloc(slen * 6 + elen * 6 + 64);
    size_t n = (size_t)sprintf(request, "{\"grammar\":");
    n += json_string(request + n, source, slen);
    n += (size_t)sprintf(request + n, ",\"entry\":");
    if (strcmp(entry, "-") == 0)
        n += (size_t)sprintf(request + n, "null");
    else
        n += json_string(request + n, (const uint8_t *)entry, elen);
    n += (size_t)sprintf(request + n, ",\"imports\":{}}");

    peghs_grammar *g = NULL;
    uint8_t *diagnostics = NULL;
    size_t dlen = 0;
    int code = peghs_grammar_load((const uint8_t *)request, n, &g, &diagnostics, &dlen);
    free(request);
    if (code != 0 || !empty_array(diagnostics, dlen)) {
        fprintf(stderr, "%s (entry %s): load %d %.*s\n", path, entry, code, (int)dlen,
                diagnostics == NULL ? "" : (const char *)diagnostics);
        exit(1);
    }
    peghs_free(diagnostics);
    return g;
}

int main(int argc, char **argv)
{
    if (argc != 2) {
        fprintf(stderr, "usage: %s GRAMMAR < LINES\n", argv[0]);
        return 2;
    }
    size_t slen;
    uint8_t *source = slurp(argv[1], &slen);

    struct loaded *loaded = NULL;
    size_t nloaded = 0;
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    while ((len = getline(&line, &cap, stdin)) != -1) {
        if (len > 0 && line[len - 1] == '\n')
            line[--len] = '\0';
        char *tab = strchr(line, '\t');
        if (tab == NULL || tab == line || tab[1] == '\0') {
            fprintf(stderr, "%s: not ENTRY<TAB>PATH: %s\n", argv[0], line);
            return 2;
        }
        *tab = '\0';
        const char *entry = line, *path = tab + 1;

        peghs_grammar *g = NULL;
        for (size_t i = 0; i < nloaded; i++)
            if (strcmp(loaded[i].entry, entry) == 0)
                g = loaded[i].grammar;
        if (g == NULL) {
            g = load(argv[1], source, slen, entry);
            loaded = realloc(loaded, (nloaded + 1) * sizeof *loaded);
            loaded[nloaded].entry = strdup(entry);
            loaded[nloaded].grammar = g;
            nloaded++;
        }

        size_t ilen;
        uint8_t *input = slurp(path, &ilen);
        uint8_t *out = NULL;
        size_t olen = 0;
        int c = peghs_parse(g, input, ilen, PEGHS_JSON, &out, &olen);
        printf("%d\t%s\n", c, path);
        fflush(stdout);
        peghs_free(out);
        free(input);
    }
    for (size_t i = 0; i < nloaded; i++) {
        peghs_grammar_free(loaded[i].grammar);
        free(loaded[i].entry);
    }
    free(loaded);
    free(line);
    free(source);
    return 0;
}
