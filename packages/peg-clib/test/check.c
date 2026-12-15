/* The checks of libpeghs on the boundary inputs of ADR 0113 (T3).
 *
 *   peghs-check boundary ROOT LOAD   the table of the boundary inputs, the
 *                                    invalid arguments (I8), the deep input
 *                                    on a small stack (I10) and the requests
 *                                    (I12); the requests that
 *                                    peghs_grammar_load rejects with 1 (I7)
 *                                    and their diagnostics go to LOAD
 *   peghs-check threads              eight threads make the first calls at
 *                                    once (I9)
 *   peghs-check sigint               the handler of SIGINT after the first
 *                                    call (I14)
 *   peghs-check version              print peghs_version
 *
 * ROOT is the root of the repository. Each check prints a line; a failure
 * starts with FAIL, and the program then exits with 1. */
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "peghs.h"

static int failures = 0;

static void check(int ok, const char *what)
{
    printf("%s %s\n", ok ? "ok" : "FAIL", what);
    if (!ok)
        failures++;
}

static const char *sum = "%module M\nSum <- Num ('+' Num)*\nNum <- $[0-9]+\n";

/* A request of a grammar of a C string, with an entry or NULL. */
static char *request_of(const char *grammar, const char *entry)
{
    size_t len = strlen(grammar);
    char *r = malloc(len * 6 + (entry ? strlen(entry) * 6 : 0) + 64);
    size_t n = (size_t)sprintf(r, "{\"grammar\":\"");
    for (const char *p = grammar; *p; p++) {
        if (*p == '"' || *p == '\\')
            n += (size_t)sprintf(r + n, "\\%c", *p);
        else if ((unsigned char)*p < 0x20)
            n += (size_t)sprintf(r + n, "\\u%04x", *p);
        else
            r[n++] = *p;
    }
    r[n++] = '"';
    if (entry)
        n += (size_t)sprintf(r + n, ",\"entry\":\"%s\"", entry);
    r[n++] = '}';
    r[n] = '\0';
    return r;
}

static peghs_grammar *load(const char *grammar, const char *entry)
{
    char *r = request_of(grammar, entry);
    peghs_grammar *g = NULL;
    uint8_t *d = NULL;
    size_t dlen = 0;
    int code = peghs_grammar_load((const uint8_t *)r, strlen(r), &g, &d, &dlen);
    if (code != 0) {
        fprintf(stderr, "load %d: %.*s\n", code, (int)dlen, (const char *)d);
        exit(1);
    }
    peghs_free(d);
    free(r);
    return g;
}

/* Bytes as a C string, which the caller frees. */
static char *cstr(const uint8_t *bytes, size_t len)
{
    char *s = malloc(len + 1);
    memcpy(s, bytes, len);
    s[len] = '\0';
    return s;
}

static int equal(const uint8_t *a, size_t alen, const char *b, size_t blen)
{
    return alen == blen && memcmp(a, b, alen) == 0;
}

static char *slurp(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        perror(path);
        exit(2);
    }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *s = malloc((size_t)n + 1);
    if (fread(s, 1, (size_t)n, f) != (size_t)n)
        exit(2);
    s[n] = '\0';
    fclose(f);
    return s;
}

static void spill(const char *path, const void *bytes, size_t len)
{
    FILE *f = fopen(path, "wb");
    if (f == NULL || fwrite(bytes, 1, len, f) != len) {
        perror(path);
        exit(2);
    }
    fclose(f);
}

/* Parse bytes in a format: the code, and the output in *out. */
static int parse(const peghs_grammar *g, const char *input, size_t len, int format, uint8_t **out, size_t *olen)
{
    *out = NULL;
    *olen = 0;
    return peghs_parse(g, (const uint8_t *)input, len, format, out, olen);
}

/* An input that is not UTF-8 gives 2 and the position, in JSON and CBOR. */
static void invalid(const peghs_grammar *g, const char *input, size_t len, const char *what)
{
    static const char json[] = "{\"error\":\"invalid UTF-8\",\"offset\":1,\"line\":1,\"column\":2}";
    static const char cbor[] = "\xa4\x65" "error" "\x6d" "invalid UTF-8" "\x66" "offset" "\x01" "\x64" "line" "\x01"
                               "\x66" "column" "\x02";
    uint8_t *out;
    size_t olen;
    char buf[256];
    int code = parse(g, input, len, PEGHS_JSON, &out, &olen);
    snprintf(buf, sizeof buf, "I4: %s gives 2 and the position in JSON", what);
    check(code == 2 && equal(out, olen, json, sizeof json - 1), buf);
    peghs_free(out);
    code = parse(g, input, len, PEGHS_CBOR, &out, &olen);
    snprintf(buf, sizeof buf, "I4: %s gives 2 and the position in CBOR", what);
    check(code == 2 && equal(out, olen, cbor, sizeof cbor - 1), buf);
    peghs_free(out);
}

/* Load a request: the code, and the diagnostics in *d. */
static int load_request(const char *request, size_t len, uint8_t **d, size_t *dlen)
{
    peghs_grammar *g = NULL;
    *d = NULL;
    *dlen = 0;
    int code = peghs_grammar_load((const uint8_t *)request, len, &g, d, dlen);
    if (code == 0)
        peghs_grammar_free(g);
    return code;
}

static void reason(const char *request, size_t len, const char *expected, const char *what)
{
    uint8_t *d;
    size_t dlen;
    char buf[512];
    char json[256];
    int code = load_request(request, request != NULL && len == (size_t)-1 ? strlen(request) : len, &d, &dlen);
    snprintf(json, sizeof json, "{\"error\":\"%s\"}", expected);
    snprintf(buf, sizeof buf, "I12: %s gives 2 and %s", what, json);
    check(code == 2 && equal(d, dlen, json, strlen(json)), buf);
    peghs_free(d);
}

/* A request that peghs_grammar_load rejects with 1: the request and the
 * diagnostics go to DIR/NAME.request.json and DIR/NAME.diagnostics.json. */
static void rejected(const char *dir, const char *name, const char *grammar, const char *entry, const char *what)
{
    char *r = request_of(grammar, entry);
    uint8_t *d;
    size_t dlen;
    char path[4096];
    char buf[512];
    int code = load_request(r, strlen(r), &d, &dlen);
    snprintf(buf, sizeof buf, "I7: %s gives 1 and errors", what);
    char *text = cstr(d, dlen);
    check(code == 1 && dlen > 2 && d[0] == '[' && strstr(text, "\"severity\":\"error\"") != NULL, buf);
    free(text);
    snprintf(path, sizeof path, "%s/%s.request.json", dir, name);
    spill(path, r, strlen(r));
    snprintf(path, sizeof path, "%s/%s.diagnostics.json", dir, name);
    spill(path, d, dlen);
    peghs_free(d);
    free(r);
}

/* The deep input of I10, parsed on a thread with a stack of 256 KiB. */
struct deep {
    const peghs_grammar *g;
    int code;
};

static void *deep_parse(void *arg)
{
    struct deep *d = arg;
    size_t n = 100000;
    char *input = malloc(2 * n);
    memset(input, '(', n);
    memset(input + n, ')', n);
    uint8_t *out;
    size_t olen;
    d->code = parse(d->g, input, 2 * n, PEGHS_JSON, &out, &olen);
    peghs_free(out);
    free(input);
    return NULL;
}

static int boundary(const char *root, const char *loaddir)
{
    char path[4096];
    peghs_grammar *g = load(sum, NULL);
    uint8_t *out, *out2;
    size_t olen, olen2;
    int code, code2;

    /* The empty input, NULL or not. */
    code = parse(g, NULL, 0, PEGHS_JSON, &out, &olen);
    code2 = parse(g, "", 0, PEGHS_JSON, &out2, &olen2);
    check(code == 1 && code2 == 1 && olen == olen2 && memcmp(out, out2, olen) == 0,
          "I1, I3: an input of NULL and of length 0 gives 1, as one that is not NULL");
    peghs_free(out);
    peghs_free(out2);
    code = parse(g, NULL, 0, PEGHS_CBOR, &out, &olen);
    check(code == 1 && olen > 0, "I2, I3: an input of NULL and of length 0 gives 1 in CBOR");
    peghs_free(out);

    /* A byte order mark alone: the root from 0 to 0. */
    code = parse(g, "\xef\xbb\xbf", 3, PEGHS_JSON, &out, &olen);
    {
        const char *root_range = "{\"cst\":{\"type\":\"error\",\"kind\":\"ERROR\",\"label\":null,\"range\":{\"start\":{\"offset\":0,"
                                 "\"line\":1,\"column\":1},\"end\":{\"offset\":0,";
        check(code == 1 && olen > strlen(root_range) && memcmp(out, root_range, strlen(root_range)) == 0,
              "I1: a byte order mark alone gives 1 and a root from 0 to 0");
    }
    peghs_free(out);

    code = parse(g, "1+22+333", 8, PEGHS_JSON, &out, &olen);
    check(code == 0 && olen > 0 && out[olen - 1] == '}', "I3: 1+22+333 gives 0");
    peghs_free(out);
    code = parse(g, "1+", 2, PEGHS_JSON, &out, &olen);
    check(code == 1, "I3: 1+ gives 1");
    peghs_free(out);

    invalid(g, "1\xff", 2, "31 FF");
    invalid(g, "\xef\xbb\xbf" "1\xff", 5, "EF BB BF 31 FF");
    invalid(g, "1\xe3\x81", 3, "31 E3 81, a sequence cut at the end");

    /* I8: invalid arguments give -1 and write nothing. */
    uint8_t *sentinel = (uint8_t *)"sentinel";
    out = sentinel;
    olen = 7;
    check(peghs_parse(g, (const uint8_t *)"1", 1, PEGHS_JSON, NULL, &olen) == -1 && olen == 7, "I8: out NULL gives -1");
    check(peghs_parse(g, (const uint8_t *)"1", 1, PEGHS_JSON, &out, NULL) == -1 && out == sentinel, "I8: out_len NULL gives -1");
    check(peghs_parse(g, (const uint8_t *)"1", 1, 4, &out, &olen) == -1 && out == sentinel && olen == 7,
          "ADR 0135 I5: format 4 gives -1 and writes nothing");
    check(peghs_parse(g, (const uint8_t *)"1", 1, -1, &out, &olen) == -1 && out == sentinel && olen == 7,
          "ADR 0135 I5: format -1 gives -1 and writes nothing");
    check(peghs_parse(NULL, (const uint8_t *)"1", 1, PEGHS_JSON, &out, &olen) == -1 && out == sentinel && olen == 7,
          "I8: grammar NULL gives -1");
    check(peghs_parse(g, NULL, 1, PEGHS_JSON, &out, &olen) == -1 && out == sentinel && olen == 7,
          "I8: input NULL of length 1 gives -1");
    {
        peghs_grammar *sentinel_g = (peghs_grammar *)sentinel;
        peghs_grammar *gg = sentinel_g;
        uint8_t *d = sentinel;
        size_t dlen = 7;
        const char *r = "{\"grammar\":\"%module M\\nS <- 'a'\\n\"}";
        check(peghs_grammar_load((const uint8_t *)r, strlen(r), NULL, &d, &dlen) == -1 && d == sentinel && dlen == 7,
              "I8: grammar NULL gives -1");
        check(peghs_grammar_load((const uint8_t *)r, strlen(r), &gg, NULL, &dlen) == -1 && gg == sentinel_g && dlen == 7,
              "I8: diagnostics NULL gives -1");
        check(peghs_grammar_load((const uint8_t *)r, strlen(r), &gg, &d, NULL) == -1 && gg == sentinel_g && d == sentinel,
              "I8: diagnostics_len NULL gives -1");
        check(peghs_grammar_load(NULL, 1, &gg, &d, &dlen) == -1 && gg == sentinel_g && d == sentinel && dlen == 7,
              "I8: request NULL of length 1 gives -1");
    }
    peghs_free(NULL);
    peghs_grammar_free(NULL);
    check(1, "peghs_free(NULL) and peghs_grammar_free(NULL) do nothing");

    /* I12: requests that are not a JSON object of a grammar. */
    reason(NULL, 0, "the request is not JSON", "a request of NULL and of length 0");
    reason("", 0, "the request is not JSON", "an empty request");
    reason("not json", 8, "the request is not JSON", "a request that is not JSON");
    reason("{\"grammar\":\"\xff\"}", 15, "the request is not UTF-8", "a request that is not UTF-8");
    reason("{}", 2, "the request has no grammar", "a request without grammar");
    reason("[1]", 3, "the request has no grammar", "a request that is an array");
    reason("{\"grammar\":1}", 13, "grammar is not a string", "a grammar that is not a string");
    reason("{\"grammar\":\"%module M\\nS <- 'a'\\n\",\"entry\":1}", (size_t)-1, "entry is not a string or null",
           "an entry that is not a string");
    reason("{\"grammar\":\"%module M\\nS <- 'a'\\n\",\"imports\":[]}", (size_t)-1, "imports is not an object of strings",
           "imports that is not an object");

    /* An entry of null, and members that are not read. */
    {
        const char *r = "{\"grammar\":\"%module M\\nS <- 'a'\\n\",\"entry\":null,\"input\":1,\"predicates\":\"all\"}";
        uint8_t *d;
        size_t dlen;
        check(load_request(r, strlen(r), &d, &dlen) == 0 && equal(d, dlen, "[]", 2),
              "an entry of null and members that are not read give 0 and no warnings");
        peghs_free(d);
    }

    /* I6: Link.hpeg has one predicate to ignore. */
    {
        snprintf(path, sizeof path, "%s/packages/peg-codegen/test/fixtures/Link.hpeg", root);
        char *link = slurp(path);
        char *r = request_of(link, NULL);
        uint8_t *d;
        size_t dlen;
        int c = load_request(r, strlen(r), &d, &dlen);
        char *text = cstr(d, dlen);
        int warnings = 0;
        for (const char *p = text; (p = strstr(p, "\"severity\":\"warning\"")) != NULL; p++)
            warnings++;
        check(c == 0 && warnings == 1 && strstr(text, "\"severity\":\"error\"") == NULL,
              "I6: Link.hpeg gives 0 and one warning");
        printf("   %s\n", text);
        free(text);
        peghs_free(d);
        free(r);
        free(link);
    }

    /* I5: Indent.hpeg has no predicates to ignore, and parses its input. */
    {
        snprintf(path, sizeof path, "%s/packages/peg-codegen/test/fixtures/Indent.hpeg", root);
        char *indent = slurp(path);
        snprintf(path, sizeof path, "%s/packages/peg-clib/test/inputs/Indent/accepted.txt", root);
        char *input = slurp(path);
        char *r = request_of(indent, NULL);
        peghs_grammar *ig = NULL;
        uint8_t *d = NULL;
        size_t dlen = 0;
        int c = peghs_grammar_load((const uint8_t *)r, strlen(r), &ig, &d, &dlen);
        int pc = -9;
        if (c == 0) {
            pc = parse(ig, input, strlen(input), PEGHS_JSON, &out, &olen);
            peghs_free(out);
            peghs_grammar_free(ig);
        }
        check(c == 0 && equal(d, dlen, "[]", 2) && pc == 0, "I5: Indent.hpeg gives 0 and no warnings, and its input gives 0");
        peghs_free(d);
        free(r);
        free(input);
        free(indent);
    }

    /* I7: the requests rejected with 1. */
    rejected(loaddir, "no-module", "Sum <- Num ('+' Num)*\nNum <- $[0-9]+\n", NULL, "a grammar without %module");
    rejected(loaddir, "not-entry", sum, "Num", "an entry that is not in %entry");
    rejected(loaddir, "undefined-rule", "%module M\nS <- T !{ isKeyword t }\n", NULL, "a grammar with an undefined rule");

    /* I10: the nested input on a thread with a stack of 256 KiB. */
    {
        peghs_grammar *paren = load("%module M\nS <- '(' S ')' / ''\n", NULL);
        pthread_attr_t attr;
        pthread_t t;
        struct deep d = {paren, -9};
        pthread_attr_init(&attr);
        pthread_attr_setstacksize(&attr, 256 * 1024);
        if (pthread_create(&t, &attr, deep_parse, &d) != 0) {
            perror("pthread_create");
            return 1;
        }
        pthread_join(t, NULL);
        check(d.code == 0, "I10: 100,000 nested parentheses on a stack of 256 KiB give 0");
        peghs_grammar_free(paren);
    }

    peghs_grammar_free(g);
    return failures == 0 ? 0 : 1;
}

/* I9: eight threads make the first calls at once, each loading the two
 * grammars, and then parse with the grammars of the first thread. */
#define THREADS 8
#define ROUNDS 50

static const char *inputs[] = {"1+22+333", "1+", "", "((()))", "(()", "\xef\xbb\xbf\x31"};
#define INPUTS (sizeof inputs / sizeof inputs[0])

/* The FNV-1a hash of a result and its code. */
static uint64_t hash(int code, const uint8_t *bytes, size_t len)
{
    uint64_t h = 14695981039346656037ULL ^ (uint64_t)(code + 8);
    h *= 1099511628211ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= bytes[i];
        h *= 1099511628211ULL;
    }
    return h;
}

struct worker {
    peghs_grammar *g[2];
    uint64_t result[2][INPUTS][2];
    int same;
};

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cond = PTHREAD_COND_INITIALIZER;
static int arrived = 0;
static int generation = 0;
static struct worker workers[THREADS];

static void barrier(void)
{
    pthread_mutex_lock(&lock);
    int gen = generation;
    if (++arrived == THREADS) {
        arrived = 0;
        generation++;
        pthread_cond_broadcast(&cond);
    } else {
        while (gen == generation)
            pthread_cond_wait(&cond, &lock);
    }
    pthread_mutex_unlock(&lock);
}

static const char *paren_grammar = "%module M\nS <- '(' S ')' / ''\n";

static uint64_t result_of(const peghs_grammar *g, size_t i, int f)
{
    uint8_t *out;
    size_t olen;
    int code = parse(g, inputs[i], strlen(inputs[i]), f, &out, &olen);
    uint64_t h = hash(code, out, olen);
    peghs_free(out);
    return h;
}

static void *work(void *arg)
{
    struct worker *w = arg;
    barrier();
    /* The first calls of the process, at once in every thread. */
    w->g[0] = load(sum, NULL);
    w->g[1] = load(paren_grammar, NULL);
    barrier();
    w->same = 1;
    for (int round = 0; round < ROUNDS; round++)
        for (int k = 0; k < 2; k++)
            for (size_t i = 0; i < INPUTS; i++)
                for (int f = 0; f < 2; f++) {
                    /* The grammars of this thread, or those of the first one. */
                    uint64_t h = result_of(round % 2 == 0 ? w->g[k] : workers[0].g[k], i, f);
                    if (round == 0)
                        w->result[k][i][f] = h;
                    else if (h != w->result[k][i][f])
                        w->same = 0;
                }
    barrier();
    return NULL;
}

static int threads(void)
{
    pthread_t ts[THREADS];
    for (int t = 0; t < THREADS; t++)
        if (pthread_create(&ts[t], NULL, work, &workers[t]) != 0) {
            perror("pthread_create");
            return 1;
        }
    for (int t = 0; t < THREADS; t++)
        pthread_join(ts[t], NULL);
    /* The results of one thread. */
    peghs_grammar *g[2] = {load(sum, NULL), load(paren_grammar, NULL)};
    int same = 1;
    for (int t = 0; t < THREADS; t++) {
        same = same && workers[t].same;
        for (int k = 0; k < 2; k++)
            for (size_t i = 0; i < INPUTS; i++)
                for (int f = 0; f < 2; f++)
                    same = same && workers[t].result[k][i][f] == result_of(g[k], i, f);
    }
    check(same, "I9: eight threads that call at once, with two grammars, get the results of one thread");
    for (int t = 0; t < THREADS; t++)
        for (int k = 0; k < 2; k++)
            peghs_grammar_free(workers[t].g[k]);
    peghs_grammar_free(g[0]);
    peghs_grammar_free(g[1]);
    return failures == 0 ? 0 : 1;
}

static void on_sigint(int sig)
{
    (void)sig;
}

/* I14: the handler of SIGINT is the one before the first call. */
static int sigint(void)
{
    struct sigaction before, after;
    memset(&before, 0, sizeof before);
    before.sa_handler = on_sigint;
    sigemptyset(&before.sa_mask);
    sigaction(SIGINT, &before, NULL);
    peghs_grammar *g = load(sum, NULL);
    uint8_t *out;
    size_t olen;
    parse(g, "1+2", 3, PEGHS_JSON, &out, &olen);
    peghs_free(out);
    peghs_grammar_free(g);
    sigaction(SIGINT, NULL, &after);
    check(after.sa_handler == on_sigint, "I14: the handler of SIGINT is the same after the first call");
    return failures == 0 ? 0 : 1;
}

int main(int argc, char **argv)
{
    if (argc == 4 && strcmp(argv[1], "boundary") == 0)
        return boundary(argv[2], argv[3]);
    if (argc == 2 && strcmp(argv[1], "threads") == 0)
        return threads();
    if (argc == 2 && strcmp(argv[1], "sigint") == 0)
        return sigint();
    if (argc == 2 && strcmp(argv[1], "version") == 0) {
        printf("%s\n", peghs_version());
        return 0;
    }
    fprintf(stderr, "usage: %s boundary ROOT LOAD | threads | sigint | version\n", argv[0]);
    return 2;
}
