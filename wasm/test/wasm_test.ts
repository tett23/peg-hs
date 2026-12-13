// Tests of the wasm reactor (ADR 0078, ADR 0079), with a WASI that has only
// the functions of the import contract, as the page has.
//
//   PEG_HS_WASM=peg-hs.wasm PEG_HS_WASM_RAW=raw.wasm PEG_HS=/path/to/peg-hs \
//     deno test --allow-read --allow-write --allow-env --allow-run wasm/test
//
// PEG_HS_WASM is the wasm of scripts/build-wasm.sh, PEG_HS_WASM_RAW the one
// that wasm32-wasi-cabal built before the stubs were merged, and PEG_HS the
// native peg-hs to compare with.

// The assertions are written here, so that the tests need no packages.
const assert = (ok: boolean, message = "assertion failed"): void => {
  if (!ok) throw new Error(message);
};

// Equality of JSON values: the values compared here come from JSON.
const assertEquals = (actual: unknown, expected: unknown, message = ""): void => {
  const a = JSON.stringify(actual);
  const e = JSON.stringify(expected);
  if (a !== e) throw new Error(`${message}${message === "" ? "" : ": "}expected ${e.slice(0, 2000)}, got ${a.slice(0, 2000)}`);
};

const root = new URL("../../", import.meta.url).pathname;

const env = (name: string): string => {
  const v = Deno.env.get(name);
  if (v === undefined || v === "") throw new Error(`set ${name}`);
  return v;
};

// The import contract of ADR 0078.
const allowed = [
  "args_get",
  "args_sizes_get",
  "environ_get",
  "environ_sizes_get",
  "clock_time_get",
  "clock_res_get",
  "random_get",
  "fd_write",
  "proc_exit",
];

// The export table of ADR 0078.
// parse is the one of ADR 0090.
const exportNames = ["memory", "_initialize", "hs_init", "malloc", "free", "analyze", "format", "parse"];

const ESUCCESS = 0;
const EBADF = 8;

type Exports = {
  memory: WebAssembly.Memory;
  _initialize: () => void;
  hs_init: (argc: number, argv: number) => void;
  malloc: (n: number) => number;
  free: (p: number) => void;
  analyze: (p: number, n: number) => number;
  format: (p: number, n: number) => number;
  parse: (p: number, n: number) => number;
};

type Name = "analyze" | "format" | "parse";

type Reactor = {
  exports: Exports;
  // The bytes of a response, and a response read as UTF-8 (ADR 0112).
  callBytes: (name: Name, request: Uint8Array) => Uint8Array;
  call: (name: Name, request: Uint8Array) => string;
  // The milliseconds from reading the bytes to the end of hs_init.
  startup: number;
};

// A WASI of the functions of the contract only: no arguments, no
// environment, the clocks, random bytes, and writes to stdout and stderr.
const wasi = (memory: () => WebAssembly.Memory) => {
  const view = () => new DataView(memory().buffer);
  const sizes = (count: number, size: number) => {
    view().setUint32(count, 0, true);
    view().setUint32(size, 0, true);
    return ESUCCESS;
  };
  const functions: Record<string, (...args: never[]) => number> = {
    args_get: () => ESUCCESS,
    args_sizes_get: sizes,
    environ_get: () => ESUCCESS,
    environ_sizes_get: sizes,
    clock_time_get: (_id: number, _precision: bigint, out: number) => {
      view().setBigUint64(out, BigInt(Math.round(performance.timeOrigin + performance.now())) * 1000000n, true);
      return ESUCCESS;
    },
    clock_res_get: (_id: number, out: number) => {
      view().setBigUint64(out, 1000n, true);
      return ESUCCESS;
    },
    random_get: (buf: number, len: number) => {
      crypto.getRandomValues(new Uint8Array(memory().buffer, buf, len));
      return ESUCCESS;
    },
    fd_write: (fd: number, iovs: number, count: number, written: number) => {
      if (fd !== 1 && fd !== 2) return EBADF;
      let total = 0;
      for (let i = 0; i < count; i++) {
        const p = view().getUint32(iovs + 8 * i, true);
        const n = view().getUint32(iovs + 8 * i + 4, true);
        const text = new TextDecoder().decode(new Uint8Array(memory().buffer, p, n));
        (fd === 1 ? Deno.stdout : Deno.stderr).writeSync(new TextEncoder().encode(text));
        total += n;
      }
      view().setUint32(written, total, true);
      return ESUCCESS;
    },
    proc_exit: (code: number) => {
      throw new Error(`proc_exit(${code})`);
    },
  };
  return functions;
};

const load = (): Reactor => {
  const t0 = performance.now();
  const module = new WebAssembly.Module(Deno.readFileSync(env("PEG_HS_WASM")));
  let memory: WebAssembly.Memory | undefined;
  const instance = new WebAssembly.Instance(module, {
    wasi_snapshot_preview1: wasi(() => memory!),
  });
  const exports = instance.exports as unknown as Exports;
  memory = exports.memory;
  exports._initialize();
  exports.hs_init(0, 0);
  const startup = performance.now() - t0;
  const callBytes = (name: Name, request: Uint8Array) => {
    const p = exports.malloc(request.length);
    new Uint8Array(exports.memory.buffer, p, request.length).set(request);
    const r = exports[name](p, request.length);
    // The request is copied before the function returns (ADR 0078).
    exports.free(p);
    const n = new DataView(exports.memory.buffer).getUint32(r, true);
    const bytes = new Uint8Array(exports.memory.buffer, r + 4, n).slice();
    exports.free(r);
    return bytes;
  };
  const call = (name: Name, request: Uint8Array) => new TextDecoder("utf-8", { fatal: true }).decode(callBytes(name, request));
  return { exports, callBytes, call, startup };
};

const reactor = load();

type Diagnostic = { severity: string; line: number; column: number; message: string };
type Node = { kind: string; line: number | null; column: number | null; text: string | null; children: Node[] };
type Analysis = { diagnostics: Diagnostic[]; ast: Node | null; types: string | null; module: string | null };
type Formatted = { text: string | null; diagnostics: Diagnostic[] };

const encode = (v: unknown) => new TextEncoder().encode(JSON.stringify(v));
const analyze = (request: Record<string, unknown>): Analysis => JSON.parse(reactor.call("analyze", encode(request)));
const format = (grammar: string): Formatted => JSON.parse(reactor.call("format", encode({ grammar })));
const read = (path: string) => Deno.readTextFileSync(root + path);

const calcGenerated = [
  "%module Calc.Generated",
  "",
  "Expr <- Expr '+' Sp Term @Add",
  "     / Term",
  "",
  "Term <- Term '*' Sp Atom @Mul",
  "     / Atom",
  "",
  "Atom <- Num",
  "     / '(' Sp Expr ')' Sp",
  "",
  "Num <- $[0-9]+ Sp",
  "",
  "Sp <- ' '*",
  "",
].join("\n");

// The grammar files under a directory of the repository, without the test
// data of the conformance tests.
const grammarsUnder = (dir: string, ext: string): string[] =>
  [...Deno.readDirSync(root + dir)]
    .map((e) => ({ e, path: `${dir}/${e.name}` }))
    .sort((a, b) => (a.path < b.path ? -1 : 1))
    .flatMap(({ e, path }) =>
      e.isDirectory ? (e.name === "data" ? [] : grammarsUnder(path, ext)) : path.endsWith(ext) ? [path] : []
    );

const grammars = [
  ...grammarsUnder("conformance", ".hpeg"),
  ...grammarsUnder("packages/peg-codegen/test/fixtures", ".hpeg"),
  ...grammarsUnder("packages/peg-codegen/test/explicit", ".txt"),
];

// Run the native peg-hs in a fresh directory with the grammar at source;
// the file it writes at output, or null when it fails.
const native = async (args: (source: string) => string[], source: string, output: string, grammar: Uint8Array) => {
  const dir = await Deno.makeTempDir({ prefix: "peg-wasm-test" });
  try {
    for (const p of [source, output]) {
      const d = p.split("/").slice(0, -1).join("/");
      if (d !== "") await Deno.mkdir(`${dir}/${d}`, { recursive: true });
    }
    await Deno.writeFile(`${dir}/${source}`, grammar);
    const r = await new Deno.Command(env("PEG_HS"), { args: args(source), cwd: dir, stdout: "null", stderr: "null" }).output();
    return r.success ? await Deno.readTextFile(`${dir}/${output}`) : null;
  } finally {
    await Deno.remove(dir, { recursive: true });
  }
};

Deno.test("the imports are those of the contract", () => {
  const module = new WebAssembly.Module(Deno.readFileSync(env("PEG_HS_WASM")));
  const imports = WebAssembly.Module.imports(module);
  for (const i of imports) {
    assertEquals(i.module, "wasi_snapshot_preview1", `${i.module}.${i.name}`);
    assert(allowed.includes(i.name), `${i.name} is not in the contract`);
  }
});

Deno.test("the exports are those of the table", () => {
  const module = new WebAssembly.Module(Deno.readFileSync(env("PEG_HS_WASM")));
  assertEquals(WebAssembly.Module.exports(module).map((e) => e.name).sort(), [...exportNames].sort());
});

Deno.test("wasm/stubs.wat stubs the imports of the build outside the contract", () => {
  const raw = new WebAssembly.Module(Deno.readFileSync(env("PEG_HS_WASM_RAW")));
  const outside = WebAssembly.Module.imports(raw)
    .filter((i) => !allowed.includes(i.name))
    .map((i) => `${i.module}.${i.name}`)
    .sort();
  const stubs = [...read("wasm/stubs.wat").matchAll(/\(export "([^"]+)"\)/g)]
    .map((m) => `wasi_snapshot_preview1.${m[1]}`)
    .sort();
  assertEquals(stubs, outside);
});

Deno.test("JsonGenerated.hpeg has no diagnostics and generates data Value", () => {
  const t0 = performance.now();
  const r = analyze({ grammar: read("conformance/bench/JsonGenerated.hpeg") });
  const ms = performance.now() - t0;
  assertEquals(r.diagnostics, []);
  assert(r.types!.includes("data Value"));
  assert(r.module !== null);
  console.log(`load to the end of hs_init: ${reactor.startup.toFixed(1)} ms; analyze of JsonGenerated.hpeg: ${ms.toFixed(1)} ms`);
});

Deno.test("the README grammar generates data Expr", () => {
  const r = analyze({ grammar: calcGenerated });
  assertEquals(r.diagnostics, []);
  assert(r.types!.includes("data Expr = Add Expr Term | Expr2 Term"));
});

Deno.test("an undefined rule is an error at the reference", () => {
  const r = analyze({ grammar: "%module A\n\nS <- 'a' T\n" });
  assertEquals(r.diagnostics, [{ severity: "error", line: 3, column: 10, message: "undefined rule T" }]);
  assert(r.ast !== null);
  assert(r.types !== null);
  assertEquals(r.module, null);
});

Deno.test("a syntax error has no ast, types or module", () => {
  const r = analyze({ grammar: "%module A\n\nS <- ('a'\n" });
  assertEquals([r.ast, r.types, r.module], [null, null, null]);
  assertEquals(r.diagnostics.length, 1);
  assertEquals(r.diagnostics[0].severity, "error");
  assert(r.diagnostics[0].line > 0 && r.diagnostics[0].column > 0);
});

Deno.test("a label that may reject valid input is a warning, and the module is generated", () => {
  const r = analyze({ grammar: "%module A\nS <- 'a' ('b' ^l) { () } / 'a' 'c' { () }\n" });
  assertEquals(r.diagnostics, [{
    severity: "warning",
    line: 2,
    column: 11,
    message: "the label l may reject valid input: where it fails, the alternative at 2:28 can match",
  }]);
  assert(r.module !== null);
});

// The three tests below are those of wasm/test/Main.hs, for the wasm
// (ADR 0081).
Deno.test("an error of a template body notes the call", () => {
  const r = analyze({ grammar: "%module A\n\nS <- T<'a'>\n\nT<p> :: ()\nT<p> <- p U\n" });
  assertEquals(r.diagnostics.length, 1);
  assertEquals(r.diagnostics[0].severity, "error");
  const m = r.diagnostics[0].message;
  assert(m.includes("undefined rule U") && m.includes("3:6"), m);
  assertEquals(r.module, null);
});

Deno.test("an empty types for a grammar without generated types", () => {
  assertEquals(analyze({ grammar: "%module A\nS <- 'a'\n" }).types, "");
});

Deno.test("a column counts code points, a tab as one", () => {
  const r = analyze({ grammar: "%module A\n\n数式 <-\t'a' T\n" });
  assertEquals(r.diagnostics, [{ severity: "error", line: 3, column: 11, message: "undefined rule T" }]);
});

Deno.test("non-ASCII names and comments come back as written", () => {
  const grammar = "%module A\n\n# 数式の文法\n数式 <- 項 ('+' 項)*\n\n項 <- [0-9]+\n";
  const r = analyze({ grammar });
  assertEquals(r.diagnostics, []);
  assertEquals(r.ast!.children.filter((c) => c.kind === "Rule").map((c) => c.text), ["数式", "項"]);
  assert(format(grammar).text!.includes("# 数式の文法"));
  assert(r.module!.includes("数式"));
});

Deno.test("the names of the files default as in peg-hs gen", async () => {
  const bytes = new TextEncoder().encode(calcGenerated);
  assertEquals(analyze({ grammar: calcGenerated }).module, await native((s) => ["gen", s], "Grammar.hpeg", "Grammar.hs", bytes));
  assertEquals(
    analyze({ grammar: calcGenerated, sourceName: "grammar/Calc.hpeg" }).module,
    await native((s) => ["gen", s], "grammar/Calc.hpeg", "grammar/Calc.hs", bytes),
  );
});

for (const file of grammars) {
  for (const debugEntry of [false, true]) {
    Deno.test(`the module of ${file}${debugEntry ? " --debug-entry" : ""} is the one of peg-hs gen`, async () => {
      const bytes = Deno.readFileSync(root + file);
      const name = file.split("/").pop()!;
      const base = name.replace(/\.[^.]*$/, "");
      const source = `grammar/${name}`;
      const output = `src/${base}.hs`;
      const expected = await native(
        (s) => ["gen", s, "-o", output, ...(debugEntry ? ["--debug-entry"] : [])],
        source,
        output,
        bytes,
      );
      const r = analyze({ grammar: new TextDecoder().decode(bytes), sourceName: source, outputName: output, debugEntry });
      assert(expected !== null || r.diagnostics.some((d) => d.severity === "error"));
      assertEquals(r.module, expected);
    });
  }
  Deno.test(`the format of ${file} is the one of peg-hs fmt`, async () => {
    const bytes = Deno.readFileSync(root + file);
    const expected = await native((s) => ["fmt", s], "G.hpeg", "G.hpeg", bytes);
    assertEquals(format(new TextDecoder().decode(bytes)).text, expected);
  });
}

// The cases of the native tests (wasm/test/golden/parse.jsonl), one JSON
// object per line: the wasm gives the same responses (ADR 0090).
for (const line of read("wasm/test/golden/parse.jsonl").split("\n").filter((l) => l !== "")) {
  const c = JSON.parse(line) as { name: string; request: unknown; response: unknown };
  Deno.test(`parse: ${c.name}`, () => {
    assertEquals(JSON.parse(reactor.call("parse", encode(c.request))), c.response);
  });
}

Deno.test("ADR 0096: analyze and parse name the root file of a template call", () => {
  const grammar = "%module M\n%import lex/Lib.hpeg\n\nS :: Int\nS <- O<'a'>\n";
  const imports = { "lex/Lib.hpeg": "%library\n\nO<p> :: Int\n\nO<p> <- p\n" };
  for (const name of ["analyze", "parse"] as const) {
    const request = { grammar, imports, sourceName: "g/Tmpl.hpeg", ...(name === "parse" ? { input: "a" } : {}) };
    const result = JSON.parse(reactor.call(name, encode(request)));
    assertEquals(result.diagnostics, [{
      severity: "error",
      line: 5,
      column: 9,
      message: "an alternative without an action must have exactly one element with a value, but it has none (in the template O, expanded at g/Tmpl.hpeg:5:6)",
      file: "lex/Lib.hpeg",
    }]);
  }
});

Deno.test("parse of a request without input gets only an error", () => {
  assertEquals(Object.keys(JSON.parse(reactor.call("parse", encode({ grammar: "%module A\nS <- 'a'\n" })))), ["error"]);
});

Deno.test("100 alternating calls of analyze and format give the same responses", () => {
  const grammar = encode({ grammar: read("conformance/json/Json.hpeg") });
  const first = [reactor.call("analyze", grammar), reactor.call("format", grammar)];
  for (let i = 0; i < 100; i++) {
    assertEquals(reactor.call(i % 2 === 0 ? "analyze" : "format", grammar), first[i % 2]);
  }
});

Deno.test("a request that is not UTF-8 gets only an error, and the wasm still works", () => {
  for (const name of ["analyze", "format"] as const) {
    const bad = new Uint8Array([...new TextEncoder().encode('{"grammar": "'), 0xff, 0xfe, ...new TextEncoder().encode('"}')]);
    const r = JSON.parse(reactor.call(name, bad));
    assertEquals(Object.keys(r), ["error"]);
    assertEquals(typeof r.error, "string");
  }
  assertEquals(analyze({ grammar: calcGenerated }).diagnostics, []);
});

// The fixes of the security audit of 2026-11-07 (ADR 0080).

// Call a function with a request and a length that may not be its length.
const callWithLength = (name: Name, request: Uint8Array, length: number): string => {
  const ex = reactor.exports;
  const p = ex.malloc(request.length);
  new Uint8Array(ex.memory.buffer, p, request.length).set(request);
  const r = ex[name](p, length | 0);
  ex.free(p);
  const n = new DataView(ex.memory.buffer).getUint32(r, true);
  const text = new TextDecoder("utf-8", { fatal: true }).decode(new Uint8Array(ex.memory.buffer, r + 4, n));
  ex.free(r);
  return text;
};

Deno.test("a length outside the memory gets only an error, and the wasm still works (SEC-07)", () => {
  const request = encode({ grammar: calcGenerated });
  for (const name of ["analyze", "format"] as const) {
    // The address is that of the next block of malloc, as in callWithLength.
    const probe = reactor.exports.malloc(request.length);
    reactor.exports.free(probe);
    const beyond = reactor.exports.memory.buffer.byteLength - probe + 1;
    for (const length of [-1, 0x7fffffff, beyond]) {
      assertEquals(JSON.parse(callWithLength(name, request, length)), { error: "the request is outside the memory" }, `${name} ${length}`);
    }
  }
  assertEquals(analyze({ grammar: calcGenerated }).diagnostics, []);
  assert(format(calcGenerated).text !== null);
});

Deno.test("a grammar of 257 levels gets a diagnostic, and a request of 257 levels an error (SEC-06)", () => {
  const grammar = `%module A\nS <- ${"(".repeat(257)}'a'${")".repeat(257)}\n`;
  const expected = [{ severity: "error", line: 2, column: 262, message: "the expression nests deeper than 256" }];
  assertEquals(analyze({ grammar }).diagnostics, expected);
  assertEquals(format(grammar).diagnostics, expected);
  const deep = new TextEncoder().encode(`{"grammar": ${"[".repeat(257)}${"]".repeat(257)}}`);
  for (const name of ["analyze", "format"] as const) {
    assertEquals(Object.keys(JSON.parse(reactor.call(name, deep))), ["error"]);
  }
});

// The output formats of parse (ADR 0112) ------------------------------------------

type ParseRequest = { grammar: string; input: string; entry?: string };

// Run the native peg-hs parse --interpret with a format on the request put
// in files: the exit code, the standard output and the standard error.
const interpretNative = async (format: string, r: ParseRequest) => {
  const dir = await Deno.makeTempDir({ prefix: "peg-wasm-test" });
  try {
    await Deno.writeTextFile(`${dir}/G.hpeg`, r.grammar);
    await Deno.writeTextFile(`${dir}/input.txt`, r.input);
    const args = ["parse", "--interpret", "--format", format, ...(r.entry === undefined ? [] : ["--entry", r.entry]), "G.hpeg", "input.txt"];
    const o = await new Deno.Command(env("PEG_HS"), { args, cwd: dir, stdout: "piped", stderr: "piped" }).output();
    return { code: o.code, stdout: o.stdout, stderr: o.stderr };
  } finally {
    await Deno.remove(dir, { recursive: true });
  }
};

const utf8 = (s: string) => new TextEncoder().encode(s);
const concat = (...parts: Uint8Array[]) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let i = 0;
  for (const p of parts) {
    out.set(p, i);
    i += p.length;
  }
  return out;
};
const chomp = (b: Uint8Array) => (b.length > 0 && b[b.length - 1] === 0x0a ? b.slice(0, -1) : b);
const assertBytes = (actual: Uint8Array, expected: Uint8Array, message = "") =>
  assertEquals(Array.from(actual), Array.from(expected), message);
// The CBOR of "diagnostics" and "result" (ADR 0112).
const cborDiagnostics = concat(new Uint8Array([0x6b]), utf8("diagnostics"));
const cborResult = concat(new Uint8Array([0x66]), utf8("result"));

const formatGrammar = "%module M\n%entry A\nS <- x:A 'b'\nA <- 'a'\n";
const formatCases: [string, ParseRequest][] = [
  ["an accepted input", { grammar: formatGrammar, input: "ab" }],
  ["a rejected input", { grammar: formatGrammar, input: "ac" }],
  ["a rule of %entry", { grammar: formatGrammar, input: "a", entry: "A" }],
  ["an input outside ASCII", { grammar: "%module M\nS <- 'あ' 'い'\n", input: "あい" }],
];

for (const [name, r] of formatCases) {
  Deno.test(`ADR 0112 I1: parse with no format, null and tree, ${name}`, () => {
    const without = reactor.callBytes("parse", encode(r));
    assertBytes(reactor.callBytes("parse", encode({ ...r, format: null })), without);
    assertBytes(reactor.callBytes("parse", encode({ ...r, format: "tree" })), without);
  });
  Deno.test(`ADR 0112 I2: parse with json is peg-hs parse --format json, ${name}`, async () => {
    const out = await interpretNative("json", r);
    assertBytes(
      reactor.callBytes("parse", encode({ ...r, format: "json" })),
      concat(utf8('{"diagnostics":[],"result":'), chomp(out.stdout), utf8("}")),
    );
  });
  Deno.test(`ADR 0112 I3: parse with cbor is peg-hs parse --format cbor, ${name}`, async () => {
    const out = await interpretNative("cbor", r);
    const bytes = reactor.callBytes("parse", encode({ ...r, format: "cbor" }));
    assertEquals(bytes[0], 0xa2);
    assertBytes(bytes, concat(new Uint8Array([0xa2]), cborDiagnostics, new Uint8Array([0x80]), cborResult, out.stdout));
  });
  Deno.test(`ADR 0112 I4: parse with cst is peg-hs parse --format cst, ${name}`, async () => {
    const out = await interpretNative("cst", r);
    const decode = (b: Uint8Array) => new TextDecoder("utf-8", { fatal: true }).decode(b);
    const expected = out.code === 0
      ? { diagnostics: [], output: decode(out.stdout), message: null }
      : { diagnostics: [], output: null, message: decode(chomp(out.stderr)) };
    assertEquals(JSON.parse(reactor.call("parse", encode({ ...r, format: "cst" }))), expected);
  });
}

Deno.test("ADR 0112 I5: with diagnostics, the formats have the diagnostics of tree and no result", () => {
  const r = { grammar: "%module M\nS <- T\n", input: "a" };
  const tree = JSON.parse(reactor.call("parse", encode(r)));
  assert(tree.diagnostics.length > 0);
  assertEquals(JSON.parse(reactor.call("parse", encode({ ...r, format: "json" }))), { diagnostics: tree.diagnostics, result: null });
  assertEquals(JSON.parse(reactor.call("parse", encode({ ...r, format: "cst" }))), {
    diagnostics: tree.diagnostics,
    output: null,
    message: null,
  });
  const bytes = reactor.callBytes("parse", encode({ ...r, format: "cbor" }));
  assertEquals(bytes[0], 0xa2);
  assertEquals(bytes[bytes.length - 1], 0xf6);
});

Deno.test("ADR 0112 I6: a format that is not one of the four is a JSON error", () => {
  for (const format of ["yaml", 1]) {
    assertEquals(JSON.parse(reactor.call("parse", encode({ grammar: formatGrammar, input: "ab", format }))), {
      error: "format is not one of tree, cst, json or cbor",
    });
  }
});

Deno.test("ADR 0112 I7, I8: an error of a cbor request is a CBOR map, and the wasm still works", () => {
  const bytes = reactor.callBytes("parse", encode({ grammar: formatGrammar, format: "cbor" }));
  const message = utf8("the request has no input");
  // A text string of 24 to 255 bytes has the head 0x78 and its length.
  assertEquals(message.length, 24);
  assertBytes(bytes, concat(new Uint8Array([0xa1, 0x65]), utf8("error"), new Uint8Array([0x78, message.length]), message));
  assertEquals(reactor.callBytes("parse", utf8("not json"))[0], 0x7b);
  assertEquals(JSON.parse(reactor.call("parse", encode({ grammar: formatGrammar, input: "ab" }))).accepted, true);
});

// The results of libpeghs that scripts/test-peghs.sh fixes in
// packages/peg-clib/test/expected/ (ADR 0113, T4): one line per grammar,
// entry and input, of the path of the grammar, the entry (- for the start
// rule), the path of the input, the code of peghs_parse, the JSON and the
// CBOR in hex, separated by tabs.
const expectedDir = "packages/peg-clib/test/expected";
const expectedLines = [...Deno.readDirSync(root + expectedDir)]
  .filter((e) => e.isFile && e.name.endsWith(".tsv"))
  .map((e) => e.name)
  .sort()
  .flatMap((name) => read(`${expectedDir}/${name}`).split("\n").filter((l) => l !== "").map((l) => [name, l.split("\t")] as const));

const hexBytes = (h: string) => new Uint8Array((h.match(/../g) ?? []).map((b) => parseInt(b, 16)));

Deno.test("ADR 0113 I11: parse with \"predicates\": \"ignore\" has the result of libpeghs", () => {
  let compared = 0;
  for (const [file, [grammarPath, entry, inputPath, code, json, cbor]] of expectedLines) {
    const bytes = Deno.readFileSync(root + inputPath);
    // An input with a byte order mark, or that is not UTF-8, is not a string of the request.
    if (code === "2" || (bytes[0] === 0xef && bytes[1] === 0xbb && bytes[2] === 0xbf)) continue;
    const r = {
      grammar: read(grammarPath),
      input: new TextDecoder("utf-8", { fatal: true }).decode(bytes),
      ...(entry === "-" ? {} : { entry }),
      predicates: "ignore",
    };
    const where = `${file}: ${entry} ${inputPath}`;
    const response = reactor.call("parse", encode({ ...r, format: "json" }));
    const at = response.indexOf(',"result":');
    assert(at > 0 && response.endsWith("}"), `${where}: ${response.slice(0, 200)}`);
    assertEquals(response.slice(at + ',"result":'.length, -1), json, where);
    const expected = hexBytes(cbor);
    const out = reactor.callBytes("parse", encode({ ...r, format: "cbor" }));
    assertBytes(out.slice(out.length - expected.length), expected, where);
    assertBytes(out.slice(out.length - expected.length - cborResult.length, out.length - expected.length), cborResult, where);
    compared++;
  }
  assert(compared >= 100, `only ${compared} results compared`);
});

Deno.test("ADR 0113 I7: the errors of peghs_grammar_load are the diagnostics of parse", () => {
  // scripts/test-peghs.sh fixes the requests that peghs_grammar_load
  // rejects with 1, and the diagnostics that it writes for them.
  const dir = `${expectedDir}/load`;
  const names = [...Deno.readDirSync(root + dir)].map((e) => e.name).filter((n) => n.endsWith(".request.json")).sort();
  assert(names.length > 0);
  for (const name of names) {
    const request = JSON.parse(read(`${dir}/${name}`));
    const diagnostics = read(`${dir}/${name.replace(".request.json", ".diagnostics.json")}`);
    const response = JSON.parse(reactor.call("parse", encode({ ...request, input: "", predicates: "ignore", format: "json" })));
    assertEquals(response.diagnostics, JSON.parse(diagnostics), name);
  }
});

Deno.test("ADR 0113 I13: predicates that is not \"ignore\" or null is an error", () => {
  for (const predicates of ["all", true]) {
    assertEquals(JSON.parse(reactor.call("parse", encode({ grammar: formatGrammar, input: "ab", predicates }))), {
      error: 'predicates is not "ignore" or null',
    });
  }
  const g = "%module M\nS <- n:$[a-z]+ !{ isKeyword n }\n";
  const r = JSON.parse(reactor.call("parse", encode({ grammar: g, input: "if", predicates: "ignore" })));
  assertEquals(r.diagnostics, [{ severity: "warning", line: 2, column: 18, message: "the predicate !{ isKeyword n } is ignored" }]);
  assertEquals(r.accepted, true);
});
