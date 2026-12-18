// Checks the WebAssembly of the npm package for internal functions that
// return more than one value. rustc's optimised builds for wasm32 can
// miscompile a function that returns a pair of values with the multivalue
// feature (rust-lang/rust#127318, open). The functions JavaScript calls are
// exported and wasm-bindgen writes their signatures; any other function of
// the module with more than one result is one rustc lowered itself, and the
// check refuses it, so a toolchain or a change that starts emitting such
// returns stops the build before the package ships.
//
// The check reads each file's type, import, function and export sections
// and, when there is one, the function names of its name section. Imported
// functions come first in the function index space, so a defined function's
// index is the number of imported functions plus its place in the function
// section. A file that is not a WebAssembly module, a section that ends
// early and a type form other than a plain function type (0x60) are refused
// by name: the check never reads past what it understands.
//
// It prints "OK: <file>: ..." for each file that passes, and otherwise one
// line `refused: <file>: <reason>` per finding, every file before it exits
// non-zero. It has no dependencies and runs under Node.js.
//
// Usage:
//   node scripts/ci/check-wasm-multivalue.mjs <file.wasm>...
//   node scripts/ci/check-wasm-multivalue.mjs --self-test

import { readFileSync } from 'node:fs';

const SECTION_TYPE = 1;
const SECTION_IMPORT = 2;
const SECTION_FUNCTION = 3;
const SECTION_EXPORT = 7;
const SECTION_CUSTOM = 0;

const KIND_FUNC = 0;
const KIND_TABLE = 1;
const KIND_MEMORY = 2;
const KIND_GLOBAL = 3;
const KIND_TAG = 4;

const FORM_FUNC = 0x60;

// The value types by their one-byte codes, for the report.
const VALUE_TYPES = new Map([
  [0x7f, 'i32'],
  [0x7e, 'i64'],
  [0x7d, 'f32'],
  [0x7c, 'f64'],
  [0x7b, 'v128'],
  [0x70, 'funcref'],
  [0x6f, 'externref']
]);

// A reader over the bytes of a module; every read past the end throws.
class Reader {
  constructor(bytes) {
    this.bytes = bytes;
    this.at = 0;
  }

  byte() {
    if (this.at >= this.bytes.length) {
      throw new Error(`the file ends at byte ${this.at} inside a section`);
    }
    return this.bytes[this.at++];
  }

  // An unsigned LEB128 of at most 32 bits.
  u32() {
    let value = 0;
    let scale = 1;
    for (let i = 0; i < 5; i++) {
      const b = this.byte();
      value += (b & 0x7f) * scale;
      if ((b & 0x80) === 0) {
        return value;
      }
      scale *= 128;
    }
    throw new Error(`an unsigned number at byte ${this.at} is longer than five bytes`);
  }

  // A signed LEB128 of at most 64 bits (a heap type is s33, a limit of a
  // 64-bit memory u64); only its length matters here.
  skipLeb() {
    for (let i = 0; i < 10; i++) {
      if ((this.byte() & 0x80) === 0) {
        return;
      }
    }
    throw new Error(`a number at byte ${this.at} is longer than ten bytes`);
  }

  name() {
    const length = this.u32();
    if (this.at + length > this.bytes.length) {
      throw new Error(`a name at byte ${this.at} runs past the end of the file`);
    }
    const text = Buffer.from(this.bytes.subarray(this.at, this.at + length)).toString('utf8');
    this.at += length;
    return text;
  }

  // A value type: one byte, or a reference type (0x63, 0x64) and its heap type.
  valueType() {
    const code = this.byte();
    if (code === 0x63 || code === 0x64) {
      this.skipLeb();
      return 'ref';
    }
    return VALUE_TYPES.get(code) ?? `0x${code.toString(16)}`;
  }

  valueTypes() {
    const count = this.u32();
    const types = [];
    for (let i = 0; i < count; i++) {
      types.push(this.valueType());
    }
    return types;
  }

  limits() {
    const flags = this.u32();
    this.skipLeb();
    if (flags & 1) {
      this.skipLeb();
    }
    if (flags & 8) {
      this.u32();
    }
  }
}

// The functions of a module: for each defined function, its index, its
// results, whether it is exported and its name when the name section has one.
function definedFunctions(bytes) {
  const r = new Reader(bytes);
  const head = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
  if (bytes.length < head.length || head.some((b, i) => bytes[i] !== b)) {
    throw new Error('not a WebAssembly module of version 1 (the first eight bytes differ)');
  }
  r.at = head.length;
  const types = [];
  const typeOf = [];
  const exported = new Set();
  const names = new Map();
  let imported = 0;
  while (r.at < bytes.length) {
    const id = r.byte();
    const size = r.u32();
    const end = r.at + size;
    if (end > bytes.length) {
      throw new Error(`section ${id} at byte ${r.at} runs past the end of the file`);
    }
    if (id === SECTION_TYPE) {
      const count = r.u32();
      for (let i = 0; i < count; i++) {
        const form = r.byte();
        if (form !== FORM_FUNC) {
          throw new Error(`type ${i} has the form 0x${form.toString(16)}, which this check does not read`);
        }
        const params = r.valueTypes();
        types.push({ params, results: r.valueTypes() });
      }
    } else if (id === SECTION_IMPORT) {
      const count = r.u32();
      for (let i = 0; i < count; i++) {
        r.name();
        r.name();
        const kind = r.byte();
        if (kind === KIND_FUNC) {
          r.u32();
          imported++;
        } else if (kind === KIND_TABLE) {
          r.valueType();
          r.limits();
        } else if (kind === KIND_MEMORY) {
          r.limits();
        } else if (kind === KIND_GLOBAL) {
          r.valueType();
          r.byte();
        } else if (kind === KIND_TAG) {
          r.byte();
          r.u32();
        } else {
          throw new Error(`import ${i} is of the kind 0x${kind.toString(16)}, which this check does not read`);
        }
      }
    } else if (id === SECTION_FUNCTION) {
      const count = r.u32();
      for (let i = 0; i < count; i++) {
        typeOf.push(r.u32());
      }
    } else if (id === SECTION_EXPORT) {
      const count = r.u32();
      for (let i = 0; i < count; i++) {
        r.name();
        const kind = r.byte();
        const index = r.u32();
        if (kind === KIND_FUNC) {
          exported.add(index);
        }
      }
    } else if (id === SECTION_CUSTOM && r.name() === 'name') {
      // Subsection 1 holds the function names; the others are skipped.
      while (r.at < end) {
        const sub = r.byte();
        const subSize = r.u32();
        const subEnd = r.at + subSize;
        if (sub === 1) {
          const count = r.u32();
          for (let i = 0; i < count; i++) {
            const index = r.u32();
            names.set(index, r.name());
          }
        }
        r.at = subEnd;
      }
    }
    if (id === SECTION_TYPE || id === SECTION_IMPORT || id === SECTION_FUNCTION || id === SECTION_EXPORT) {
      if (r.at !== end) {
        throw new Error(`section ${id} holds ${size} bytes and its entries take ${r.at - (end - size)}`);
      }
    }
    r.at = end;
  }
  return typeOf.map((type, i) => {
    if (type >= types.length) {
      throw new Error(`defined function ${i} names the type ${type}, and the module has ${types.length}`);
    }
    const index = imported + i;
    return { index, results: types[type].results, exported: exported.has(index), name: names.get(index) };
  });
}

// The lines for one module: an "OK" line, or one "refused" line per finding.
function check(label, bytes) {
  let functions;
  try {
    functions = definedFunctions(bytes);
  } catch (error) {
    return { ok: false, lines: [`refused: ${label}: ${error.message}`] };
  }
  const multi = functions.filter((f) => f.results.length > 1);
  const internal = multi.filter((f) => !f.exported);
  if (internal.length === 0) {
    return {
      ok: true,
      lines: [
        `OK: ${label}: ${functions.length} defined functions, ${multi.length} of them with more than one result, all exported`
      ]
    };
  }
  return {
    ok: false,
    lines: internal.map(
      (f) =>
        `refused: ${label}: function ${f.index}${f.name === undefined ? '' : ` (${f.name})`} is not exported and returns ` +
        `${f.results.length} values (${f.results.join(', ')}), a return rustc can miscompile at -O on wasm32 (rust-lang/rust#127318)`
    )
  };
}

// The bytes of a section: its id, its size, its contents.
function section(id, contents) {
  return [id, ...uleb(contents.length), ...contents];
}

function uleb(value) {
  const out = [];
  do {
    let b = value & 0x7f;
    value >>>= 7;
    if (value !== 0) {
      b |= 0x80;
    }
    out.push(b);
  } while (value !== 0);
  return out;
}

function text(s) {
  const bytes = [...Buffer.from(s, 'utf8')];
  return [...uleb(bytes.length), ...bytes];
}

// A module of one imported function (type 0, () -> i32) and two defined
// ones, function 1 of type 0 and function 2 of type 1, () -> (i32, i32),
// with the given functions exported and a name section naming function 2.
function sampleModule(exports) {
  const I32 = 0x7f;
  const types = [2, FORM_FUNC, 0, 1, I32, FORM_FUNC, 0, 2, I32, I32];
  const imports = [1, ...text('env'), ...text('one'), KIND_FUNC, 0];
  const functions = [2, 0, 1];
  const exportEntries = [exports.length];
  for (const index of exports) {
    exportEntries.push(...text(`f${index}`), KIND_FUNC, index);
  }
  // Function 1 returns i32.const 0; function 2 returns two of them.
  const one = [0, 0x41, 0, 0x0b];
  const pair = [0, 0x41, 0, 0x41, 0, 0x0b];
  const code = [2, one.length, ...one, pair.length, ...pair];
  const nameMap = [1, 2, ...text('pair')];
  const names = [...text('name'), 1, ...uleb(nameMap.length), ...nameMap];
  return Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...section(SECTION_TYPE, types),
    ...section(SECTION_IMPORT, imports),
    ...section(SECTION_FUNCTION, functions),
    ...section(SECTION_EXPORT, exportEntries),
    ...section(10, code),
    ...section(SECTION_CUSTOM, names)
  ]);
}

// The table: each case checks bytes built here and expects the verdict and a
// fragment of the output, so a case cannot pass on another failure. Each
// module must also be one the engine validates, so the bytes are real
// WebAssembly and not only what this reader takes.
function selfTest() {
  const cases = [
    {
      what: 'a module whose function of two results is exported passes',
      bytes: sampleModule([2]),
      module: true,
      ok: true,
      fragment: '2 defined functions, 1 of them with more than one result, all exported'
    },
    {
      what: 'a module whose function of two results is internal is refused, named, past the imported function',
      bytes: sampleModule([1]),
      module: true,
      ok: false,
      fragment: 'function 2 (pair) is not exported and returns 2 values (i32, i32)'
    },
    {
      what: 'a file that is not a module is refused',
      bytes: Uint8Array.from([0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]),
      module: false,
      ok: false,
      fragment: 'not a WebAssembly module of version 1'
    }
  ];
  let failures = 0;
  for (const c of cases) {
    const got = check('case.wasm', c.bytes);
    const out = got.lines.join('\n');
    const valid = WebAssembly.validate(c.bytes);
    if (got.ok !== c.ok || !out.includes(c.fragment) || valid !== c.module) {
      failures++;
      console.log(`FAIL: ${c.what}: verdict ${got.ok ? 'passed' : 'refused'}, engine validates: ${valid}\n${out}`);
    }
  }
  if (failures > 0) {
    console.log(`check-wasm-multivalue self-test: ${failures} of ${cases.length} cases failed`);
    return 1;
  }
  console.log(`check-wasm-multivalue self-test: OK (${cases.length} cases)`);
  return 0;
}

function main(args) {
  if (args.length === 1 && args[0] === '--self-test') {
    return selfTest();
  }
  if (args.length === 0 || args.some((a) => a.startsWith('-'))) {
    console.error('usage: node scripts/ci/check-wasm-multivalue.mjs <file.wasm>... | --self-test');
    return 2;
  }
  let failed = false;
  for (const file of args) {
    let bytes;
    try {
      bytes = readFileSync(file);
    } catch (error) {
      console.log(`refused: ${file}: cannot be read (${error.code ?? error.message})`);
      failed = true;
      continue;
    }
    const got = check(file, bytes);
    for (const line of got.lines) {
      console.log(line);
    }
    failed ||= !got.ok;
  }
  return failed ? 1 : 0;
}

process.exitCode = main(process.argv.slice(2));
