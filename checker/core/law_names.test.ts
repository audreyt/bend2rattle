// Reserved target spellings must not leak into the source terms in law adapters.
import { expect, test } from 'bun:test';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { compiler } from '../book.ts';
import { roundtrip } from '../roundtrip.ts';

const engine = await compiler();
const cli = resolve(import.meta.dir, '../../src/cli.ts');
const cases = {
  "helper": [
    "def present(xs: List<&2, String>) -> Bool:\n  match xs:\n    case Nil{}: False{}\n    case Con{x, more}: True{}",
    "def singleton(-A: Kind(&2), x: A) -> List<&2, A>:\n  Con{x, Nil{}}\n\nlaw present_one:\n  for +x: String\n  {K.present(singleton(String, x)) == True{} : Bool}",
    "def L.present_one(x):\n  {==}"
  ],
  "ctor": [
    "type Action is Data:\n  Stay{}\n  Send{}\n\ndef tag(a: Action) -> Bool:\n  match a:\n    case Stay{}: False{}\n    case Send{}: True{}",
    "law send_tag:\n  {K.tag(K.Send{}) == True{} : Bool}",
    "def L.send_tag():\n  {==}"
  ],
  "binder": [
    "def tag(+origin: String) -> String:\n  origin",
    "law tag_origin:\n  for +from: String\n  {K.tag(from) == from : String}",
    "def L.tag_origin(from):\n  {==}"
  ],
  "near": [
    "def tag(+origin: String) -> String:\n  origin",
    "law tag_origin:\n  for +start: String\n  {K.tag(start) == start : String}",
    "def L.tag_origin(start):\n  {==}"
  ]
};

for (const [label, parts] of Object.entries(cases)) {
  test('law grounding: ' + label, async () => {
    const dir = mkdtempSync(join(tmpdir(), 'law-names-'));
    try {
      const kernel = join(dir, 'kernel.bend');
      const laws = join(dir, 'LAWS.bend');
      const proof = join(dir, 'PROOF.bend');
      const crate = join(dir, 'out');
      writeFileSync(kernel, 'import Base\n\n' + parts[0] + '\n');
      writeFileSync(laws, 'import Base\nimport ./kernel.bend as K\n\n' + parts[1] + '\n');
      writeFileSync(proof, 'import Base\nimport ./kernel.bend as K\nimport ./LAWS.bend as L\n\n' + parts[2] + '\n');
      const proc = Bun.spawn(['bun', cli, '--structural', '--kernel', kernel, '--laws', laws,
        '--laws-module', '--proof', proof, '--crate-name', 'repro', '--read-back', '--out', crate],
        { stdout: 'pipe', stderr: 'pipe' });
      const [code, out, err] = await Promise.all([proc.exited, new Response(proc.stdout).text(), new Response(proc.stderr).text()]);
      expect(code, err).toBe(0);
      expect(out + err).toMatch(/laws=1 .*outside=0 unread=0/);
      const file = join(crate, 'src/laws.rt');
      const honest = readFileSync(file, 'utf8');
      const changed = honest.replace(/ ≡ ([^\n]+)\n    }/, ' ≢ $1\n    }');
      expect(changed).not.toEqual(honest);
      writeFileSync(file, changed);
      const result = await roundtrip(engine, kernel, crate, { laws });
      expect(result.unread.length).toBeGreaterThan(0);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }, 90_000);
}
