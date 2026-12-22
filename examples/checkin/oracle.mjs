import { writeFileSync } from "node:fs";
import K from "./kernel.bend";

// Every minute of a day for each sender, person and slot, plus the edges of
// confidence, time and window. The expected answers are written out here
// separately, so agreement is not the kernel agreeing with itself.
const slots = ["Morning", "Noon", "Evening", "Outside"];
const authors = ["ByFirst", "BySecond", "ByHelper", "ByOther"];
const people = ["First", "Second"];
const asks = ["Nobody", "OnlyFirst", "OnlySecond", "Both"];
const tag = (name) => ({ $: name });
const opens = [60, 540, 960], closes = [540, 960, 1440];
const input = [];

function row(words, actual, expected) {
  if (actual !== expected) throw new RangeError(`${words}: Bend ${actual}, expected ${expected}`);
  input.push(words.join(" "));
  console.log(Number(actual));
}

function counts(answered, p, a, w, minute, s, now, sent = 7, today = 7) {
  const allowed = [[0], [1], [0], []][a].includes(w);
  row(["counts", Number(answered), p, a, w, sent, minute, s, today, now],
    K.counts(K.read(answered, BigInt(p)), tag(authors[a]), tag(people[w]), BigInt(sent), BigInt(minute), tag(slots[s]), BigInt(today), BigInt(now)),
    answered && p >= 800 && p <= 1000 && allowed && sent === today && s < 3 && minute >= opens[s] && minute < closes[s] && minute <= now);
}

for (let a = 0; a < 4; a++) for (let w = 0; w < 2; w++) for (let s = 0; s < 4; s++) {
  for (let minute = 0; minute <= 1440; minute++) counts(true, 990, a, w, minute, s, 1440);
  for (const [sent, today] of [[6, 7], [7, 6], [0, 7], [7, 7]])
    for (const minute of [0, 59, 60, 539, 540, 959, 960, 1080, 1439]) counts(true, 990, a, w, minute, s, 1440, sent, today);
  for (const p of [0, 50, 500, 799, 800, 1000, 1001]) for (const answered of [false, true])
    for (const [minute, now] of [[360, 361], [730, 1200], [1080, 1200], [1201, 1200], [1200, 1200]])
      counts(answered, p, a, w, minute, s, now);
}
for (const f of [false, true]) for (const g of [false, true]) {
  const a = K.ask(f, g);
  row(["ask", Number(f), Number(g)], asks.indexOf(a.$), (f ? 0 : 1) + (g ? 0 : 2));
  for (const armed of [false, true]) for (const tried of [false, true])
    for (let day = 0; day < 5; day++) for (let start = 0; start < 5; start++) for (let end = 0; end < 5; end++)
      row(["send", ...[armed, tried].map(Number), day, start, end, ...[f, g].map(Number)],
        K.may_send(armed, tried, BigInt(day), BigInt(start), BigInt(end), a),
        armed && !tried && start <= day && day <= end && !(f && g));
}
writeFileSync(process.argv[2], input.join("\n") + "\n");
