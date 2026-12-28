import { expect, test } from "bun:test";
import { capacity, ordered } from "./parallel.ts";

test.each(["0", "-2", "1.5", "8jobs", "9007199254740992"])("rejects invalid worker limit %s", value => {
  expect(() => capacity(value)).toThrow(/positive worker count/);
});

test("a delayed first job does not block dispatch or reorder, lose or duplicate results", async () => {
  const gate = Promise.withResolvers<void>();
  const started: number[] = [];
  const completed: number[] = [];
  const jobs = ordered([7, 9, 7, 5], async (value, index) => {
    started.push(index);
    if (index === 0) await gate.promise;
    if (index === 3) gate.resolve();
    completed.push(index);
    return value * 10 + index;
  }, 2);
  expect(started).toEqual([0, 1]);
  expect(await jobs).toEqual([70, 91, 72, 53]);
  expect(started).toEqual([0, 1, 2, 3]);
  expect(completed).toEqual([1, 2, 3, 0]);
});

test("two broken jobs report only the earlier input after draining started work", async () => {
  const gate = Promise.withResolvers<void>();
  const started: number[] = [];
  const jobs = ordered(["first", "second", "unstarted"], async (value, index) => {
    started.push(index);
    if (index === 0) await gate.promise;
    throw new TypeError(value);
  }, 2);
  await Promise.resolve();
  gate.resolve();
  await expect(jobs).rejects.toThrow("first");
  expect(started).toEqual([0, 1]);
});
