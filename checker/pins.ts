import { createHash } from "node:crypto";
import { lstatSync, readFileSync } from "node:fs";
import { reject } from "./source.ts";

// Bend 2.0.41, revision 4196f030447ad669a56a6fefa061203d8d0c1d5b.
// The cache key is only a locator. Never import code from the output or
// select the executable using a lock provided by the certificate producer.
export const cacheKey = "f9980ebf605852713f254bcccb91d940c60353cbcf688b428688f6acce98199c";
export const pins = {
  "bend.ts": "24e424ae6a540bd8930a26b8e87a270d2be7c16835a3dbf85adc43348b0ce6e6",
  "base.bend": "bf00428ba6320fc92de5db11d2c2efd59ebbea8716b0ff8406b19e6f0a97676a",
} as const;

export function sha256(bytes: Buffer | string): string {
  return createHash("sha256").update(bytes).digest("hex");
}

export function file(path: string): Buffer {
  if (!lstatSync(path).isFile()) reject(`expected a regular file: ${path}`);
  return readFileSync(path);
}
