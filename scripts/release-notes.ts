#!/usr/bin/env bun
// Print the notes of a version from CHANGELOG.md, or say why it is not ready.
import { join } from "node:path";
import manifest from "../package.json" with { type: "json" };

const [version] = process.argv.slice(2);
if (version !== manifest.version) throw new Error(`package.json has version ${manifest.version}, not ${version}`);
const changelog = await Bun.file(join(import.meta.dir, "../CHANGELOG.md")).text();
const section = changelog.split(/^## /m).find((s) => s.startsWith(`${version} (`));
if (!section) throw new Error(`CHANGELOG.md has no section for ${version}`);
const open = section.split("\n").filter((line) => line.includes("PENDING"));
if (open.length) throw new Error(`the notes of ${version} are not finished:\n${open.join("\n")}`);
if (!/^\S+ \(\d{4}-\d\d-\d\d\)\n/.test(section)) throw new Error(`the section for ${version} needs a date`);
console.log(section.slice(section.indexOf("\n") + 1).trim());
