# Releases

## Check a release

Each release has a package, `bend2rattle-VERSION.tgz`, and its `SHA256SUMS`. The package on npm
is the same file.

**Where was it built?** GitHub signs a statement that names the workflow and the commit:

```sh
gh attestation verify bend2rattle-0.1.0.tgz --repo audreyt/bend2rattle \
  --signer-workflow audreyt/bend2rattle/.github/workflows/release.yml
```

npm shows a statement of its own under "Provenance" on the page of the package.

**Is it made from this source?** Build it again. You need the version of Bun that `package.json`
names, but not the same kind of machine:

```sh
git clone --branch v0.1.0 https://github.com/audreyt/bend2rattle
cd bend2rattle
bash scripts/package.sh dist
```

The last line is the checksum. It has to be the one in `SHA256SUMS`. The package holds the source
itself, so you can also read it. There is no build step, and it depends on no other package.

`setup` downloads the Bend compiler, and accepts only the files whose checksums are in
[the lock](../bend-compiler.lock.json). The lock is in the package, so the statements above cover it.

None of this says that a translation is right. For that, see
[what is trusted](roundtrip.md#what-is-trusted-now).

## Make a release

1. Finish the section in [CHANGELOG.md](../CHANGELOG.md), with a date and without `PENDING`. Give
   `package.json` the same version. `bun scripts/release-notes.ts VERSION` says what is missing.
2. If `src/` changed since the numbers in the notes were measured, prove the libraries with Rattle
   again. CI has no Rattle.
3. On `main`, start the workflow **Release** with the version. It runs all checks, packs on three
   machines, compares the packages, signs one, drafts the release on GitHub and stages the package on
   npm. Nothing is public yet.
4. Compare the checksum of the staged package with `SHA256SUMS` in the draft:
   `npm stage list bend2rattle`, then `npm stage download STAGE_ID`.
5. Approve it with `npm stage approve STAGE_ID`. npm asks for the second factor.
6. Publish the draft on GitHub. This makes the tag.

If a step fails, fix the cause and start the workflow again. It replaces the draft. A version that
is already staged has to be rejected first, with `npm stage reject STAGE_ID`.

## Before the first release

npm can trust a workflow only for a package that exists. So make it exist without publishing
anything of ours. This needs npm 11.15 or later, an account with a second factor, and `npm login`.

1. In the settings of the repository on GitHub, add an environment `npm` that only `main` can use,
   and turn on immutable releases. Then nobody can move a tag or change a file later.
2. In an empty directory, write a `package.json` with the name, the repository and the version
   `0.0.0-setup.0`, and run `npm stage publish --access public --tag setup`. npm creates the package
   with a placeholder, version `0.0.0-stage`.
3. Let npm trust the workflow, but only to stage:
   `npm trust github bend2rattle --repo audreyt/bend2rattle --file release.yml --env npm --allow-stage-publish`.
   This expires if the workflow does not use it within two days.
4. Under "Publishing access" in the settings of the package on npm, disallow tokens.
5. Make the first release. Only when it is public, reject the empty stage with
   `npm stage reject STAGE_ID`. If you reject it while it is all that the package has, npm unpublishes the
   package, forgets whom it trusts, and refuses the name for 24 hours.
