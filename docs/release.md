# Releasing nes-lean through VeriLib

nes-lean's downloads are built, checked and signed by **VeriLib**, not by GitHub. A tag
`v*` starts `.github/workflows/verilib-release.yml`, whose one job asks VeriLib to release
the tagged commit. VeriLib then:

1. re-clones exactly that commit and atomizes the Lean code (Lake, in `SRC/LEAN`);
2. certifies it: the proof check runs in VeriLib's probe container and is anchored on chain;
3. builds the archive from [`veriapps-build.toml`](../veriapps-build.toml) twice, offline,
   with inputs it pinned itself, and refuses if the two archives differ;
4. signs `SHA256SUMS` and publishes the files under stable links.

VeriApps lists the app and links VeriLib's files; it builds and hosts nothing. The same tag also
starts `.github/workflows/release.yml`, which builds unsigned binaries, with the player
`nes-play`, on GitHub runners and attaches them to the GitHub Release; the two are independent.

## What a release contains

The headless emulator `nes` for Linux x86_64, macOS on Apple silicon and Windows x86_64, with
its licence and a README. `nes-play` is not part of it. No ROMs are included.

## The recipe

[`veriapps-build.toml`](../veriapps-build.toml) and the scripts in
[`SRC/packaging`](../SRC/packaging); see "Release builds" in the [README](../README.md). VeriLib
runs them offline. The recipe holds no URLs.

## One-time setup

1. **VeriLib.** The repository must be registered on the VeriLib instance; note its
   repository id. VeriLib must have pinned the Lean toolchain `leanprover/lean4:v4.36.0` (must
   match `SRC/LEAN/lean-toolchain`), the `[[source]]` files of the recipe and its Debian packages.
2. **Certifier.** The account whose key is used must be allowed to certify Lean; otherwise
   the release still builds, but without a certificate (`certificate_error`).
3. **API key.** On VeriLib, account page → API keys: a new key named `github-ci-nes-lean`,
   access ALL, with an expiry date. It is shown once.
4. **GitHub.** Store the key as a secret and the instance as variables:

   ```bash
   gh secret set VERILIB_API_KEY -R Beneficial-AI-Foundation/nes-lean
   ```

   ```bash
   gh variable set VERILIB_URL -R Beneficial-AI-Foundation/nes-lean --body https://verilib.org
   ```

   ```bash
   gh variable set VERILIB_REPO_ID -R Beneficial-AI-Foundation/nes-lean --body <id>
   ```

   (Use the dev server's URL instead of `https://verilib.org` while trying the flow.)

## Try the build before tagging

Every VeriLib release publishes `rebuild.tar.gz` (the build engine plus a recipe). Unpack one,
copy `veriapps-build.toml` into `trust/submissions/nes-lean/` with `repo` and `commit` added
under `[app]`, and run (Docker, Python 3.11+):

```bash
python3 trust/build/veriapps_build.py nes-lean
```

It runs the same two builds and the same comparison as VeriLib.

## Releasing

```bash
git tag -a v0.1.0 -m "nes-lean 0.1.0"
```

```bash
git push origin v0.1.0
```

The version is the tag without its `v` (letters, digits, `. _ + -`). The job turns green
once VeriLib has accepted the release (about a minute); the certificate and the build continue
on VeriLib. The status is public:

```bash
curl -s -H 'X-Requested-With: XMLHttpRequest' "$VERILIB_URL/v2/repo/$VERILIB_REPO_ID/releases/latest" | jq '.data | {state, ready, cert: .certificate.status, build: .builds["linux-x86_64"].status, error: .builds["linux-x86_64"].error}'
```

## When something fails

| Symptom | Likely cause |
|---|---|
| CI: `VERILIB_URL, VERILIB_REPO_ID and VERILIB_API_KEY must be set` | a value from step 4 is missing (variables vs secrets) |
| CI: HTTP 401/403 | the key is wrong, expired or revoked |
| `atomize_failed` | Lake cannot build the commit: check `SRC/LEAN/lakefile.lean` and `SRC/LEAN/lean-toolchain` |
| build error `not in sources.toml` / `sha256 differs` | an input is not pinned on VeriLib, or the recipe's hash differs |
| build error `run 1 failed` | a step failed; `build.log` is published. No network, user `builder` |
| build error `not reproducible` | something in the archive depends on time, order or path |
