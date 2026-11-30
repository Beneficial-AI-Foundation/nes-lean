# Releasing nes-lean through VeriLib

nes-lean's Linux release is built, checked and signed by **VeriLib**, not by GitHub. A tag
`v*` starts `.github/workflows/verilib-release.yml`, whose one job asks VeriLib to release
the tagged commit. VeriLib then:

1. re-clones exactly that commit and atomizes the Lean code (Lake, at the repository root);
2. certifies it: the proof check runs in VeriLib's probe container and is anchored on chain;
3. builds the archive from [`veriapps-build.toml`](../veriapps-build.toml) twice, offline,
   with inputs it pinned itself, and refuses if the two archives differ;
4. signs `SHA256SUMS` and publishes the files under stable links.

VeriApps lists the app and links VeriLib's files; it builds and hosts nothing. Only Linux
x86_64 is released this way (VeriLib has one builder today). The same tag also starts
`.github/workflows/release.yml`, which builds unsigned binaries on GitHub runners and
attaches them to the GitHub Release; the two are independent.

## What a release contains

`nes-lean-linux-x86_64.tar.gz`, with one top-level folder `nes-lean/`:

| Path | What |
|---|---|
| `nes-play` | launcher ([`packaging/linux/nes-play`](../packaging/linux/nes-play)): points the player at the bundled SDL3 |
| `bin/nes`, `bin/nes-play` | the headless emulator and the live player |
| `lib/libSDL3.so*` | SDL3 3.4.20, built from source in the recipe for X11 with ALSA and PulseAudio sound |
| `README.txt`, `LICENSE`, `LICENSE-SDL3.txt` | [`packaging/linux/README.txt`](../packaging/linux/README.txt) and the licences |

No ROMs are included.

## The recipe

[`veriapps-build.toml`](../veriapps-build.toml) unpacks the two pinned sources, builds SDL3
with CMake into `/build/sdl3`, then runs
[`packaging/linux/build-release.sh`](../packaging/linux/build-release.sh), which:

1. points Lake at the pinned `batteries` source through `.lake/package-overrides.json` (a
   path entry that replaces the manifest's git entry), so nothing is cloned;
2. repeats CI's check that `Nes/` contains no `sorry` and no `native_decide`;
3. runs `lake build`, `lake build nes-play` (with `PKG_CONFIG_PATH` on the bundled SDL3) and
   `lake test`. Building the `Test` driver runs the axiom check of every registered theorem
   (`Test/Axioms.lean`). The suites that need third-party test data (nestest, blargg ROMs,
   SingleStepTests, fetched by `scripts/fetch-testdata.sh`) report "skipped" offline; CI runs
   them in full. A failure stops the release;
4. stages `nes-lean/` and packs it deterministically from `SOURCE_DATE_EPOCH`.

VeriLib runs the steps in a Debian 12 builder (pinned by digest) with the listed packages from
its frozen snapshot, in `/src` (the commit), as the unprivileged user `builder`, with
`TZ=UTC`, `LC_ALL=C.UTF-8`, the Lean toolchain read-only at `/opt/lean` and each `[[source]]`
in `/deps/<name>/`. The recipe holds no URLs.

## One-time setup

1. **VeriLib.** The repository must be registered on the VeriLib instance; note its
   repository id. Ask VeriLib to pin what the recipe needs:
   - the Lean toolchain `leanprover/lean4:v4.36.0` (must match `lean-toolchain`);
   - `batteries` at `b4b25a3886a16daacaf6615c2eea7170a6e8f458` (GitHub's archive of that
     commit, sha256 `dfb91e30…fd016`);
   - SDL3 3.4.20 (`SDL3-3.4.20.tar.gz` from the libsdl-org/SDL release, sha256
     `f3bb06f5…8581f`);
   - the Debian 12 packages listed under `[build].system_packages`.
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
| `atomize_failed` | Lake cannot build the commit: check `lakefile.lean` and `lean-toolchain` |
| build error `not in sources.toml` / `sha256 differs` | an input is not pinned on VeriLib, or the recipe's hash differs |
| build error `run 1 failed` | a step failed; `build.log` is published. No network, user `builder` |
| build error `not reproducible` | something in the archive depends on time, order or path |

## Open points

- **Not yet built on Linux by us.** The offline Lake build and `lake test` were checked on
  macOS; SDL3 3.4.20 with these CMake options, `nes-play`'s link against it, and the
  reproducibility of the two runs are first exercised by the trial build above.
- **Wayland** is not built into the bundled SDL3 (fewer pinned packages); Wayland desktops run
  the player through XWayland.
- **Bumping batteries or SDL3** means a new `[[source]]` pin on VeriLib and in the recipe,
  together with `lake-manifest.json`.
