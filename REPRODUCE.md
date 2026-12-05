# Reproduce the Lean and independent NanoDa verification

Run from the root of the unpacked release. The 265 readable files under `lean/` are byte-for-byte views of the authenticated replay inputs. The replay uses the manifests and shards in `recovery/` to enforce exact bytes and dependency order. It does not retrieve hidden inputs or install any tools. No authored Lean objects are shipped.

## Pin the dependencies

- Unix and Python 3.9 or later.
- Lean 4.36.0, Git commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, from [Lean releases](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
- [Mathlib](https://github.com/leanprover-community/mathlib4) at Git commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with its locked Lake dependencies and trustworthy matching object files. A stock Mathlib artifact cache or a locally rebuilt matching checkout can supply the upstream objects; the checkout's Git hash alone does not authenticate binary objects. The replay checks the upstream source/package Git pins and will build the known official modules missing from the cache when `--repair-missing-official` is specified.
- [lean4export](https://github.com/leanprover/lean4export) 3.1.0 and [NanoDa](https://github.com/ammkrn/nanoda_lib) 0.4.17. Supply the SHA-256 of each binary from your own trusted build. The exact Linux binaries used here had hashes `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5` (leanexport) and `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8` (nanoda_bin). Binaries are not included.
- Allow several GB of working space; the full export alone is about 479 MB. Choose a fresh output directory outside the input checkouts.

## Verify the source archive first

```sh
python3 recovery/af-numeric-extension-v1/af-genuine-replay.py \
  --verify-only \
  --base recovery/harrison-af-source-v1 \
  --extension recovery/af-numeric-extension-v1 \
  --base-helper recovery/harrison-af-source-v1/af-replay.py
```

## Clean verification

```sh
python3 recovery/af-numeric-extension-v1/af-genuine-replay.py \
  --base recovery/harrison-af-source-v1 \
  --extension recovery/af-numeric-extension-v1 \
  --base-helper recovery/harrison-af-source-v1/af-replay.py \
  --mathlib /absolute/path/to/pinned/mathlib \
  --lean /absolute/path/to/lean \
  --out /absolute/path/to/new-output \
  --repair-missing-official \
  --exporter /absolute/path/to/leanexport --exporter-sha256 TRUSTED_SHA256 \
  --nanoda /absolute/path/to/nanoda_bin --nanoda-sha256 TRUSTED_SHA256
```

For native-only verification, use `--native-only` and omit all exporter and NanoDa flags. That's not a substitute for an independent kernel check.

The launcher prepends the specified Lean binary directory to PATH because lean4export launches Lean by name. The independent checker exposes its version on the first line of its -h output.

The replay checks and compiles 193 base files, 70 extension files and two terminal files with strict native Lean. It checks that all 264 project imports of the genuine terminal theorem resolve to fresh output paths. The independent check receives an export of exactly `AFExactUpper.genuine_upper` and `AFExactUpper.genuine_arithmetic_complete` and admits only `propext`, `Classical.choice` and `Quot.sound`. It verifies that both declarations really occur in the export. See [VERIFICATION.md](VERIFICATION.md) for the release receipt. Byte identity of generated artifacts can depend on the toolchain and platform; the exact source pins and successful independent check are required.
