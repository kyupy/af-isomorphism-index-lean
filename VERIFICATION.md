# Verification record

## Exact theorem sources

- `lean/AFExactSemanticIndexComplete.lean`: SHA-256 `af83ff0816eb9a700eb1613f2600be60b2c3aae143414b33ba963c0445462f53`.
- `lean/AFExactNumericVerifiedJoin.lean`: SHA-256 `a0e730d8aab9a09ff053dc1865644a39d4a900f72cb6701b8987d56ef301782e`.
- `lean/AFReserveRecoveredClosed.lean`: SHA-256 `acc6f8826119efb565926da0d62ba1e89a22e44603dc927ba082316623ef27cf`.

## Genuine index-set terminal theorem

Native Lean 4.36.0 compiled the terminal with warnings treated as errors, on the pinned Mathlib revision listed in [REPRODUCE.md](REPRODUCE.md). The native axiom audit reported only `propext`, `Classical.choice` and `Quot.sound` for:

- `AFExactUpper.genuine_upper`
- `AFExactUpper.genuine_arithmetic_complete`
- `AFExactUpper.fits_iff_presents`

An independent NanoDa 0.4.17 verification used an authenticated export containing the two declared roots `AFExactUpper.genuine_upper` and `AFExactUpper.genuine_arithmetic_complete`, explicitly located by their full names. NanoDa exited 0 and reported 66,372 checked declarations and no errors. Only the same three axioms were permitted. The reference native object SHA-256 was `8311bc3abc61c38748a6693d146e68a76fe2eb2c91e141b9abaa0c3f6b1c98ca`. The reference export was 479,478,087 bytes; its SHA-256 was `d1fa629911496f0bd268e0ec53b78c4e5f276f86f2a0a086e48dba6d6f761edb`. The generated files are not part of this source release.

## Closed Harrison/AF realization and tracial theory

A separate native replay freshly compiled all 193 authored base files. The closed root `AFReserveRecoveredClosed.closed` was found by its exact name in an export from that build and was checked by independent NanoDa 0.4.17 under the three-axiom allowlist: exit 0, 64,601 declarations, no errors. The reference export was 464,681,061 bytes with SHA-256 `512683b21b2a03416f61c64caaac6bd406997bedc0efa6a79c22d4881b85e6d5`. The native check did not reuse authored objects.

SHA-256 authenticates the stated artifacts, not a checker or compiler's correctness. Lean and NanoDa are separately implemented kernel checks. The published proof scope is the exact roots described in [THEOREM.md](THEOREM.md). Logical coverage is not asserted for unrelated local drafts or different presentation numberings.


## Release recheck

The release archive was checked against every exact manifest hash. Its 265 authored files were freshly built in one clean output tree; the compilation was continued after an interruption, using only the prefix objects created by that same build. The native provenance gate identified the 264 imports from that tree and repeated the three-axiom audit. The new terminal object and the 479,478,087-byte export matched the reference byte-for-byte. NanoDa again reported 66,372 checked declarations and no errors. See the machine-readable [verification receipt](verification-receipt.json).
