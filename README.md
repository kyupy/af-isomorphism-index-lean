# A Fixed-Target Isomorphism Index Set for Simple AF Algebras Is Σ¹₁-Complete

There is a fixed simple unital complex AF C*-algebra A★ with a unique tracial state for which the following set of program indices is lightface Σ¹₁-complete under primitive-recursive many-one reductions: the indices that validly present a C*-algebra *-isomorphic to A★ by computing arbitrarily precise rational intervals for norms of rational *-words.

**Read online:** [Proof guide](PROOF-GUIDE.md) · [Exact theorem](THEOREM.md) · [Verification](VERIFICATION.md) · [Reproduce](REPRODUCE.md) · [Cite: Zenodo DOI](https://doi.org/10.5281/zenodo.24866327)

**kyupy · v1.0.0**

**Cite:** kyupy (2026), *A Fixed-Target Isomorphism Index Set for Simple AF Algebras Is Σ¹₁-Complete*, v1.0.0. [DOI: 10.5281/zenodo.24866327](https://doi.org/10.5281/zenodo.24866327).

The statement concerns all raw indices. Malformed or partial programs that do not present an algebra are excluded. The hardness reduction always outputs valid presentations of simple unital monotracial AF algebras, including on negative inputs. All algebras in the reduction have the same values as A★ on the specified closed finitary real-valued tracial norm-ball sentences.

## Relation to existing work

[Eagle, Goldbring and McNicholl (2026), §12](https://arxiv.org/abs/2602.06882) establish Σ¹₁-completeness for the **two-index** isomorphism problem for commutative AF algebras (Theorem 12.7) and ask about the simple AF case (Question 12.10). Their Π⁰₂ result for the index set of the *class* of simple AF algebras (Theorem 12.5) is a different membership problem, with no target isomorphism class fixed. The theorem here gives the stronger fixed-target lower bound in the stated computable norm-presentation setting, and in particular yields the usual two-index lower bound in that setting. The ordinary analytic upper bound for two-index isomorphism then gives completeness; see the coding translation in [THEOREM.md](THEOREM.md).

[De Bondt, Vaccaro, Veličković and Vignati, *Games on AF-Algebras*](https://arxiv.org/abs/2204.04087) establish relationships between the logical theories of AF algebras and their ordered K₀ groups, including examples of arbitrarily high Scott rank. That is complementary to the effective fixed-target classification and the agreement of finitary tracial sentence values in the family here.

## Reusable proof idea

- **Hardness:** Encode the existence of a branch through a primitive-recursive tree via a Harrison-style order. Realize that order by a simple monotracial AF algebra and compile the dense Gaussian-rational stage calculations to an ordinary norm-enclosure program.
- **Upper bound:** Encode by a single function a Cauchy table of target words approximating the input words. Natural-number tests enforce arithmetic compatibility, dense image and validity of every raw norm query. Completeness of the fixed target turns the table into an actual presentation.
- The upper-bound construction applies more generally to a fixed computably presented unital C*-algebra in the stated coding. The AF-specific coding and realization supply hardness and the agreement of tracial sentence values.

## Read or verify the Lean proof

- [AFExactUpper.genuine_arithmetic_complete](lean/AFExactSemanticIndexComplete.lean) is the exact completeness theorem; [the same file](lean/AFExactSemanticIndexComplete.lean) contains **genuine_upper** and **fits_iff_presents**.
- [AFExactFixedTargetRebuilt.genuine_raw_hardness](lean/AFExactNumericVerifiedJoin.lean) gives the ordinary-program reduction. [AFReserveRecoveredClosed.closed](lean/AFReserveRecoveredClosed.lean) closes the underlying Harrison/AF construction and the tracial-theory assertion.
- [THEOREM.md](THEOREM.md) explains the precise programming and logic conventions. [REPRODUCE.md](REPRODUCE.md) lists the toolchain, source pins and exact replay commands. [VERIFICATION.md](VERIFICATION.md) reports the native and independent kernel checks.
- The proof was checked by Lean and independent NanoDa, with only **propext, Classical.choice, Quot.sound**. The authored proof contains no `sorry` or custom axioms. The downloadable package contains source and replay tools, not compiled Lean objects or the large kernel export.

Keywords: approximately finite-dimensional C*-algebra, simple AF algebra, unique trace, computable presentations, isomorphism index set, lightface analytic hierarchy, Sigma-1-1 completeness, Harrison order, Lean 4, NanoDa.

License: Apache-2.0.
