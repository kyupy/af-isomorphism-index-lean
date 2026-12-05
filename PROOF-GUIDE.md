# How computable AF presentations encode an analytic decision problem

[Exact theorem and coding](THEOREM.md) · [Lean proof](lean/AFExactSemanticIndexComplete.lean) · [Verification](VERIFICATION.md) · [Archive DOI: 10.5281/zenodo.24866327](https://doi.org/10.5281/zenodo.24866327)

## The result

There is one fixed computably presented simple unital complex AF C*-algebra A★ with a unique tracial state such that recognizing its isomorphism class from a program index is lightface Σ¹₁-complete, even under primitive-recursive many-one reductions.

An input program purports to compute rational enclosures of the norms of finite words in a dense presentation. A partial or malformed program that does not give a valid presentation is outside the set. The hardness is already witnessed by a uniform family of valid presentations of simple unital uniquely tracial AF algebras. Every member of this family agrees with A★ on the closed sentences of the specified finitary real-valued tracial norm-ball language. Thus neither malformed programs nor a difference in those sentence values account for the lower bound.

## What the index represents

On input (i,p), where i codes a finite *-word and p requests precision, a valid program returns a rational interval of width at most 2⁻ᵖ containing the norm of that word. The words are built from numbered generators, the unit, algebra operations, adjoints and Gaussian-rational scalars. Their values must be norm dense. Norms determine distances by taking norms of differences, and the completion determines the presented algebra up to *-isomorphism.

The Lean predicate [AFExactFixedTargetRebuilt.NamesTarget](lean/AFExactNumericVerifiedJoin.lean) encodes a dense word evaluation, valid enclosures, and an isomorphism of the presented algebra to A★. The input program is not required to compute such an isomorphism. The [coding conventions](THEOREM.md) specify the word, query, and reply formats.

## Lower bound: branches, orders, and AF models

Start with the analytic problem of finding an infinite branch through a primitive-recursive tree. An existential oracle test that must accept at every natural-number input can be represented by such a tree: finite nodes describe partial oracle and computation data, and a full branch supplies a compatible total witness. The construction uses a single uniform family of trees for all input tests.

Encode each tree by a Harrison-style linear order. In the branch case the order has the fixed reference order type, and in the no-branch case it is well founded. The AF construction passes through padded orders and an ordered rank invariant with a distinguished order unit. In the positive case an order isomorphism gives an isomorphism of the invariants, and matrix-stage intertwining gives a *-isomorphism of the completed AF algebras. In the negative case a prime-divisibility obstruction separates the invariants. The [closed AF realization](lean/AFReserveRecoveredClosed.lean) also captures the common tracial sentence values.

Finally, compile the finite-stage word calculations into ordinary norm-enclosure programs. The compiler does not decide whether the tree has a branch, and the reference algebra is fixed before the input is chosen. [AFExactFixedTargetRebuilt.genuine_raw_hardness](lean/AFExactNumericVerifiedJoin.lean) is the resulting reduction on ordinary program numbers.

## Upper bound: one witness, arithmetic checks

Use a single function on the natural numbers to encode a table of Cauchy approximations in A★, with one row per input word. The arithmetic test checks compatible word operations, dense image, and that every raw norm query correctly encloses the norm of the corresponding limit.

Completeness of A★ turns the table into a dense evaluation of the input words in the target. Conversely, from a presentation isomorphic to A★, transport its word values to A★ and approximate them by the target's numbered words. This shows that the defining property has the form “there exists one function satisfying an arithmetic test,” including on invalid input codes. [AFExactUpper.fits_iff_presents, genuine_upper, and genuine_arithmetic_complete](lean/AFExactSemanticIndexComplete.lean) formalize the equivalence, the upper bound, and the complete result.

## Relation to the two-index problem

[Eagle, Goldbring and McNicholl, §12](https://arxiv.org/abs/2602.06882) prove Σ¹₁-completeness for two-index isomorphism of commutative AF algebras and ask about simple AF algebras in Question 12.10. Recognizing membership in the class of simple AF algebras is a different problem from recognizing isomorphism.

The fixed-target theorem gives the simple AF two-index lower bound in their computable norm-presentation setting: take rational midpoints of the norm intervals and pair the resulting program index with the translated reference index. With the analytic upper bound this yields completeness. This is the [coded mathematical corollary](THEOREM.md#corollary-for-the-usual-two-index-formulation), not a separate Lean endpoint in their numbering. The result is about natural-number program indices; it does not assert completeness of a Borel isomorphism class or hardness for every fixed target.

The reusable idea is to separate the analytic witness for recognition from the effective compiler that produces valid examples. For proofs that build on this, the [verification record](VERIFICATION.md) identifies the checked declarations and the [replay instructions](REPRODUCE.md) pin their dependencies.

**Citation:** kyupy (2026), *A Fixed-Target Isomorphism Index Set for Simple AF Algebras Is Σ¹₁-Complete*, v1.0.0. [10.5281/zenodo.24866327](https://doi.org/10.5281/zenodo.24866327).
