# The theorem and its exact coding conventions

[Read the proof guide in natural language](PROOF-GUIDE.md).

## Fixed target

There is a fixed computably presented simple unital complex AF C*-algebra A★ with exactly one tracial state. The set of natural numbers coding valid ordinary partial-recursive norm programs presenting a C*-algebra *-isomorphic to A★ is lightface Σ¹₁-complete under primitive-recursive many-one reductions. Invalid codes are not members. The hardness witnesses always give valid presentations of simple unital uniquely tracial AF algebras. For this uniformly constructed family, every closed sentence in the specified finitary real-valued tracial norm-ball language has the same value as in A★.

The target in Lean is `AFRecoveredUniformFamily.Algebra AFExactFixedTargetRebuilt.F 0`. The definition `AFExactFixedTargetRebuilt.F := AFReserveDenseSeed.family` fixes the dense-seed family before the arbitrary analytic source code is chosen. The reference is the same in every reduction in `genuine_raw_hardness`. See [ScheduledSimpleMonotracial.lean](lean/ScheduledSimpleMonotracial.lean) for the simple and unique-trace statements of the computed AF realization. The tracial statement uses interpretations with the canonical unique trace, arbitrary continuous real connectives of finite arity, and infimum and supremum over specified norm balls for closed `AFContinuousGame.StandardTracial.RealExpression` formulas. It does not assert a decision procedure for the values of these sentences, or equality for arbitrary expanded or infinitary languages.

## Ordinary norm-program numbering

A raw natural number denotes `Denumerable.ofNat Nat.Partrec.Code j`. A norm query is made on `Nat.pair i p`, where the finite *-word code is `i` and the requested precision is `p`. Tag-zero words denote numbered variables. Positive tags implement zero, unit, addition, multiplication, adjoint, subtraction, multiplication by the imaginary unit and multiplication by an encoded Gaussian rational. Unrecognized scalar encodings are interpreted as zero. The enumerated word values are required to be dense.

A successful reply is one plus the canonical code of a rational interval `(l,u)`. Zero is a failure token. For every word and every precision the ordinary program must return an interval enclosing the actual norm, of width at most 2⁻ᵖ. Validity is therefore part of membership, not a promise on input. The upper theorem handles it directly.

## Precise Lean roots

- `AFExactUpper.genuine_upper`: the fixed-target predicate is equivalent, for every raw index, to the existence of a single function W from ℕ to ℕ satisfying the natural-number formula `Fits`.
- `AFExactUpper.genuine_arithmetic_complete`: additionally, for every relative-oracle code c, there is a primitive-recursive reduction r from the set of e for which a total Baire oracle makes c accept every input pair (e,n). This oracle-code language is the starting normal form for lightface Σ¹₁, not the ordinary norm-program language in which the answer is encoded.
- `AFExactFixedTargetRebuilt.genuine_raw_hardness`: the number-level reduction into the actual ordinary program numbering. The construction is uniform in the analytic source test.
- `AFReserveRecoveredClosed.closed`: the semantic Harrison-to-AF family and agreement of the indicated finitary tracial sentence values.

The analytic upper bound is expressed as one function quantifier followed by an arithmetical matrix. All quantities quantified inside `Fits` are natural numbers and all atomic tests reduce to bounded program runs and rational arithmetic. This release does not claim to extract a decimal numeral for the fixed program index or to compile the whole upper matrix to a separate oracle instruction list. Nothing here claims that every target AF algebra has a complete index set, or that a fixed isomorphism class is a complete analytic subset of a standard Borel space; the domain here is the natural numbers coding computable presentations.


## Corollary for the usual two-index formulation

The hard instances translate uniformly into the computable presentations of [Eagle, Goldbring and McNicholl, §3.2.1](https://arxiv.org/abs/2602.06882). Translate each rational *-polynomial to its word, query its norm enclosure of width at most 2⁻ᵏ, and return the midpoint, whose error is at most 2⁻ᵏ⁻¹. The generator sequence and presented algebra do not change. The resulting algorithm can be specialized uniformly to the original program index. Pair each translated hard instance with the translated fixed reference to obtain the Σ¹₁ lower bound for the two-index isomorphism problem for simple AF algebras in their computable-presentation setting. The usual analytic upper bound is obtained by existentially quantifying dense maps witnessing an isometric algebra isomorphism. This translation is a mathematical corollary explained here, not a separately named Lean theorem about their specific indexing.
