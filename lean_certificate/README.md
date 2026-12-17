# Unitriangular modular diameter

This Lake package has three libraries for *Unitriangular modular diameter* and
the accompanying notes.

- Import [`UnitriangularModularDiameter`](UnitriangularModularDiameter.lean) for
  the introduction through §2.1.
- Import [`FixedModulusDiameter`](FixedModulusDiameter.lean) for §3. It reuses
  the group and words from `UnitriangularModularDiameter.Basic` and the
  two-color normal form from `UnitriangularModularDiameter.Selectors`.
  Its theorems are in `UnitriangularModularDiameter.FixedModulus`.
- Import [`FixedModulusAsymptotics`](FixedModulusAsymptotics.lean) for the
  coefficient bounds in the two notes. It shares the definitions and namespace
  of `FixedModulusDiameter`. Both earlier libraries build independently.

| Paper | Lean module |
| --- | --- |
| Introduction, Remark 1, Definitions 1–2 | [Basic](UnitriangularModularDiameter/Basic.lean) |
| §1.1, Definitions 3–5, Lemmas 1–2, Remark 2, Corollary 1, Lemma 5 | [Selectors](UnitriangularModularDiameter/Selectors.lean) |
| §§1.2–1.3, Lemmas 3–4 and 6, Remark 3, Corollary 2 | [Reservoir](UnitriangularModularDiameter/Reservoir.lean) |
| §1.4, Lemmas 7–8 and Corollary 3 | [Interleavings](UnitriangularModularDiameter/Interleavings.lean) |
| §1.5 and the feasibility check in §2, Theorem 2 and Corollary 4 | [Diameter](UnitriangularModularDiameter/Diameter.lean) |
| §2.1, Theorem 1, Corollary 5, Lemmas 9–11, Remark 4 | [Bounds](UnitriangularModularDiameter/Bounds.lean) |
| §3, Propositions 1–3, finite bounds | [FixedModulusDiameter.Bounds](FixedModulusDiameter/Bounds.lean) |
| §3, admissible words and Lemma 13 | [Records](FixedModulusDiameter/Records.lean) |
| §3, Lemma 14 and Corollary 6 | [AdmissibleWords](FixedModulusDiameter/AdmissibleWords.lean) |
| §3, growth of D, cₘ and Cₘ, coefficient bounds | [Asymptotics](FixedModulusDiameter/Asymptotics.lean) |

## Build

From `lean_certificate`, run `lake build` for all three libraries,
`lake build FixedModulusDiameter` for §3 and its dependencies, or
`lake build FixedModulusAsymptotics` to check the coefficient bounds.
On a fresh checkout, `lake exe cache get` fetches precompiled Mathlib artifacts.
Elan selects the version in `lean-toolchain`, and Lake uses the revisions in
`lake-manifest.json`.

## Coefficient bounds and proof status

The theorem names follow the index in `unitriangular-diameter-asymptotics.md`.

- [Lower](FixedModulusAsymptotics/Lower.lean) states LG with the exact constant
  317/50, plus L2 and L4–L10. L4 transfers L2 by reduction modulo 2. The
  eight-place decimals are exact fractions with denominator 10⁸.
- [Upper](FixedModulusAsymptotics/Upper.lean) states U2–U17, U19, U23 and UG.
  In UG the outer limit superior varies the modulus. UB is an alias for the
  proved theorem `proposition3_limsup`. The statement `U3_ternary` records
  the sharper bound C₃ ≤ 81409/101262 from `ternary-diameter.md`.

The index entries obtained by evaluating LG have no separate declarations.
L3 uses its universal lower bound 1/2. L11–L17, L19 and L23 use its
logarithmic term.

The following results are independent of `sorry`.

- LG uses the local exclusions in [Exclusions](FixedModulusAsymptotics/Exclusions.lean)
  and the rational certificate proved in [Closure](FixedModulusAsymptotics/Closure.lean).
- U9 uses a finite two-coordinate check, pivot averaging and a bounded prefix.
  [Batch](FixedModulusAsymptotics/Batch.lean) accounts for the exceptional pivots.
- U10–U17, U19 and U23 use the path witnesses in
  [certificates](FixedModulusAsymptotics/certificates/). Lean checks each schedule,
  potential and transition in [Certificate](FixedModulusAsymptotics/Certificate.lean)
  and [Checks](FixedModulusAsymptotics/Checks.lean). Python with NumPy is needed
  only to regenerate the witnesses. U9 and the path certificates use
  `native_decide`, which trusts Lean's native compiler.
- UB reuses the §3 proof.

The remaining bounds have partial proofs. L2 and L4–L10 depend on
`Traces.estimate` in [Weighted](FixedModulusAsymptotics/Weighted.lean).
For U2–U8 and `U3_ternary`, the prices and amortization are proved in
[Prices](FixedModulusAsymptotics/Prices.lean) and
[Amortization](FixedModulusAsymptotics/Amortization.lean). Realizing the
prices by repeated eliminations remains open. For UG the finite profile
certificate and digit lift in [Mean](FixedModulusAsymptotics/Mean.lean)
remain open. Use `#print axioms` on a theorem to check its dependencies.

## Proofs in §3

- For Propositions 1–2, [Pivots](FixedModulusDiameter/Pivots.lean) tracks
  rightmost pivots and signed coefficients under one row operation.
  [Potential](FixedModulusDiameter/Potential.lean) counts compulsory steps,
  [Target](FixedModulusDiameter/Target.lean) evaluates the initial counts,
  and [Lower](FixedModulusDiameter/Lower.lean) reduces words modulo a prime.
- [Binary](FixedModulusDiameter/Binary.lean) proves Proposition 3 by
  signed binary sweeps. It clears the matched row by multiplying on the
  right by the inverse word.
- For Lemma 14, [Weights](FixedModulusDiameter/Weights.lean) bounds sums
  over sets of words. [Rules](FixedModulusDiameter/Rules.lean) verifies
  the local replacements. [Classification](FixedModulusDiameter/Classification.lean)
  separates the three return cases, and [Counting](FixedModulusDiameter/Counting.lean)
  proves the simultaneous estimates by induction on the allowed length.

## Translation notes

- Matrices have size `d + 1` and colors have type `Fin d`. Lean index `i`
  corresponds to paper index `i + 1`. The group uses Mathlib's general linear
  group and transvections over `ZMod m`. Diameter means the extended diameter
  of the undirected Cayley graph.
- Definition 2 uses the height condition `j - i ≥ k`. The printed upper
  bound `j - 3` for the row index is the case `k = 3`. In Corollary 1 the
  high-digit capacity is `K = M / s`, so its binary inventories come from
  `B(K)`.
- Lemma 5 records the signed multiplier as the product of the color signs.
  Reindexing a family on all residues by this unit restores parameter `u`.
  Reservoir signs are fixed per color and occurrence across the parameter family.
- In §2.1 the square pair `(h2 C, h2 C)` satisfies the capacity inequality.
  At `C = 2`, `(1, 2)` Pareto-dominates `(2, 2)`. The selector bound uses
  admissibility.
- Remark 4 uses the best eventual threshold for the allocation check in §2.
  Its exact second coefficient is twelve times the fourth root of 24, about
  26.56.
- In §3, `D n m` is the real value of `diameter (n - 1) m`. For `m ≥ 2` the
  graph is finite and connected. The limits `lowerCoefficient` and
  `upperCoefficient` hold `m` fixed. The statement `lowerCoefficient_ge`
  records the combined consequence of Proposition 1 and Corollary 6.
- Lemma 13 uses one bound for all colors, as required by the product over
  colors. Admissibility compares only the color sequences of shortest words,
  retaining all choices of signs that tie.
