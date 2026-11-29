# Unitriangular modular diameter

Lean statements for the paper "Unitriangular Modular Diameters" (?) through §2.1.
Import [`UnitriangularModularDiameter`](UnitriangularModularDiameter.lean) to use
the full library. Each theorem body is a `sorry` placeholder.

| Paper | Lean module |
| --- | --- |
| Introduction, Remark 1, Definitions 1–2 | [Basic](UnitriangularModularDiameter/Basic.lean) |
| §1.1, Definitions 3–5, Lemmas 1–2, Remark 2, Corollary 1, Lemma 5 | [Selectors](UnitriangularModularDiameter/Selectors.lean) |
| §§1.2–1.3, Lemmas 3–4 and 6, Remark 3, Corollary 2 | [Reservoir](UnitriangularModularDiameter/Reservoir.lean) |
| §1.4, Lemmas 7–8 and Corollary 3 | [Interleavings](UnitriangularModularDiameter/Interleavings.lean) |
| §1.5 and the feasibility check in §2, Theorem 2 and Corollary 4 | [Diameter](UnitriangularModularDiameter/Diameter.lean) |
| §2.1, Theorem 1, Corollary 5, Lemmas 9–11, Remark 4 | [Bounds](UnitriangularModularDiameter/Bounds.lean) |

## Build

With Elan and Git on your PATH, run `lake build` from `lean_certificate`.
On a fresh checkout, `lake exe cache get` fetches precompiled Mathlib artifacts.
Elan selects the version in `lean-toolchain`, and Lake uses the revisions in
`lake-manifest.json`. The build emits the expected `sorry` warnings.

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
