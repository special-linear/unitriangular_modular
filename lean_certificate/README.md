# Unitriangular modular diameter

This Lake package formalizes results from *Diameters of unitriangular groups over residue class rings*
and further bounds on the asymptotic diameter.

- Import [`UnitriangularModularDiameter`](UnitriangularModularDiameter.lean) for
  the introduction through §2.1.
- Import [`FixedModulusDiameter`](FixedModulusDiameter.lean) for §3. It reuses
  the group and words from `UnitriangularModularDiameter.Basic` and the
  two-color normal form from `UnitriangularModularDiameter.Selectors`.
  Its theorems are in `UnitriangularModularDiameter.FixedModulus`.
- Import [`FixedModulusAsymptotics`](FixedModulusAsymptotics.lean) for the
  bounds on the leading coefficients cₘ and Cₘ. It shares the definitions
  and namespace of `FixedModulusDiameter`. Both earlier libraries build
  independently.
- Import [`ExactDiameters`](ExactDiameters.lean) for 21 exact values. This
  library has a [separate build procedure](#building-exactdiameters-from-a-fresh-clone).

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

From `lean_certificate`, run `lake build` for the three default libraries,
`lake build FixedModulusDiameter` for §3 and its dependencies, or
`lake build FixedModulusAsymptotics` to check the coefficient bounds.
On a fresh checkout, `lake exe cache get` fetches precompiled Mathlib artifacts.
Elan selects the version in `lean-toolchain`, and Lake uses the revisions in
`lake-manifest.json`.

## Exact diameters

Import [`ExactDiameters`](ExactDiameters.lean) for the 21 finite results.
In the namespace
`UnitriangularModularDiameter.Exact`, the theorem `diameter_of_mem` gives
`diameter (n - 1) m = k` for every triple `(n, m, k)` in `exactValues`.
The finite checks use Lean's native compiler through `native_decide` and
`bv_decide`. To inspect the combined dependencies, import `ExactDiameters`
and run `#print axioms UnitriangularModularDiameter.Exact.diameter_of_mem`.

The [source map](ExactDiameters/README.md) links the individual theorems
to the proofs and explains where the native checks live.

### Building ExactDiameters from a fresh clone

Plain `lake build` skips `ExactDiameters`. For a first build, we recommend
[`check_exact.py`](check_exact.py). Several checks build large distance tables.
The script asks Lake to build one local target at a time in dependency order
to limit peak memory use. A single target can still use several CPU cores
and substantial RAM. Allow several days for a full build on a desktop.

Install Git, Elan and Python 3.11 or newer. Elan provides the project's
pinned Lean and Lake toolchain. The script uses only the Python standard
library. If your Python command is `python3`,
substitute it for `python` below. Starting at the repository root, run

```sh
cd lean_certificate
lake exe cache get
python check_exact.py
```

The cache command downloads precompiled Mathlib dependencies. The final
command builds the local checks, all 21 results and the combined theorem.
You can also run `lake build ExactDiameters` directly without Python. Lake
may then build several memory-intensive checks at once.

### Checking selected results and resuming

Run these commands from `lean_certificate`. The [source map](ExactDiameters/README.md)
lists the module for each matrix size and modulus.

| Goal | Command |
|---|---|
| Preview the full dependency order without running Lake | `python check_exact.py --plan` |
| Preview the targets needed for size 7 modulo 5 | `python check_exact.py --plan SevenFive` |
| Build that result and its dependencies | `python check_exact.py SevenFive` |
| Build two results, sharing common dependencies | `python check_exact.py SevenFive EightThree` |

You can use a unique short name such as `SevenFive`, a path such as
`Results.SevenFive`, or the full module name `ExactDiameters.Results.SevenFive`.

**To resume after an interruption**, keep `.lake/` and rerun the same command.
Lake reuses completed targets that are still up to date. An interrupted
computation restarts from the beginning of that target. If a target fails,
the script stops and shows Lake's diagnostics. Fix the reported problem
before rerunning the command.

## Coefficient bounds and proof status

The names `L` and `U` with a numerical suffix denote lower and upper
bounds for that modulus. `LG`, `UB` and `UG` are general bounds.

- [Lower](FixedModulusAsymptotics/Lower.lean) states LG with the exact constant
  317/50, plus L2 and L4–L10. L4 transfers L2 by reduction modulo 2. The
  eight-place decimals are exact fractions with denominator 10⁸.
- [Upper](FixedModulusAsymptotics/Upper.lean) states U2–U17, U19, U23 and UG.
  In UG the outer limit superior varies the modulus. UB is an alias for the
  proved theorem `proposition3_limsup`. U3 gives C₃ ≤ 81409/101262
  and U6 gives C₆ ≤ 123/104.

Specializing LG gives c₃ ≥ 1/2. Its logarithmic term supplies the lower
bounds for moduli 11–17, 19 and 23.

All 29 public bound names, including UB, are independent of `sorry`.

See the [coefficient bounds source map](FixedModulusAsymptotics/README.md)
for the proof of each bound, the finite checks and the certificate generators.
The finite checks use `native_decide`, which trusts Lean's native compiler.

To check dependencies, import `FixedModulusAsymptotics` and use, for example,
`#print axioms UnitriangularModularDiameter.FixedModulus.U3`.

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

## Translation conventions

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
