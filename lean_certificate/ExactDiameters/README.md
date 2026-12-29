# Exact diameters

Import [`ExactDiameters`](../ExactDiameters.lean) for the full list
`exactValues` and the theorem `diameter_of_mem`. All 21 equalities are in
the namespace `UnitriangularModularDiameter.Exact`. In `diameter_n_mod_m`,
`n` is the matrix size. Lean's `diameter` takes the number of adjacent
generators, so the equality has the form `diameter (n - 1) m = k`.

See the [build instructions](../README.md#building-exactdiameters-from-a-fresh-clone)
for prerequisites, checking individual results and resuming a long build.

## Find a result

Select the modulus in the row for the matrix size. Each file in
[Results](Results/) proves one equality. For example, the single-case
import for `diameter_7_mod_5` is `ExactDiameters.Results.SevenFive`.

| Matrix size | Modulus |
|---|---|
| 5 | [17](Results/FiveMod17.lean), [18](Results/FiveMod18.lean), [19](Results/FiveMod19.lean), [20](Results/FiveMod20.lean) |
| 6 | [7](Results/SixSeven.lean), [8](Results/SixEight.lean), [9](Results/SixNine.lean), [10](Results/SixTen.lean), [11](Results/SixEleven.lean), [12](Results/SixTwelve.lean) |
| 7 | [4](Results/SevenFour.lean), [5](Results/SevenFive.lean), [6](Results/SevenSix.lean), [7](Results/SevenSeven.lean) |
| 8 | [3](Results/EightThree.lean), [4](Results/EightFour.lean), [5](Results/EightFive.lean) |
| 9 | [2](Results/BinaryNine.lean), [3](Results/NineThree.lean) |
| 10 | [2](Results/BinaryTen.lean) |
| 11 | [2](Results/BinaryEleven.lean) |

## Follow a proof

[Metric](Metric.lean) relates signed word length to the diameter.
[Coordinates](Coordinates.lean) constructs matrices,
[Symmetry](Symmetry.lean) preserves distances under changes of orientation,
and [Threshold](Threshold.lean) turns coverage at one distance into a global
upper bound. [Common](Common/) contains shared column, orbit and bit operations.

| Part of the argument | Sources |
|---|---|
| Lower witnesses and exclusion of shorter words | [Lower](Lower.lean), [Exclusions](Exclusions/) |
| Size five by double insertion | [Insertion](Insertion.lean), [gap calculations](Insertion/) |
| Upper bounds for the other sizes | [Upper](Upper.lean), [Sweeps](Sweeps.lean), [Lifts](Lifts/) |
| Size six and the lifts to size seven | [Six](Six/), [Seven](Seven/) |
| Row and column reductions in sizes seven to nine | [Frames](Frames/), [Joint](Joint/), [Arithmetic](Arithmetic/), [Bands](Bands/) |
| Binary cases in sizes nine to eleven | [Binary](Binary/), [Tower](Binary/Tower/), [Boundary](Binary/Boundary/), [Intervals](Binary/Intervals/) |

## Computations and certificates

Each topic under [ExactComputations](../ExactComputations/) is a Lake
source directory. It contains native search code and, where needed, an
`ExactDiameters/` subdirectory for the finite checks. This keeps the original
module names and allows Lake to reuse unchanged computations independently.
For example, [BinaryFlagSearch](../ExactComputations/Lower/BinaryFlagSearch.lean)
implements a search, [BinaryCases](../ExactComputations/Lower/ExactDiameters/BinaryCases.lean)
evaluates it, and [BinaryProof](Exclusions/BinaryProof.lean) proves its correctness.

The [middle words](../ExactComputations/Insertion/ExactDiameters/certificates/)
and [short products](../ExactComputations/Witnesses/ExactDiameters/certificates/Products.txt)
are read relative to the files that use them. The latter file is shared by
`Representatives`, `BinaryLadder` and `SixPacked`.

For a new proof here, use its dotted path below `ExactDiameters` and import
it from the appropriate result. For a new computation, register its source
directory and module in [lakefile.toml](../lakefile.toml). The
[build script](../check_exact.py) reads those declarations.
