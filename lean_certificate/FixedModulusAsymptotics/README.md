# Fixed-modulus coefficient bounds

Import [`FixedModulusAsymptotics`](../FixedModulusAsymptotics.lean) for all 29
public bounds in `UnitriangularModularDiameter.FixedModulus`. For one side,
import `FixedModulusAsymptotics.Lower` or `FixedModulusAsymptotics.Upper`.
The [definitions](../FixedModulusDiameter/Asymptotics.lean) take the liminf
and limsup of the diameter divided by the square of the matrix size, with
the modulus fixed.

## Lower bounds

[Lower.lean](Lower.lean) states all nine lower bounds.

| Bounds | Proof |
|---|---|
| `LG` | [Exclusions](Lower/Refined/Exclusions.lean) and [Closure](Lower/Refined/Closure.lean) give the word count with logarithmic base 317/50. |
| `L2`, `L5`–`L10` | [Weighted](Lower/Weighted.lean) applies the weighted trace estimate with seven sets of [witnesses](Lower/Witnesses/). |
| `L4` | [Reduction](Lower/Reduction.lean) transfers `L2` by reduction modulo 2. |

For the trace estimate, [Bridge](Lower/Counting/Bridge.lean) connects the
finite word count to the diameter. [Operators](Lower/Operators/) develops
the transition operators. [Simultaneous](Lower/Norms/Simultaneous.lean) and
[TailTests](Lower/Norms/TailTests.lean) bound their norms.
[Discretization](Lower/Discretization/) proves the integer and grid tests
used by the `W8m*` and `W9m*` modules.

## Upper bounds

[Upper.lean](Upper.lean) states the 20 upper bounds. The shared arguments
for summing deletion costs are in [Common](Upper/Common/), and
[Sweeps](Upper/Sweeps/) contains the common row and column operations.

| Bounds | Proof |
|---|---|
| `UB` | Alias for [`proposition3_limsup`](../FixedModulusDiameter/Asymptotics.lean) from §3. |
| `U2` | [Cross](Upper/Binary/Cross.lean) and [Pivots](Upper/Binary/Pivots.lean) supply the cut and three masks. [BinaryMove](Upper/Binary/BinaryMove.lean) handles deletion, including truncated rows. |
| `U3` | [TernaryBound](Upper/Ternary/TernaryBound.lean) combines the paired sweeps and the credit for doubles. See the proof sequence below. |
| `U4` | [Parity](Upper/Four/Parity.lean) and [FourBound](Upper/Four/FourBound.lean) handle the three parity trials and all deletion cases. |
| `U5` | [FiveStep](Upper/Five/FiveStep.lean) treats adjacent differences. [FiveMean](Upper/Five/FiveMean.lean) averages the direct and paired costs. |
| `U6`, `U8` | [Mix](Upper/Windows/Mix.lean), [Offer](Upper/Windows/Offer.lean) and [Finish](Upper/Windows/Finish.lean) combine two-coordinate averages, paired sweeps and the boundary estimate. |
| `U7` | [Credit](Upper/Seven/Credit.lean) gives the projection average. [Act](Upper/Sweeps/Act.lean) tracks support after a sweep. [SevenBound](Upper/Seven/SevenBound.lean) takes the limit. |
| `U9` | [Nine](Upper/Nine/) combines a two-coordinate check, pivot averaging and a bounded prefix. [Batch](Upper/Nine/Batch.lean) accounts for exceptional pivots. |
| `U10`–`U17`, `U19`, `U23` | [Certificate](Upper/Schedules/Certificate.lean) and [Checks](Upper/Schedules/Checks.lean) verify schedules, potentials and transitions. [PathBound](Upper/Schedules/PathBound.lean) derives the diameter bound. |
| `UG` | [Radix](Upper/Radix/) proves the radix-19 estimate. The outer limsup varies the modulus after taking the limsup over matrix size. |

### Following the ternary proof

1. [Pending](Upper/Ternary/Pending/) sets up continuation costs and their mean.
2. [Conflict](Upper/Ternary/Conflict/) derives the paired block estimate in
   [Play](Upper/Ternary/Conflict/Play.lean).
3. [Chain](Upper/Ternary/Chain/) and [Game](Upper/Ternary/Game/) lead to
   [BlockPrice](Upper/Ternary/Game/BlockPrice.lean) for a direct sweep followed
   by a paired sweep.
4. [Restart](Upper/Ternary/Realization/Restart.lean) treats the last visible
   site. [Cleanup](Upper/Ternary/Realization/Cleanup.lean) charges dependent
   columns to lost rank. [Action](Upper/Ternary/Realization/Action.lean)
   applies the cheaper sweep.

### Following the radix-19 proof

[DigitCheck](Upper/Radix/DigitCheck.lean) and
[DigitIncrement](Upper/Radix/DigitIncrement.lean) check the certificate.
[Recoding](Upper/Radix/Recoding.lean) proves uniformity of the shifted digits,
[Carry](Upper/Radix/Carry.lean) controls their final carry and
[Assembly](Upper/Radix/Assembly.lean) bounds the cost of writing a row.
[Deletion](Upper/Radix/Deletion.lean) proves the recurrence used by
[Mean](Upper/Radix/Mean.lean).

## Building and checking

Run `lake build FixedModulusAsymptotics` from `lean_certificate`, or use
`lake build +FixedModulusAsymptotics.Lower` or
`lake build +FixedModulusAsymptotics.Upper` for one side. The library is
also part of the default `lake build`. Finite checks using `native_decide`
trust Lean's native compiler. Some take several minutes to rebuild.

Lean reads the checked-in [certificates](certificates/) directly.
Python is only needed to regenerate them. Each script writes its output
beside the script, replacing the corresponding witness files.

| Files | Generator | Requirements |
|---|---|---|
| `W8-*.txt`, `W9-*.txt` | [generate_trace.py](certificates/generate_trace.py) | Python 3 |
| `U*.txt` | [generate.py](certificates/generate.py) | Python 3 and NumPy |
| `P5-local.txt`, `P5-states.txt` | [generate_mean.py](certificates/generate_mean.py) | Python 3 and NumPy, uses `generate.py` |
