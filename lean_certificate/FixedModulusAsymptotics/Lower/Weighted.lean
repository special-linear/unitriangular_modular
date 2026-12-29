module

public import FixedModulusAsymptotics.Lower.Counting.TraceLimit
public import FixedModulusAsymptotics.Lower.Counting.Bridge
import FixedModulusAsymptotics.Lower.Discretization.GridProof
import FixedModulusAsymptotics.Lower.Witnesses.W9m2
import FixedModulusAsymptotics.Lower.Witnesses.W9m5
import FixedModulusAsymptotics.Lower.Witnesses.W9m6
import FixedModulusAsymptotics.Lower.Witnesses.W9m7
import FixedModulusAsymptotics.Lower.Witnesses.W9m8
import FixedModulusAsymptotics.Lower.Witnesses.W9m9
import FixedModulusAsymptotics.Lower.Witnesses.W9m10
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Traces

set_option autoImplicit false

/-- The seven choices of transition weights. -/
inductive Parameters : ℕ → ℝ → ℝ → Prop
  | row2 : Parameters 2 (51587/100000) (6/1000)
  | row5 : Parameters 5 (49315/100000) (25/1000)
  | row6 : Parameters 6 (47522/100000) (40/1000)
  | row7 : Parameters 7 (45634/100000) (55/1000)
  | row8 : Parameters 8 (44048/100000) (67/1000)
  | row9 : Parameters 9 (42939/100000) (75/1000)
  | row10 : Parameters 10 (41939/100000) (82/1000)

open Path.Raw

/-- The checked norm bounds give a subquadratic logarithmic
bound on the continuation at the identity. -/
theorem envelope {m : ℕ} {z y : ℝ} (h : Parameters m z y) : Envelope z y := by
  cases h with
  | row2 =>
    have hh := Row2.book.conclusion Row2.good Row2.ok Row2.tests Row2.vectors Row2.initial
    norm_num [Input.data,Row2.book,Row2.input] at hh ⊢
    exact hh
  | row5 =>
    have hh := Row5.book.conclusion Row5.good Row5.ok Row5.tests Row5.vectors Row5.initial
    norm_num [Input.data,Row5.book,Row5.input] at hh ⊢
    exact hh
  | row6 =>
    have hh := Row6.book.conclusion Row6.good Row6.ok Row6.tests Row6.vectors Row6.initial
    norm_num [Input.data,Row6.book,Row6.input] at hh ⊢
    exact hh
  | row7 =>
    have hh := Row7.book.conclusion Row7.good Row7.ok Row7.tests Row7.vectors Row7.initial
    norm_num [Input.data,Row7.book,Row7.input] at hh ⊢
    exact hh
  | row8 =>
    have hh := Row8.book.conclusion Row8.good Row8.ok Row8.tests Row8.vectors Row8.initial
    norm_num [Input.data,Row8.book,Row8.input] at hh ⊢
    exact hh
  | row9 =>
    have hh := Row9.book.conclusion Row9.good Row9.ok Row9.tests Row9.vectors Row9.initial
    norm_num [Input.data,Row9.book,Row9.input] at hh ⊢
    exact hh
  | row10 =>
    have hh := Row10.book.conclusion Row10.good Row10.ok Row10.tests Row10.vectors Row10.initial
    norm_num [Input.data,Row10.book,Row10.input] at hh ⊢
    exact hh

/-- Replacing the exact root with a lower endpoint can only decrease
the weights in the counting inequality. -/
theorem estimate {m : ℕ} {z y t : ℝ} (h : Parameters m z y) (ht : 0 < t)
    (ht' : t < 1) (hlee : lee m t ≤ y/(1-y)) : TraceBound m z y t := by
  apply (envelope h).bound _ _ _ _ _ ht ht'.le hlee
  all_goals cases h <;> norm_num

end UnitriangularModularDiameter.FixedModulus.Traces
