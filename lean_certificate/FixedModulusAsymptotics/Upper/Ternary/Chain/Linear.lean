module

public import FixedModulusAsymptotics.Upper.Ternary.Chain.Choices
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Ternary

namespace Chain

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three Pending

open Conflict Pending.Graph

variable {f g : Read} {B C : Columns} {i j n : ℕ} {u U z : Col} {l : List Col}
    {d d' : Data} {x y : R} {price : ℚ} {sealed : Bool}


variable {Y : Col}

theorem actual_read (h : Good d j) (hn : d.q ≠ none) (x y : R) (a : R)
    (hd : d.L Y = d.D (prior (d.state j) (d.L z) x y a)) :
    let s := d.state j
    let A := d.L z
    d.L (tailCol x z Y) = A-x*d.D (shift s A x y) ∧
    (second s A x y ≠ 0 → d.L (tailCol x z Y) = coeff s A x y) := by
  by_cases hx : x = 0
  · simp [hx,tailCol,coeff]
  simp only [prior,hx,ne_eq,not_false_eq_true,ite_true] at hd
  refine ⟨by simp [tailCol,hd],?_⟩
  intro he
  rw [← actual_coeff h hn hx _ _ he]
  simp [tailCol,hd]

theorem next_eval (h : Good d j) (hb : Tri B) (hY : Above Y j) (ban : Bool)
    (x y a : R)
    (hd : d.q ≠ none → d.L Y = d.D (prior (d.state j) (d.L (B j)) x y a)) :
    let s := d.state j
    let A := d.L (B j)
    let r := next d j ban A x y
    r.q ≠ none → r.L (advanceY x (chooseT s A x y a) (B j) Y) = r.D a := by
  let s := d.state j
  let A := d.L (B j)
  let r := next d j ban A x y
  intro s' A' r' hn
  have hh : r.q.isSome = true := Option.isSome_iff_ne_none.mpr hn
  let t := chooseT s A x y a
  change (if r.q.isSome then nextL d j s A x y else 0)
    (advanceY x t (B j) Y) = nextD d s A x y a
  rw [ite_eq_left hh,nextL,nextD]
  by_cases he : second s A x y = 0
  · have hp : d.q ≠ none := by
      change response j d.q (second s A x y) _ ≠ none at hn
      simpa [response,he] using hn
    obtain ⟨ha,_⟩ := actual_read h hp x y a (hd hp)
    rw [ite_eq_left he,ite_eq_left he,← ha,extend_eval _ _ _ _ _ _ (hY j le_rfl) (hb.diag j),
      tailCol,map_sub,map_smul,smul_eq_mul,hd hp]
  rw [ite_eq_right he,ite_eq_right he]
  change _ * advanceY x t (B j) Y j = _
  rw [advanced_diag hb hY]

theorem next_line (h : Good d j) (ban : Bool) (x y a : R)
    (hd : d.q ≠ none → d.L Y = d.D (prior (d.state j) (d.L (B j)) x y a))
    (hl : ∀ W, line d.q C j W = d.L W)
    (hc : C j = tailCol x (B j) Y) :
    let r := next d j ban (d.L (B j)) x y
    ∀ W, line r.q C (j+1) W = r.L W := by
  intro r W
  let s := d.state j
  let A := d.L (B j)
  change line r.q C (j+1) W = (if r.q.isSome then nextL d j s A x y else 0) W
  by_cases hn : r.q = none
  · simp [hn,line]
  rw [ite_eq_left (Option.isSome_iff_ne_none.mpr hn),nextL]
  change line (response j d.q (second s A x y) (hit s ban A x y)) C _ _ = _
  change response j d.q (second s A x y) _ ≠ none at hn
  by_cases he : second s A x y = 0
  · simp only [response,he,dite_true,ite_true] at hn ⊢
    exact line_extend d h.valid hl _ (fun h => by rw [hc]; exact (actual_read ‹Good d j› h x y a (hd h)).1) W hn
  have hh : hit s ban A x y = false := by
    simpa [response,he] using hn
  simp only [response,he,dite_false,ite_false,hh,Bool.false_eq_true,line]
  rw [form_start _ _ _ le_rfl]; rfl

theorem next_test (h : Good d j) (x y a : R)
    (hd : d.q ≠ none → d.L Y = d.D (prior (d.state j) (d.L (B j)) x y a))
    (hl : ∀ W, line d.q C j W = d.L W) (hc : C j = tailCol x (B j) Y)
    {p : Last ℕ} (hp : d.q = some p) (hz : second (d.state j) (d.L (B j)) x y ≠ 0) :
    p.r * form C p.loc j (C j) = coeff (d.state j) (d.L (B j)) x y := by
  have hn : d.q ≠ none := ne_of_eq_of_ne hp (by simp)
  have he := hl (C j)
  rw [hp,line] at he
  rw [he,hc]
  exact (actual_read h hn x y a (hd hn)).2 hz

end Chain

end Ternary

end UnitriangularModularDiameter.FixedModulus
