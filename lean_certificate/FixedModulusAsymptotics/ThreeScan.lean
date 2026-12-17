module

public import FixedModulusAsymptotics.Signal
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Sweep

open Binary Finset


namespace Three

open Track

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

open Signal

def pending (b : Signal d) (w : V d) (i : I) (Y : V d) :=
  bonus (w i*Y i) (dot w b.key) (b.form Y)

theorem legal (c y h : R) (hc : c ≠ 0) : ok h (c*y) → ok h y := by
  simp [ok,hc,mul_eq_zero]

theorem scan (g A : G) (s : Finset I) (w : V d) (p i j : I) (k : ℕ)
    (hi : i ≤ p) (hj : p < j) (hw : w i ≠ 0) (hg : Head A p k)
    (he : ∀ a, a ≠ i → matrix A a = matrix g a)
    (hr : ∀ l, w i * matrix A i l = dot w (vec g s l))
    (Y : V d) (hy : Clean A p Y) (a : R) (ha : a*a=1) :
    ∃ B, Run A p i j Y a 1 (nz (w i*Y i)) (nz (w i*Y i)) B ∧
      B + (signals g s (win p j id)).gains w + pending (signals g s (win p j id)) w i Y ≤
      6*(win p j id).length + 2*visible g s (win p j id) w + 2*(k*budget 3 k)+1 := by
  induction j using Fin.induction generalizing Y a with
  | zero => simp at hj
  | succ e ih =>
    have hh : e.succ.val = e.castSucc.val + 1 := rfl
    by_cases h : p < e.castSucc
    · let l := win p e.castSucc id
      let F := signals g s l
      let y := vec g s e.castSucc
      let r := dot w y
      let H := w i * Y i
      let t := F.form (C g e.castSucc)
      let active := decide (y ≠ 0)
      have hr' : w i * matrix A i e.castSucc = r := hr _
      have h0 : active = false → r = 0 := by
        intro h
        have h' : y = 0 := by simpa [active] using h
        simp [r,h']
      obtain ⟨b,v,hb,hf,hn,hc⟩ :=
        choice a H (dot w F.key) r (F.form Y) t (Y e.castSucc) active ha h0
      have hv : w i * inc A e Y v i = H+v*r := by
        rw [inc,mul_add,mul_left_comm (w i) v,hr']
      have hm : w i * (matrix A i e.castSucc - b*(Y i+v*matrix A i e.castSucc)) =
          r-b*(H+v*r) := by
        rw [mul_sub,mul_left_comm (w i) b,hr']
        exact congrArg (fun z => r-b*z) hv
      have flow := realize H (matrix A i e.castSucc - b*(Y i+v*matrix A i e.castSucc)) (legal _ _ _ hw (by rw [hm]; exact hf)) hn
      obtain ⟨B,hB,ht⟩ := ih h _ (clean_inc hy h v) b hb
      rw [← hv] at flow
      have hR := Run.add hi h hb hB flow flow a
      refine ⟨_,hR,?_⟩
      have ha' (u : I) (hu : u ∈ l) : matrix A u = matrix g u := by
        obtain ⟨c,rfl⟩ := List.mem_ofFn.mp hu
        apply he
        intro h'
        have := congrArg Fin.val h'
        simp at this; omega
      have hu : F.form (inc A e Y v) = F.form Y + v*t :=
        Signal.update g A s l e Y v ha'
      have hP : pending (signals g s (l++[e.castSucc])) w i Y =
          if active then bonus H r (Y e.castSucc) else bonus H (dot w F.key) (F.form Y+Y e.castSucc*t) := by
        by_cases hy : y = 0
        · simp only [pending,snoc,Signal.add,show vec g s e.castSucc = y from rfl,ite_eq_left hy,
            show active = false by simp [active,hy],Bool.false_eq_true,ite_false]; rfl
        simp only [pending,snoc,Signal.add,show vec g s e.castSucc = y from rfl,ite_eq_right hy,
          show active = true by simp [active,hy],ite_true]; rfl
      have hG : (signals g s (l++[e.castSucc])).gains w = F.gains w + good (dot w F.key) r t := by
        rw [snoc]; rfl
      have hV : visible g s (l++[e.castSucc]) w = visible g s l w + nz r := by
        simp [visible,cols,r,y]
      have hW : win p e.succ id = l++[e.castSucc] := win_end _ _ h _
      rw [hW,hP,hG,hV,List.length_append,List.length_singleton]
      change B + F.gains w + pending F w i (inc A e Y v) ≤
        6*l.length + 2*visible g s l w + 2*(k*budget 3 k)+1 at ht
      rw [pending,hv,hu] at ht
      omega
    have hj' : e.succ.val = p.val+1 := by omega
    refine ⟨_,Run.init _ _ _ _ _ hg hj' _ _ _ hy _ _,?_⟩
    rw [List.length_eq_zero_iff.mp (show (win p e.succ id).length = 0 by rw [win_length]; omega)]
    simp [signals,empty,pending,bonus,visible,cols]

end Three

end Sweep

end UnitriangularModularDiameter.FixedModulus
