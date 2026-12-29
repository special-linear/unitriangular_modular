module

public import FixedModulusAsymptotics.Upper.Sweeps.Push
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

variable {d m : ℕ}


abbrev Pair (m : ℕ) := ZMod m × ZMod m
variable [NeZero m]

def avg (P : Pair m → ℕ) (u v : Pair m) := ∑ t : ZMod m, P (v + t • u)

def Test (P : Pair m → ℕ) (B : ℕ) :=
  ∀ x, B < P x → ∀ y, m*B < avg P x y →
  ∀ z, m*(m*B) < avg (avg P x) y z →
  ∀ t, avg (avg (avg P x) y) z t ≤ m*(m*(m*B))

structure Window (m : ℕ) [NeZero m] where
  price : Pair m → ℕ
  scale : ℕ
  target : ℕ
  pos : 0 < scale
  test : Test price target
  cap : ∀ x, price x ≤ 500

def tally (P : Pair m → ℕ) : List (ZMod m) → ℕ
  | [] | [_] => 0
  | a::b::l => P (a,b) + tally P l

variable {I : Type} [Fintype I] [LinearOrder I]

def mix (s : Finset I) (i : I) (w x : I → ZMod m) : ZMod m :=
  x i + ∑ j ∈ s.filter (i < ·), w j * x j

def count (m : ℕ) [NeZero m] (I : Type) [Fintype I] [DecidableEq I] := Fintype.card (I → ZMod m)

private theorem sum_bound {α : Type} [Fintype α] {f : α → ℕ} {a b : ℕ}
    (h : ∀ i, a * f i ≤ b) : a * (∑ i, f i) ≤ b * Fintype.card α := by
  rw [Finset.mul_sum]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem line (F : (I → ZMod m) → Pair m)
    (h : ∀ w v t, F (w + (t : ZMod m) • v) = F w + t • F v)
    (P : Pair m → ℕ) (v : I → ZMod m) :
    ∑ w, avg P (F v) (F w) = m * ∑ w, P (F w) := by
  unfold avg
  rw [Finset.sum_comm]
  have he (t : ZMod m) : ∑ w, P (F w + t • F v) = ∑ w, P (F w) := by
    exact Fintype.sum_equiv (Equiv.addRight (t • v)) _ _ fun w => congrArg P (h w v t).symm
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul, ZMod.card]


private theorem strict (F : (I → ZMod m) → Pair m) (P : Pair m → ℕ) (B : ℕ)
    (h : ∀ w v t, F (w + (t : ZMod m) • v) = F w + t • F v)
    (hbad : B * count m I < ∑ w, P (F w)) :
    ∃ v, B < P (F v) ∧ (m*B) * count m I < ∑ w, avg P (F v) (F w) := by
  obtain ⟨v,hv⟩ : ∃ v, B < P (F v) := by
    by_contra! hh
    exact hbad.not_ge (by simpa [count] using
      (sum_bound (a := 1) (f := fun z => P (F z)) (by simpa using hh : ∀ z, 1 * P (F z) ≤ B)))
  exact ⟨v,hv,by rw [line F h P v,mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hbad (NeZero.pos m)⟩

namespace Window
variable (c : Window m)

private theorem mean (F : (I → ZMod m) → Pair m)
    (h : ∀ w v t, F (w + (t : ZMod m) • v) = F w + t • F v) :
    ∑ w, c.price (F w) ≤ c.target * count m I := by
  by_contra! hbad
  obtain ⟨x,hx,hx'⟩ := strict F _ _ h hbad
  obtain ⟨y,hy,hy'⟩ := strict F _ _ h hx'
  obtain ⟨z,hz,hz'⟩ := strict F _ _ h hy'
  obtain ⟨t,ht,_⟩ := strict F _ _ h hz'
  exact ht.not_ge (c.test _ hx _ hy _ hz _)

private theorem good (s : Finset I) (i : I) (x y : I → ZMod m)
    (h : ∃ j ∈ s, i < j ∧ (x j,y j) = (x i,y i)) :
    (∑ w, c.price (mix s i w x,mix s i w y)) ≤ c.target * count m I := by
  obtain ⟨j,hj,hij,hxy⟩ := h
  let L (w z : I → ZMod m) := ∑ k ∈ s.filter (i < ·), w k * z k
  let F (w : I → ZMod m) := (L w x,L w y)
  have he (w v : I → ZMod m) (t : ZMod m) : F (w + t • v) = F w + t • F v := by
    ext <;> simp [F,L,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  let e : I → ZMod m := fun k => if k = j then 1 else 0
  have he' : F e = (x i,y i) := by
    rw [← hxy]
    simp [F,L,e,ite_mul,hj,hij]
  have hh (w : I → ZMod m) : F (w+e) = (mix s i w x,mix s i w y) := by
    have := he w e 1
    rw [one_smul,one_smul,he',add_comm (F w)] at this
    exact this
  have ee : ∑ w, c.price (mix s i w x,mix s i w y) = ∑ w, c.price (F w) :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun w => congrArg c.price (hh w).symm
  rw [ee]
  exact c.mean F he


def err {m : ℕ} := m*m*500

theorem pair_mean (s : Finset I) (x y : I → ZMod m) :
    (∑ i ∈ s, ∑ w, c.price (mix s i w x,mix s i w y)) ≤
      (c.target*s.card + err (m := m)) * count m I := by

  classical
  let bad (i : I) := ¬ ∃ j ∈ s, i < j ∧ (x j,y j) = (x i,y i)
  have hcard : (s.filter bad).card ≤ m*m := by
    have inj : Set.InjOn (fun i => (x i,y i)) ↑(s.filter bad) := by
      intro i hi j hj he
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with hl|hl|hl
      · exact (hi' ⟨j,hj,hl,he.symm⟩).elim
      · exact hl
      exact (hj' ⟨i,hi,hl,he⟩).elim
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp [Fintype.card_prod,ZMod.card])
  unfold err
  calc
    _ ≤ ∑ i ∈ s, (c.target * count m I + if bad i then 500 * count m I else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : bad i
      · rw [ite_eq_left h]
        apply le_add_left
        unfold count
        simpa [mul_comm] using Finset.sum_le_sum (s := (univ : Finset (I → ZMod m)))
          (fun w _ => c.cap (mix s i w x,mix s i w y))
      rw [ite_eq_right h,add_zero]
      exact c.good s i x y (not_not.mp h)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        smul_eq_mul,smul_eq_mul]
      nlinarith [Nat.mul_le_mul_right (500 * count m I) hcard]


private theorem total (s : Finset I) (xs : List (I → ZMod m)) :
    2 * (∑ i ∈ s, ∑ w, tally c.price (xs.map (mix s i w))) ≤
      (c.target*s.card + err (m := m)) * count m I * xs.length := by
  match xs with
  | [] => simp [tally]
  | [a] => simp [tally]
  | a::b::l =>
    simp only [List.map_cons,tally,Finset.sum_add_distrib,List.length_cons]
    linarith [c.pair_mean s a b,total s l]

theorem choose (s : Finset I) (hs : s.Nonempty) (xs : List (I → ZMod m)) :
    ∃ i ∈ s, ∃ w, 2*tally c.price (xs.map (mix s i w))*s.card ≤
      (c.target*s.card + err (m := m))*xs.length := by
  let f (z : I × (I → ZMod m)) := tally c.price (xs.map (mix s z.1 z.2))
  obtain ⟨⟨i,w⟩,hi,hmin⟩ := exists_min_image (s ×ˢ univ) f (hs.product univ_nonempty)
  refine ⟨i,(mem_product.mp hi).1,w,?_⟩
  have hh : ∑ _ ∈ s ×ˢ (univ : Finset (I → ZMod m)), f (i,w) ≤ ∑ z ∈ s ×ˢ univ, f z :=
    sum_le_sum fun z hz => hmin z hz
  rw [sum_const,card_product,card_univ,smul_eq_mul,sum_product] at hh
  have h := (Nat.mul_le_mul_left 2 hh).trans (c.total s xs)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < count m I from Fintype.card_pos)
  unfold f at h
  unfold count at *
  linarith

end Window

end Sweep

end UnitriangularModularDiameter.FixedModulus
