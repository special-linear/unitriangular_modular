module

public import ExactDiameters.Six.Chart.FoldedSolve
public import ExactDiameters.Common.Orbits

/-! # Minimizing the column score in a representation problem -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.FoldedSix

set_option autoImplicit false

open Fin.CommRing

variable {q cap target radius : ℕ} {a : ByteArray} {c : Chart} {ps : Plans q}
    {b y : E q} {p : Lift q} {keys : List ℕ}

def Named (keys : List ℕ) (g : E q) : Prop :=
  ∃ k ∈ keys, Represents (decode g) (ofKey 5 (q+1) k)

theorem named_mirror (h : Named keys (mirror b)) : Named keys b := by
  obtain ⟨k,hk,hr⟩ := h
  exact ⟨k,hk,hr.of_reflect (decode_mirror b)⟩

theorem named_inv (h : Named keys (inv b)) : Named keys b := by
  obtain ⟨k,hk,hr⟩ := h
  rw [decode_inv] at hr
  exact ⟨k,hk,hr.of_inv⟩

theorem named_flip {s : ℕ} (hs : s < 32) (h : Named keys (flip s b)) : Named keys b := by
  obtain ⟨k,hk,hr⟩ := h
  exact ⟨k,hk,hr.of_signs _ (matrix_flip s hs b)⟩

theorem exceptional_named (h : exceptional keys b = true) : Named keys b := by
  obtain ⟨k,hk,ha⟩ := List.any_eq_true.mp h
  obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp ha
  have he := undo_signs _ (matrix_flip s (List.mem_range.mp hs) (read q k))
  rw [read_key,decode_pack] at he
  refine ⟨k,hk,decode (flip s (pack (ofKey 5 (q+1) k))),colors s,?_,he⟩
  simp only [Bool.or_eq_true, beq_iff_eq, read_key] at hh
  rcases hh with ((rfl|rfl)|rfl)|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (by rw [decode_mirror, reflect_reflect])))
  · exact Or.inr (Or.inl (by rw [decode_inv, inv_inv]))
  · exact Or.inr (Or.inr (Or.inr (by rw [reflected_inverse (decode_mirror _),
      decode_inv, inv_inv, reflect_reflect])))

theorem good_spec {v : ℕ} (h : good ps radius v = true) :
    let p := get ps v
    let u := normal q v
    col p.build = v ∧ p.first.length ≤ radius ∧
    ((q+1)%2 = 1 ∨ shade p.build = p.first.length % 2) ∧
    p.score = (get ps u).score ∧ normal q u = u ∧
    ∃ s < 32, col (flip s (column q v)) = u := by
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, and_assoc] at h
  exact h

def Minimal (ps : Plans q) (y : E q) : Prop :=
  let v := (get ps (col y)).score
  v ≤ (get ps (col (inv y))).score ∧ v ≤ (get ps (col (mirror y))).score ∧
  v ≤ (get ps (col (mirror (inv y)))).score

theorem least_uncovered (hv : every (good ps radius) (count q) = true)
    (hb : High target (decode b)) (hn : ¬Named keys b) :
    ∃ y : E q, High target (decode y) ∧ ¬Named keys y ∧
      normal q (col y) = col y ∧ Minimal ps y := by
  classical
  let score (x : E q) := (get ps (col x)).score
  have ex : ∃ t, ∃ x, len x = len b ∧ ¬Named keys x ∧ score x = t :=
    ⟨_,b,rfl,hn,rfl⟩
  obtain ⟨x,hx,hxn,hp⟩ := Nat.find_spec ex
  obtain ⟨_,_,_,hs,hu,s,hs',he⟩ := good_spec (every_spec hv _ (col_lt x))
  have he' : col (flip s x) = normal q (col x) := by
    conv at he => lhs; simp only [col, flip, column, head_push, drop_push]
    exact he
  let y := flip s x
  have hy : len y = len b := (len_flip s hs' x).trans hx
  have hyn : ¬Named keys y := fun h => hxn (named_flip hs' h)
  have hy' : score y = Nat.find ex := by
    unfold score y; rw [he', ← hs]; exact hp
  have best (z : E q) (h : len z = len y) (hnz : ¬ Named keys z) : score y ≤ score z := by
    rw [hy']
    exact Nat.find_min' ex ⟨z,h.trans hy,hnz,rfl⟩
  refine ⟨y,?_,hyn,?_,?_,?_,?_⟩
  · unfold len at hy
    rwa [High,hy]
  · unfold y; rw [he', hu]
  · exact best _ (len_inv y) (fun h => hyn (named_inv h))
  · exact best _ (len_mirror y) (fun h => hyn (named_mirror h))
  · exact best _ ((len_mirror _).trans (len_inv y)) (fun h => hyn (named_inv (named_mirror h)))

theorem shade_len (hm : 2 ∣ q+1) (b : E q) : shade b = len b % 2 := by
  have h := congrArg ZMod.val (parity_length hm (decode b))
  simp only [parity, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← add_assoc, ZMod.val_natCast] at h
  exact h

theorem shade_mul (hm : 2 ∣ q+1) (b c : E q) :
    shade (mul b c) = (shade b + shade c) % 2 := by
  let sum (x : E q) := x.a01+x.a12+x.a23+x.a34+x.a45
  have he : sum (mul b c) = sum b + sum c := by simp only [sum, mul]; ac_rfl
  change (sum (mul b c)).val % 2 = ((sum b).val % 2 + (sum c).val % 2) % 2
  rw [he, Fin.val_add, Nat.mod_mod_of_dvd _ hm, Nat.add_mod]

theorem eligible_of_high (ha : valid q c a cap = true) (hb : col b = 0)
    (hy : High target (decode y)) (he : mul p.build (inv b) = y)
    (hp : len p.build ≤ p.first.length)
    (hs : (q+1)%2 = 1 ∨ shade p.build = p.first.length % 2) :
    eligible q c a target p.first.length (block b) (row b) = true := by
  have hl : len (mul p.build (inv b)) ≤ len p.build + len (inv b) := (model q).len_mul _ _
  rw [he,len_inv] at hl
  have h₁ : target ≤ len y := hy.1
  have h₂ := subgroup_bound ha b hb
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, join_eta hb]
  refine ⟨show target ≤ estimate c a b + p.first.length by omega,?_⟩
  rcases hs with ho|hs
  · exact Or.inl ho
  by_cases hm : 2 ∣ q+1
  · have hh := congrArg ZMod.val (hy.2 hm)
    simp only [ZMod.val_natCast] at hh
    change len y % 2 = target % 2 at hh
    have hu := shade_mul hm p.build (inv b)
    rw [he, shade_len hm y, hh, hs, shade_len hm (inv b), len_inv, ← shade_len hm b] at hu
    right
    omega
  · left; omega

end UnitriangularModularDiameter.Exact.FoldedSix
