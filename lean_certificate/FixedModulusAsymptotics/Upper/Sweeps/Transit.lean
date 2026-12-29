module

public import FixedModulusAsymptotics.Upper.Sweeps.Track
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


namespace Track

variable {d m : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
def seg {α : Type} (p j : I) (f : I → α) := List.ofFn fun a : Fin (j.val-p.val) =>
  f ⟨p.val+1+a.val,by omega⟩

@[simp] theorem length_seg {α : Type} (p j : I) (f : I → α) :
    (seg p j f).length = j.val-p.val := by simp [seg]

theorem seg_eq {α : Type} {p j : Fin (d+1)} {f g : Fin (d+1) → α}
    (h : ∀ l, p < l → l ≤ j → f l = g l) : seg p j f = seg p j g := by
  unfold seg; congr 1; funext l; apply h <;> simp [Fin.lt_def,Fin.le_def] <;> omega

theorem seg_start {α : Type} (e : Fin d) (j : I) (he : e.succ ≤ j) (f : I → α) :
    seg e.castSucc j f = f e.succ :: seg e.succ j f := by
  simp [Fin.le_def] at he
  apply List.ext_getElem
  · simp; omega
  rintro (_|i) h h'
  · simp [seg]; rfl
  simp [seg]
  congr 1
  apply Fin.ext; simp; omega

theorem seg_end {α : Type} (p j : I) (h : p < j) (f : I → α) :
    seg p j f = win p j f ++ [f j] := by
  apply List.ext_getElem
  · simp; omega
  intro i hi hj
  rw [List.getElem_append]
  split
  · simp [seg,win]
  rename_i hle
  simp at hi hj hle
  simp [seg]
  congr 1
  apply Fin.ext; simp; omega


variable [Fact (Nat.Prime m)]

def vec (g : G) (s : Finset I) (j : I) : Vec m I := fun i => if i ∈ s then matrix g i j else 0
def size (g : G) (s : Finset I) (p j : I) := support (seg p j (vec g s))

theorem size_le (g : G) (s : Finset I) (p j : I) : size g s p j ≤ j.val-p.val := by
  have aux (l : List (Vec m I)) : support l ≤ l.length := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      change live x + support l ≤ l.length+1
      unfold live; split <;> omega
  simpa [size] using aux (seg p j (vec g s))

theorem edge_move (g : G) (e : Fin d) (v : (ZMod m)) (j : I) (he : e.succ ≤ j)
    (ht : Tail j.val g) :
    ∃ H : G, Tail j.val H ∧
      (∀ a, matrix H a e.succ = matrix g a e.succ + v*matrix g a e.castSucc) ∧
      (∀ l < e.castSucc, matrix g l = M l → matrix H l = M l) ∧
      (∀ l, l ≠ e.succ → C H l = C g l) ∧
      ∀ n, Cost H n → Cost g (n+mag v) := by
  obtain ⟨z,rfl,hz⟩ := signed v
  refine ⟨g*X e z,ht.mul (tailX e z (by simp [Fin.le_def] at he; omega)),
    fun _ => col _ _ _ _,?_,fun _ hl => funext fun _ => other _ _ _ _ _ hl,?_⟩
  · intro l hl hh
    funext a
    by_cases h : a = e.succ
    · subst a
      rw [col,hh,Matrix.one_apply_ne hl.ne,mul_zero,add_zero]
    rw [other _ _ _ _ _ h,hh]
  intro n hn
  have := hn.mul (costX (m := m) e z).inv
  rwa [mul_inv_cancel_right,hz] at this

theorem act (f : Vec m I → (ZMod m)) (α : (ZMod m)) (ha : α ≠ 0) (s : Finset I) (i j : I)
    (F : I → Vec m I) {xs : List (Vec m (Fin (d+1)))} {u : (ZMod m)} {w : Vec m (Fin (d+1))} {n t : ℕ}
    (h : Pass f u w xs n t) (p : I) (hp : p ≤ j) (hx : seg p j F = xs)
    (hu : u ≠ 0) (g : G) (ht : Tail j.val g) (hi : α*matrix g i p = u)
    (hw : ∀ a ∈ s, matrix g a p = u*w a)
    (hr : ∀ l, p < l → l ≤ j → α*matrix g i l = f (F l))
    (hf : ∀ l, p < l → l ≤ j → ∀ a ∈ s, matrix g a l = F l a) :
    ∃ H : G, Tail j.val H ∧ (∀ l ≤ p, C H l = C g l) ∧
      (∀ l, p < l → l ≤ j → matrix H i l = 0) ∧ size H s p j ≤ t ∧
      (∀ l < p, matrix g l = M l → matrix H l = M l) ∧
      ∀ k, Cost H k → Cost g (k+n) := by
  induction h generalizing g p with
  | nil =>
    have : p = j := by have := congrArg List.length hx; simp at this; omega
    subst p
    exact ⟨g,ht,fun _ _ => rfl,fun _ h h' => (h.not_ge h').elim,
      (size_le _ _ _ _).trans (by omega),fun _ _ h => h,fun _ h => h⟩
  | @cons x w xs n t u b hb _ ih =>
    have hlt : p < j := by have := congrArg List.length hx; simp at this; omega
    obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.castSucc = p := ⟨⟨p.val,by omega⟩,rfl⟩
    have he : e.succ ≤ j := by simp [Fin.lt_def] at hlt; simp [Fin.le_def]; omega
    have hel : e.castSucc < e.succ := by simp [Fin.lt_def]
    rw [seg_start e j he,List.cons.injEq] at hx
    obtain ⟨rfl,hx⟩ := hx
    let r := f (F e.succ)
    obtain ⟨A,htA,hA,hfA,hA',ha'⟩ := edge_move g e ((b-r)/u) j he ht
    have hri : α*matrix A i e.succ = b := by
      rw [hA,mul_add,mul_left_comm α _ (matrix g i e.castSucc),hi,hr _ hel he,div_mul_cancel₀ _ hu]
      unfold r; ring
    have hw' (a) (ha : a ∈ s) :
        matrix A a e.succ = b*norm b r (F e.succ) w a := by
      rw [hA,hw a ha,hf _ hel he a ha,← mul_assoc,div_mul_cancel₀ _ hu]
      simp [norm,hb]
    obtain ⟨B,htB,hB,hBi,hBs,hfB,hb'⟩ := ih e.succ he hx hb A htA hri hw'
      (fun l hl hl' => by
        rw [show matrix A i l = matrix g i l from congrFun (hA' l hl.ne') _]
        exact hr l (hel.trans hl) hl')
      (fun l hl hl' a ha => (congrFun (hA' l hl.ne') a).trans (hf l (hel.trans hl) hl' a ha))
    obtain ⟨H,htH,hH,hfH,hH',hc⟩ := edge_move B e (-(b/u)) j he htB
    have final (a : I) : matrix H a e.succ = matrix g a e.succ - r/u*matrix g a e.castSucc := by
      have h1 : matrix B a e.succ = matrix A a e.succ := congrFun (hB _ le_rfl) a
      have h2 : matrix B a e.castSucc = matrix g a e.castSucc :=
        congrFun ((hB _ hel.le).trans (hA' _ hel.ne)) a
      rw [hH,h1,h2,hA]
      ring
    refine ⟨H,htH,fun l hl => ?_,?_,?_,fun l hl hh => hfH l hl (hfB l (hl.trans hel) (hfA l hl hh)),?_⟩
    · have hlt := hl.trans_lt hel
      exact (hH' _ hlt.ne).trans ((hB _ hlt.le).trans (hA' _ hlt.ne))
    · intro l hl hl'
      rcases eq_or_lt_of_le (show e.succ ≤ l by simp [Fin.lt_def] at hl; simp [Fin.le_def]; omega)
        with rfl|h
      · apply mul_left_cancel₀ ha
        rw [final,mul_sub,mul_left_comm α _ (matrix g i e.castSucc),hi,
          hr _ hel he,div_mul_cancel₀ _ hu,mul_zero,sub_self]
      exact (congrFun (hH' l h.ne') i).trans (hBi l h hl')
    · have hv : live (vec H s e.succ) ≤ live (F e.succ - r • w) := by
        by_cases h0 : F e.succ - r • w = 0
        · have hv : vec H s e.succ = 0 := by
            funext a
            unfold vec
            split
            · rename_i h
              rw [final,hw _ h,← mul_assoc,div_mul_cancel₀ _ hu,hf _ hel he _ h]
              exact congrFun h0 a
            rfl
          simp [h0,hv]
        simp only [live,ite_eq_right h0]
        split <;> omega
      have hh : seg e.succ j (vec H s) = seg e.succ j (vec B s) := by
        apply seg_eq
        intro l hl _
        funext a
        simp only [vec,show matrix H a l = matrix B a l from congrFun (hH' _ hl.ne') _]
      unfold size
      rw [seg_start e j he,hh]
      exact Nat.add_le_add hv hBs
    intro k hk
    have h := ha' _ (hb' _ (hc _ hk))
    rw [mag_neg] at h
    apply h.weaken
    unfold r tap; omega

end Track

end Sweep

end UnitriangularModularDiameter.FixedModulus
