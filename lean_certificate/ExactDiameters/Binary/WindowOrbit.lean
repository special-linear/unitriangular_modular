module

public import ExactDiameters.Binary.WindowTest
public import BinaryGates

/-! # Choosing a least-cost orientation at each stage of the binary lift -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

set_option maxHeartbeats 1500000

variable {g b : Key} {v t : ℕ} {x y : W}

/-- A putative counterexample to coverage, expressed in packed coordinates. -/
def Bad (g : Key) : Prop := 54 ≤ len g ∧ shade g = false ∧ ¬Named g

def Least10 (t : ℕ) : Prop := ∀ b, Bad b → t ≤ (at10 b).cost

def Needed (v : ℕ) (x : W) : Prop :=
  ∃ y : W, Orientation (small x) (small y) ∧ Bad (lift (guide 9 v) y)

def Least9 (v s : ℕ) : Prop := ∀ y, Needed v y → s ≤ (at9 y).cost

theorem bad_congr (he : decode g = decode b) (h : Bad g) : Bad b := by
  have hl : len g = len b := congrArg wordLength he
  have hs : shade g = shade b := val_inj (by rw [shade_len, shade_len, hl])
  unfold Bad Named at *
  rwa [← hl, ← hs, ← he]

private theorem bad_mirror (h : Bad g) : Bad (mirror g) := by
  have hs : shade (mirror g) = shade g := val_inj (by rw [shade_len, shade_len, len_mirror])
  exact ⟨by rw [len_mirror]; exact h.1, hs.trans h.2.1, fun he => h.2.2 (named_mirror he)⟩

private theorem bad_inverse (h : Bad g) : Bad (inverse g) := by
  have hs : shade (inverse g) = shade g := val_inj (by rw [shade_len, shade_len, len_inverse])
  exact ⟨by rw [len_inverse]; exact h.1, hs.trans h.2.1, fun he => h.2.2 (named_inverse he)⟩

theorem min10_of_bad (h : Bad g) (ht : Least10 t) : min10 g t = true := by
  simp only [min10, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨ht _ (bad_mirror h), ht _ (bad_inverse h), ht _ (bad_mirror (bad_inverse h))⟩

theorem needed_congr (he : small x = small y) (h : Needed v x) : Needed v y := by
  unfold Needed at *
  rwa [← he]

private theorem needed_inverse (h : Needed v x) : Needed v (inverse9 x) := by
  obtain ⟨y,ho,hy⟩ := h
  refine ⟨y,?_,hy⟩
  rw [small_inverse]
  unfold Orientation
  rw [inv_inv]
  rcases ho with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem needed_flip (h : Needed v x) : Needed v (flip x) := by
  obtain ⟨y,ho,hy⟩ := h
  refine ⟨y,?_,hy⟩
  have hf := small_flip x
  have hi := reflected_inverse hf
  unfold Orientation
  rw [hi, hf, reflect_reflect, reflect_reflect]
  rcases ho with h|h|h|h
  · exact Or.inr (Or.inr (Or.inl (congrArg matrix h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg matrix h)))
  · exact Or.inl (matrix_injective (h.trans hf.symm))
  · exact Or.inr (Or.inl (matrix_injective (h.trans hi.symm)))

theorem min9_of_needed {s : ℕ} (h : Needed v x) (hs : Least9 v s) : min9 x s = true := by
  simp only [min9, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hs _ (needed_flip h), hs _ (needed_inverse h),
    hs _ (needed_flip (needed_inverse h))⟩

theorem needed_bound (hv : v < 512) (h : Needed v x) :
    54 ≤ size9 x + (guide 9 v).cost := by
  obtain ⟨y,ho,hy⟩ := h
  have hl : size9 y = size9 x := ho.length_eq
  have he := hy.1
  rw [guide10_up hv] at he
  have ht := short_travel (travel (embed y) (prepare 9 v).up) (prepare 9 v).up.reverse
  rw [travel_back, List.length_reverse] at ht
  have h' := (he.trans ht).trans (Nat.add_le_add_right (embed_le _) _)
  rw [hl, prepare, List.length_reverse] at h'
  exact h'

theorem needed_parity (hv : v < 512) (h : Needed v x) :
    decide ((guide 9 v).cost % 2 = 1) = shade (embed x) := by
  obtain ⟨y,ho,hy⟩ := h
  have hl : size9 y = size9 x := ho.length_eq
  have he := hy.2.1
  rw [guide10_up hv] at he
  have ht := shade_travel (embed y) (prepare 9 v).up
  have hh : (prepare 9 v).up.length = (guide 9 v).cost := List.length_reverse
  rw [he, shade_size9, hl, hh, ← shade_size9] at ht
  have tr : ∀ (u : ZMod 2) (b : Bool), val false = val b + u → decide (u.val = 1) = b := by
    decide
  simpa only [ZMod.val_natCast] using tr _ _ ht

theorem recover10 (g : Key) :
    decode (lift (guide 9 (col10 g)) (run g.x (plan10 g).down)) = decode g := by
  let w := (plan10 g).down
  have h := clear_eq _ (clear10 checked_plans g)
  rw [travel_x] at h
  have ht := travel_congr _ _ w.reverse h
  rw [show (plan10 g).down = w from rfl, travel_back] at ht
  rw [guide10_up (col10_lt g)]
  have he : (prepare 9 (col10 g)).up = w.reverse := by unfold w; rw [plan10_eq]; rfl
  rw [he]
  exact ht.symm

private theorem least {α : Type} (p : α → Prop) (f : α → ℕ) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → f a ≤ f b := by
  classical
  have hx : ∃ n, ∃ a, p a ∧ f a = n := by obtain ⟨a,ha⟩ := h; exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hx
  exact ⟨a,ha,fun b hb => he.le.trans (Nat.find_min' hx ⟨b,hb,rfl⟩)⟩

theorem choose (h : ∃ g, Bad g) : ∃ v < 512, ∃ x, Needed v x ∧
    Least10 (guide 9 v).cost ∧ Least9 v (at9 x).cost := by
  obtain ⟨g,hg,hmin⟩ := least Bad (fun b => (at10 b).cost) h
  have hv : ∃ x, Needed (col10 g) x :=
    ⟨_,_,Or.inl rfl,bad_congr (recover10 g).symm hg⟩
  obtain ⟨x,hx,hmin'⟩ := least _ (fun x => (at9 x).cost) hv
  rw [at10_eq] at hmin
  exact ⟨_, col10_lt g, x, hx, hmin, hmin'⟩

end UnitriangularModularDiameter.Exact.DoubleSweep
