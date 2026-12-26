module

public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational continuation costs for ternary runs

The state order is 0e, 0p, 0h, 1e, 1p, 2e, 2p followed by the adjacent
copies. The maximum over permitted rows is outside the current expectation.
All transition probabilities and continuation costs are rational.
-/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus.Ternary

set_option autoImplicit false

abbrev V := Array ℚ
def beta : ℚ := 16/125
def X : ℚ := 3274/9375
def Y : ℚ := 2/3 - 431/1000
def v : V :=
  #[0,-242625,-292762,-167973,-458976,-302761,-551632,
    0,-242625,-350566,-167973,-447333,-302761,-511545].map
    (fun z : ℚ => z / 1000000)

def atState (u : V) (i : ℕ) := u[i]?.getD 0

def vector (f : ℕ → ℚ) : V := Array.ofFn (fun i : Fin 14 => f i)

def empty (m : ℕ) := if m = 0 then 0 else if m = 1 then 3 else 5
def partner (m : ℕ) := 2*m+2

/-- Types are numbered A=0, B=1, Z=2. A mode of 0 is ordinary.
Modes 1,2,3 disclose the type of the adjacent double in advance. -/
def price (i : ℕ) (dbl : Bool) (k row mode : ℕ) (c : ℕ → Bool → ℚ) : ℚ :=
  let h := i%7
  let adj := decide (7 ≤ i ∧ h ∈ [2,4,6])
  let pending := decide (h ∈ [1,2,4,6])
  let m := if h < 3 then 0 else if h < 5 then 1 else 2
  let back := if adj then beta else 0
  let visible := fun (q : ℕ) (f : ℚ) =>
    let a := if !pending then 1 else if adj then 0 else
      if mode = 2 then 1 else if mode = 3 then f/2 else f
    a * (1-beta+c (partner q) true) +
      (1-a)*(beta+(if mode == 3 && !adj then beta else 0)+c (empty q) false)
  if k = 1 then back+c (if dbl && h == 2 then 1 else h) false
  else if k = 2 then
    if dbl then 1+back+c 5 false
    else visible (min (m+1) 2) (if m > 0 ∨ row = 1 ∨ row = 3 then 1/2 else 0)
  else
    let z := (2-(m:ℚ))/3
    let inv := if !pending then c 0 false else
      if m != 0 || dbl || row == 0 then c 1 false else
      if row = 3 then (c 1 false+c 2 false)/2 else c 2 false
    let f : ℚ := if m ≠ 0 ∨ row = 0 then 0 else if row = 3 then 1/4 else 1/2
    (if dbl then beta else 0)+z*visible 0 f+(1-z)*(back+inv)

def mean (f : ℕ → ℚ) := (6*f 0+f 1+2*f 2)/9

def worst (i : ℕ) (f : ℕ → ℚ) :=
  if i%7 = 2 then max (f 2) (f 3) else max (max (f 0) (f 1)) (max (f 2) (f 3))

def ordinary (u : V) (i : ℕ) (gap : Bool) :=
  worst i fun row => mean fun k => price i false k row 0
    (fun j new => atState u (if new && !gap then j+7 else j))

def S (u : V) := vector fun i => max (ordinary u i true) (ordinary u i false)

def afterD (j : ℕ) (_ : Bool) := atState v (if j = 2 then 1 else j)

def U₀ := vector fun i =>
  worst (i%7) fun row => mean fun k => price (i%7) true k row 0 afterD

def conditional (i k : ℕ) := worst i fun row => price i true k row 0 afterD

def U₁ : V :=
  let separate := S U₀
  vector fun i => max (atState separate i) (mean fun k =>
    worst i fun row => mean fun t => price i false t row (k+1)
      (fun j new => conditional (if new then j+7 else j) k))

def U : ℕ → V
  | 0 => U₀
  | 1 => U₁
  | n+2 => S (U (n+1))

def delta (s : ℕ) : ℚ :=
  let u := U s
  let d := fun i => atState u i - atState v i - (s+1:ℚ)*X
  if s < 5 then
    let a := max (d 0) (d 1)
    (6*a+max a (max (max (d 3) (d 4)) (max (d 5) (d 6)))+2*d 5)/9
  else ((List.range 14).map d).foldl max (d 0)

def table : V := #[6197897/13500000,160319213/364500000,
  1414437539/3280500000,5091490903/11809800000,
  4243985893/9841500000,25463453063/59049000000]

private theorem mix {a b c d z t : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : a ≤ c+t) (hb : b ≤ d+t) :
    z*a+(1-z)*b ≤ z*c+(1-z)*d+t := by
  linarith [mul_le_mul_of_nonneg_left ha hz,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz')]

set_option maxHeartbeats 1500000

private theorem price_le {c d : ℕ → Bool → ℚ} {t : ℚ}
    (h : ∀ j < 7, ∀ b, c j b ≤ d j b + t) (i k row : ℕ) :
    price i false k row 0 c ≤ price i false k row 0 d + t := by
  let m := if i%7 < 3 then 0 else if i%7 < 5 then 1 else 2
  have hm : m ≤ 2 := by unfold m; split_ifs <;> decide
  have vis (q : ℕ) (hq : q ≤ 2) (a : ℚ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      a*(1-beta+c (partner q) true)+(1-a)*(beta+0+c (empty q) false) ≤
      a*(1-beta+d (partner q) true)+(1-a)*(beta+0+d (empty q) false)+t := by
    apply mix ha ha'
    · linarith [h (partner q) (by unfold partner; omega) true]
    · linarith [h (empty q) (by unfold empty; split_ifs <;> decide) false]
  have h0 := h 0 (by decide) false
  have h1 := h 1 (by decide) false
  have h2 := h 2 (by decide) false
  unfold price
  dsimp only
  split
  · rw [add_assoc]
    exact add_le_add_right (h _ (by simp; omega) _) _
  split
  · simp only [Bool.false_eq_true,↓reduceIte,show (0:ℕ) ≠ 3 by decide,
      show (0:ℕ) ≠ 2 by decide,Bool.false_and,
      show (0 == 3) = false by decide]
    apply vis _ (min_le_right _ _)
    all_goals repeat' first | norm_num1; done | split
  have hm' : (m:ℚ) ≤ 2 := by exact_mod_cast hm
  have hz : 0 ≤ (2-(m:ℚ))/3 := by linarith
  have hz' : (2-(m:ℚ))/3 ≤ 1 := by linarith [Nat.cast_nonneg (α := ℚ) m]
  simp only [Bool.false_eq_true,↓reduceIte,show (0:ℕ) ≠ 3 by decide,
    show (0:ℕ) ≠ 2 by decide, Bool.false_and,show (0 == 3) = false by decide,
    zero_add]
  apply mix hz hz'
  · apply vis _ (by decide)
    all_goals repeat' first | norm_num1; done | split
  · rw [add_assoc]
    apply add_le_add_right
    repeat' first | exact h0 | exact h1 | exact h2 | split | linarith only [h1,h2]

private theorem max_le_shift {a b c d t : ℚ} (ha : a ≤ c+t) (hb : b ≤ d+t) :
    max a b ≤ max c d + t :=
  max_le (ha.trans (by gcongr; exact le_max_left _ _))
    (hb.trans (by gcongr; exact le_max_right _ _))

theorem S_le {u w : V} {t : ℚ}
    (h : ∀ i < 14, atState u i ≤ atState w i + t) (i : ℕ) (hi : i < 14) :
    atState (S u) i ≤ atState (S w) i + t := by
  have hrow (b : Bool) (row : ℕ) (k : ℕ) :=
    price_le (c := fun j new => atState u (if new && !b then j+7 else j))
      (d := fun j new => atState w (if new && !b then j+7 else j))
      (t := t) (fun j hj _ => h _ (by split <;> omega)) i k row
  have hgap (b : Bool) : ordinary u i b ≤ ordinary w i b + t := by
    have hh (f g : ℕ → ℚ) (hfg : ∀ k, f k ≤ g k + t) : mean f ≤ mean g + t := by
      unfold mean
      linarith [hfg 0,hfg 1,hfg 2]
    have hw (f g : ℕ → ℚ) (hfg : ∀ k, f k ≤ g k + t) : worst i f ≤ worst i g + t := by
      unfold worst
      split
      · exact max_le_shift (hfg 2) (hfg 3)
      exact max_le_shift (max_le_shift (hfg 0) (hfg 1)) (max_le_shift (hfg 2) (hfg 3))
    exact hw _ _ fun row => hh _ _ (hrow b row)
  have he (f : ℕ → ℚ) : atState (vector f) i = f i := by
    simp [atState,vector,hi]
  rw [S,S,he,he]
  exact max_le_shift (hgap true) (hgap false)

theorem finite_check :
    (∀ i : Fin 14, atState (S v) i - atState v i ≤ 3143003/9000000) ∧
    3143003/9000000 < X ∧
    (∀ s : Fin 6, 2/3 - delta s = atState table s ∧ 431/1000 < atState table s) ∧
    (∀ i : Fin 14, atState (U 5) i ≤ atState v i + 6*X + Y) := by
  native_decide

/-- The nonadjacent marginal bound is needed only for the short runs.
From length five onward every input coordinate satisfies the same estimate. -/
theorem long_run (s : ℕ) (hs : 5 ≤ s) (i : ℕ) (hi : i < 14) :
    atState (U s) i ≤ atState v i + (s+1:ℚ)*X + Y := by
  induction s, hs using Nat.le_induction generalizing i with
  | base => have h := finite_check.2.2.2 ⟨i,hi⟩
            norm_num at h ⊢
            exact h
  | succ s hs ih =>
    have hu : U (s+1) = S (U s) := by cases s with
      | zero => omega
      | succ _ => rfl
    have hh := S_le (u := U s) (w := v) (t := (s+1:ℚ)*X + Y)
      (fun j hj => by rw [← add_assoc]; exact ih j hj) i hi
    have hv : atState (S v) i - atState v i ≤ X :=
      (finite_check.1 ⟨i,hi⟩).trans finite_check.2.1.le
    rw [hu,Nat.cast_succ]
    linarith

end UnitriangularModularDiameter.FixedModulus.Ternary
