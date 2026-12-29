module

public import FixedModulusAsymptotics.Upper.Sweeps.Column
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

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d m
local notation "M" => (1 : SquareMatrix d m)
local notation "R" => ZMod m
/-- A scan of the open interval (p,j) has chosen a costed word V.
Y is the contribution of the suffix starting at j, x the final column. -/
structure Stage (g : G) (p j : I) (Y : I → R) (a : R) (V : G) (x : I → R)
    (n : ℕ) : Prop where
  cost : Cost V n
  tail : Tail j.val V
  pre : ∀ l ≤ p, x l = 0
  post : ∀ l ≥ j, x l = Y l
  same : ∀ l ≤ p, matrix g l = M l → Y l = 0 → matrix (g*V) l = M l
  pivot : ∀ l, matrix (g*V) l j = matrix g l j + a*(x l - Y l)

variable [NeZero m]

def Head (g : G) (p : I) (k : ℕ) :=
  ∀ l : I, l.val+k < p.val+1 → matrix g l = M l

def Clean (g : G) (p : I) (Y : I → R) :=
  ∀ l ≤ p, matrix g l = M l → Y l = 0

def inc (g : G) (e : Fin d) (Y : I → R) (v : R) :=
  fun l => Y l + v * matrix g l e.castSucc

omit [NeZero m] in
theorem clean_inc {g : Unitriangular d m} {p : Fin (d+1)} {Y : Fin (d+1) → ZMod m}
    (h : Clean g p Y) {e : Fin d} (he : p < e.castSucc) (v : R) : Clean g p (inc g e Y v) := by
  intro l hl hh
  rw [inc,hh,h _ hl hh,Matrix.one_apply_ne (hl.trans_lt he).ne,mul_zero,zero_add]

theorem start (g : G) (p j : I) (k : ℕ) (hg : Head g p k) (hj : j.val = p.val+1)
    (a : R) (Y : I → R) (hy : Clean g p Y) :
    ∃ V x, Stage g p j Y a V x (k*budget m k) := by
  obtain ⟨V,hc,ht,hv,ho⟩ := set_column g j (fun l => a*(0-Y l)) k (by
    intro l hl
    have hh := hg l (by omega)
    simp [hh,hy l (by omega) hh])
  refine ⟨V,fun l => if l ≤ p then 0 else Y l,hc,ht,fun l hl => ite_eq_left hl,
    fun l hl => ite_eq_right (by omega),?_,?_⟩
  · intro l hl hh he
    funext b
    by_cases h : b = j
    · subst b; simp [hv,he,hh]
    exact (congrFun (ho b h) l).trans (congrFun hh b)
  intro l
  rw [hv]
  by_cases h : l ≤ p
  · rw [ite_eq_left h,ite_eq_left (show l < j by omega)]
  simp [h,show ¬l < j by omega]


variable {g V : Unitriangular d m} {p i : Fin (d+1)} {Y x : Fin (d+1) → ZMod m}
  {a b v : ZMod m} {e : Fin d} {n : ℕ}

theorem extend (hi : i ≤ p) (hp : p < e.castSucc) (hb : b*b = 1)
    (st : Stage g p e.castSucc (inc g e Y v) b V x n) (a : R) :
    ∃ W, Stage g p e.succ Y a W x (n+fee b a v) ∧
      win p e.succ (matrix (g*W) i) = win p e.castSucc (matrix (g*V) i) ++
        [matrix g i e.castSucc - b*(Y i + v*matrix g i e.castSucc)] ∧
      win p e.succ x = win p e.castSucc x ++ [Y e.castSucc + v] := by
  obtain ⟨W,hc,ht,ho,hw,_⟩ := push g V e ((v-b)*a) (b*a) st.cost st.tail
  have he : e.succ.val = e.castSucc.val + 1 := rfl
  have hlt : e.castSucc < e.succ := by omega
  have hx (l : I) (hl : e.succ ≤ l) : x l = Y l := by
    rw [st.post l (hlt.le.trans hl),inc,matrix_of_lt g (hlt.trans_le hl),mul_zero,add_zero]
  have pivot (l : I) : matrix (g*W) l e.succ = matrix g l e.succ + a*(x l - Y l) := by
    rw [hw,st.pivot,inc]
    have heq : b*a*(b*(x l-(Y l+v*matrix g l e.castSucc))) =
        a*(x l-(Y l+v*matrix g l e.castSucc)) := by
      rw [show ∀ z : R, b*a*(b*z) = b*b*(a*z) by intro z; ring,hb,one_mul]
    rw [mul_add (b*a),heq]
    ring
  refine ⟨W,⟨by rwa [fee,← add_assoc],ht,st.pre,hx,?_,pivot⟩,?_,?_⟩
  · intro l hl hh hy
    have old := st.same _ hl hh (by
      simp [inc,hh,hy,Matrix.one_apply_ne (hl.trans_lt hp).ne])
    funext j
    rcases lt_trichotomy j e.succ with hj|rfl|hj
    · exact (congrFun (ho j hj) l).trans (congrFun old _)
    · rw [pivot,st.pre _ hl,hy,sub_zero,mul_zero,add_zero,hh]
    have h := cancel _ _ (ht j hj) g
    exact (congrFun h l).trans (congrFun hh _)
  · rw [win_end _ _ hp]
    congr 1
    · exact win_eq fun l _ hl => congrFun (ho _ (hl.trans hlt)) _
    rw [show matrix (g*W) i e.castSucc = matrix (g*V) i e.castSucc by exact congrFun (ho _ hlt) i,
      st.pivot,st.pre _ hi,inc,zero_sub,mul_neg,sub_eq_add_neg]
  rw [win_end _ _ hp,st.post _ le_rfl,inc,matrix_diagonal,mul_one]

end Sweep

end UnitriangularModularDiameter.FixedModulus
