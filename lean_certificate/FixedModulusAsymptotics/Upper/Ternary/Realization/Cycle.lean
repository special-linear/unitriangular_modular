module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.EndRows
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

namespace Realize

open Finset

set_option maxHeartbeats 2000000

open Sweep.Three

open Conflict Sweep Sweep.Track Binary

variable {d : ℕ}

local notation "I" => Fin (d+1)
local notation "G" => Unitriangular d 3
local notation "M" => (1 : SquareMatrix d 3)

variable {p j : Fin (d+1)} {g H : Unitriangular d 3} {a k n : ℕ}

variable {B : Columns} {f : Read} {i : ℕ} {l o : List Col} {r s : Sum} {W : Space}

variable {L N b t : ℕ} {u v w : ℚ}

variable {x y : List Col} {z : Col} {Z : Columns}

open Module

variable {S q : ℕ}

variable {c : Fin (d+1)}


/-- For one prefix batch, telescope the changes in block potential until
the remaining space has dimension at most q. Each move consumes one
rightmost column and at least one independent prefix direction. -/
theorem Book.cycle [FiniteDimensional R W] (hL : 0 < L) (hq : cutoff L q)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (hw : Held W (region g p j)) (hf : W ≤ frame a p.val) (h : Book L N (region g p j) u)
    (hN : N*L ≤ S+L) (hl : j.val-p.val ≤ S) (b : ℕ) (hb : finrank R W ≤ b)
    (hj : p.val+b ≤ j.val) :
    ∃ (H : G) (n : ℕ) (j' : I) (A : Space), Fixed a H ∧ Tail j'.val H ∧ Reach g H n ∧
      Held A (region H p j') ∧ A ≤ frame a p.val ∧ finrank R A ≤ q ∧
      j'.val ≤ j.val ∧ j.val ≤ j'.val+b ∧
      (n:ℚ) ≤ u + rho*((b:ℚ)+((j.val-j'.val:ℕ):ℚ))*S + b*(11*S/L+overhead L k) := by
  induction b using Nat.strong_induction_on generalizing g j N u W with
  | ind b ih =>
    have hpos : 0 ≤ rho := by unfold rho; norm_num
    have hex : 0 ≤ 11*(S:ℚ)/L+overhead L k := add_nonneg (by positivity) (overhead_nonneg _ _)
    by_cases hstop : finrank R W ≤ q
    · refine ⟨g,0,j,W,hg,ht,fun _ h => h,hw,hf,hstop,le_rfl,by omega,?_⟩
      rw [Nat.cast_zero]
      exact add_nonneg (add_nonneg h.cost.1 (by positivity)) (mul_nonneg (by positivity) hex)
    let j' : I := ⟨j.val-1,by omega⟩
    have he : j'.val+1 = j.val := by simp [j']; omega
    obtain ⟨H,n,A,m,w,r,hH,hT,hr,hA,hw',hb',hm,hr',hd,hn⟩ :=
      h.action (by omega) he hg ht ha hk hw hf hL hq (by omega) hl hN
    let _ := Submodule.finiteDimensional_of_le hA
    obtain ⟨Z,t,i,V,hZ,hT',hr'',hw'',hf',hq',hi,hj',ht'⟩ :=
      ih (b-r) (by omega) hH hT hw' (hA.trans hf) hb'
        ((Nat.mul_le_mul_right _ hm).trans hN) (by omega) (by omega) (by omega)
    refine ⟨_,_,_,_,hZ,hT',hr.trans hr'',hw'',hf',hq',by omega,by omega,?_⟩
    have hδ : j.val-i.val = j'.val-i.val+1 := by omega
    have hstep := mul_le_mul_of_nonneg_right (show (1:ℚ)+(b-r:ℕ) ≤ b by
      exact_mod_cast show 1+(b-r) ≤ b by omega) hex
    rw [hδ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_sub (show r ≤ b by omega)] at ht' hstep
    linarith

/-- Cost per removed dimension, before taking the limits in K and L. -/
def speed (L q k : ℕ) : ℚ := rho + 11/L + (fund L+2*q)/k

def extra (L q k : ℕ) : ℚ := k*overhead L k + (q+(k:ℚ))*(k*budget 3 k:ℕ)

theorem speed_ge (L q k : ℕ) : 0 ≤ speed L q k := by
  have := fund_pos L; unfold speed rho; positivity

theorem extra_ge (L q k : ℕ) : 0 ≤ extra L q k := by
  have := overhead_nonneg L k; unfold extra; positivity

theorem batch_price {n : ℕ} (_ht : t ≤ k) (hk : 0 < k)
    (h : (n:ℚ) ≤ fund L*S + rho*(k+(t:ℚ))*S + k*(11*S/L+overhead L k)) :
    ((n + (q*(k*budget 3 k+2*S) + k*(k*budget 3 k)):ℕ):ℚ) ≤
      speed L q k*(k+(t:ℚ))*S + extra L q k := by
  have hp := fund_pos L
  have he : (fund L + 2*q)/(k:ℚ)*k = fund L + 2*q := div_mul_cancel₀ _ (by positivity)
  have he' := congrArg (· * (S:ℚ)) he
  have ha : (0:ℚ) ≤ 11/L*t*S := by positivity
  have hb : (0:ℚ) ≤ (fund L + 2*q)/(k:ℚ)*t*S := by positivity
  unfold speed extra
  rw [show (11:ℚ)*S/L = 11/L*S by ring] at h
  push_cast
  linarith

theorem batch (hL : 0 < L) (hq : cutoff L q) (hk : 0 < k)
    (hg : Fixed a g) (ht : Tail j.val g) (hp : a+k = p.val) (hj : p.val+k ≤ j.val) :
    ∃ (H : G) (n : ℕ) (j' : I), Fixed p.val H ∧ Tail j'.val H ∧ Reach g H n ∧
      j'.val ≤ j.val ∧ j.val ≤ j'.val+k ∧
      (n:ℚ) ≤ speed L q k*(k+((j.val-j'.val:ℕ):ℚ))*(j.val-p.val:ℕ) + extra L q k := by
  obtain ⟨N,u,hb,hN⟩ := initial_book (region g p j) hL
  have hw : Held (frame a p.val) (region g p j) := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact top_frame hg (by simp [Fin.lt_def]; omega)
  have he : (region g p j).length = j.val-p.val := length_seg ..
  have hc := hb.cost.2
  rw [he] at hN hc
  obtain ⟨A,n,j',W,hA,hT,hr,hw',hf,hq',hu,hj',hn⟩ :=
    hb.cycle hL hq hg ht (by omega) hp.symm.le hw le_rfl hN le_rfl k
      ((frame_le _ _).trans (by omega)) hj
  obtain ⟨B,hB,hT',hz,hr'⟩ := drain hA hT (by omega) hp.symm.le (by omega) hw' hf hq'
  have ha : j'.val-p.val ≤ j.val-p.val := by omega
  obtain ⟨H,hH,hT'',hr''⟩ := prefix_cost k le_rfl (by omega) (by omega)
    (by rw [show p.val-k = a by omega]; exact hB) hT' (vanished hT' hz)
  refine ⟨H,_,j',hH,hT'',hr.trans ((hr'.weaken
    (Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ha) _))).trans hr''),hu,hj',?_⟩
  apply batch_price (by omega) hk
  linarith

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
