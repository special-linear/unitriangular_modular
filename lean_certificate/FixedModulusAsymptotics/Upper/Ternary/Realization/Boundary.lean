module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Ledger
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

theorem Book.append (h : Book L N l u) (h' : Book L b o v) :
    Book L (N+b) (l++o) (u+v) := by
  induction h with
  | nil => simpa
  | push he hp _ ih =>
    rw [add_right_comm _ 1, List.append_assoc, add_assoc (value ..)]
    exact .push he hp ih

theorem Orders.final_block (h : Orders f B L i N l v) (hw : GoodRow W f)
    (hl : l ≠ []) :
    ∃ a b z k u, l = a++(b++[z]) ∧ k+1 ≤ N ∧ b.length ≤ L ∧
      Orders f B L i k a u ∧ u ≤ v := by
  induction h with
  | nil => contradiction
  | @push i N l o b u v he hp h ih =>
    by_cases hz : o = []
    · have hnn : l ≠ [] := by simpa [hz] using hl
      obtain ⟨a,z,hz'⟩ : ∃ a z, l = a++[z] := by
        cases l using List.reverseRecOn with
        | nil => contradiction
        | append_singleton => exact ⟨_,_,rfl⟩
      rw [hz'] at he
      simp only [List.length_append,List.length_singleton] at he
      exact ⟨[],a,z,0,0,by simp [hz,hz'],by omega,by omega,.nil _,
        add_nonneg (block_nonneg hp hw) (h.nonneg hw)⟩
    obtain ⟨a,d,z,k,w,ho,hk,hd,ha,hw'⟩ := ih hz
    exact ⟨l++a,d,z,k+1,_,by rw [ho,List.append_assoc],by omega,hd,
      .push he hp ha,by linarith⟩

/-- Pay a bounded cost on the final block, which contains the column
being isolated. The remaining blocks use their planned prices subject
to the one possible crossing of the last visible site. -/
theorem Orders.finish {z : Col} (h : Orders f B L i N (l++[z]) v)
    (hw : GoodRow W f) (hl : Held W (l++[z])) (hs : s.H = z) :
    ∃ r o n u k, r.H ∈ W ∧ Held (reduce W f) o ∧ Joint f B i l r s o n ∧
      Book L k o u ∧ k ≤ N ∧ (n:ℚ)+u ≤ v + 2*slack L := by
  obtain ⟨a,b,t,k,w,he,hk,hb,ha,hw'⟩ := h.final_block hw (by simp)
  rw [← List.append_assoc,List.append_singleton_inj] at he
  obtain ⟨rfl,rfl⟩ := he
  rw [held_append,held_append] at hl
  obtain ⟨r,o,n,hr,_,ho,hj,he,hn⟩ := simple_block B (i+a.length) hl.1.2 hw
    (by rw [hs]; exact hl.2 _ (by simp))
  obtain ⟨t,y,m,p,ht,_,hy,hj',hy',hm⟩ := ha.run hw hl.1.1 hr
  have hh : Book L 1 o (value L o.length 0) := by simpa using Book.push (he.le.trans hb) (raw o) (Book.nil (L := L))
  refine ⟨_,_,_,_,_,ht,held_append.mpr ⟨hy,ho⟩,hj'.append hj,hy'.append hh,hk,?_⟩
  have ho' : (o.length:ℚ) ≤ L := by exact_mod_cast he.le.trans hb
  have hn' : (n:ℚ) ≤ L := by exact_mod_cast hn.trans hb
  have hc : (n:ℚ)+value L o.length 0 ≤ slack L := by
    unfold value slack; push_cast
    linarith [mul_le_mul_of_nonneg_left ho' (fund_pos L)]
  rw [Nat.cast_add]; split_ifs at hm <;> linarith [slack_ge L]

def startCost (k : ℕ) := (k+1)*budget 3 (k+1) + k*budget 3 k

theorem Orders.apply {b : Fin (d+1)} (hj : p < j) (hb : b.val+1 = j.val)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (h : Orders f (grid g p) L (p.val+1) N (region g p j) v)
    (hw : GoodRow W f) (hl : Held W (region g p j)) (hf : W ≤ frame a p.val) :
    ∃ H n u t, Fixed a H ∧ Tail b.val H ∧ Reach g H n ∧ Held (reduce W f) (region H p b) ∧
      Book L t (region H p b) u ∧ t ≤ N ∧
      (n:ℚ)+u ≤ (startCost k:ℚ)+3*(j.val-p.val:ℕ)+v+2*slack L := by
  have he : region g p j = win p j (top g p) ++ [top g p j] := seg_end _ _ hj _
  rw [he] at h hl
  obtain ⟨r,o,n,u,t,hr,ho,hj',hu,hN,hn⟩ :=
    h.finish hw hl (s := ⟨full p (C g j),top g p j⟩) rfl
  obtain ⟨tmp,m,c,hm,hc,hle⟩ := hj'
  obtain ⟨A,hA,hT,hE,hC⟩ := column hj hb hg ht ha hk he hm
  obtain ⟨H,hH,hT',hE',hC'⟩ := row hc (head p) (show p ≤ b by omega) hA hT ha hk
    (hf (turn_mem _ hr)) (fun x hx => by
      rw [head,LinearMap.comp_apply,hx,frame_face (hf (turn_mem _ hr))]) hE
  change region H p b = o at hE'
  subst o
  refine ⟨_,_,_,_,hH,hT',hC.trans hC',ho,hu,hN,?_⟩
  have hh : m+c ≤ 3*(j.val-p.val)+n := by simp at hle; omega
  have hq : (m:ℚ)+c ≤ 3*((j.val-p.val:ℕ):ℚ)+n := by exact_mod_cast hh
  unfold startCost
  simp only [Nat.cast_add]; linarith

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
