module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Buffer
public import FixedModulusAsymptotics.Upper.Ternary.Game.BlockPrice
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


/-- The column part of the paired sweep. A step appends one site on
the right, recording its preliminary column and the cost of the two
column operations including any surcharge. -/
inductive Program (B : Columns) (i : ℕ) :
    List Col → Sum → Sum → List Col → ℕ → Prop where
  | start (s) : Program B i [] s s [] 0
  | push {l r s o n} (z : Col) (v b : R) (hb : b ≠ 0) :
    Program B i l r (step B (i+l.length) z s v) o n →
    Program B i (l++[z]) r s (o++[entry z s v b])
      (n+(2+miss v b+paid (s.Y (i+l.length)+v)))

variable {B : Columns} {i : ℕ} {l o : List Col} {r s : Sum}

theorem Program.append {l' o' : List Col} {t : Sum}
    (h : Program B i l r s o n) (h' : Program B (i+l.length) l' s t o' k) :
    Program B i (l++l') r t (o++o') (n+k) := by
  induction h' with
  | start => simpa
  | push z v b hb _ ih =>
    rw [← List.append_assoc,← List.append_assoc,← Nat.add_assoc, Nat.add_assoc i,
      ← List.length_append]
    exact .push z v b hb (by simpa only [List.length_append,← Nat.add_assoc] using ih h)

theorem Program.first {z : Col} {v b : R} (hb : b ≠ 0)
    (h : Program B (i+1) l r s o n) :
    Program B i (z::l) (step B i z r v) s (entry z r v b :: o)
      (2+miss v b+paid (r.Y i+v)+n) := by
  have ha : Program B i [z] (step B i z r v) r [entry z r v b]
      (2+miss v b+paid (r.Y i+v)) := by
    simpa using Program.push (B := B) (i := i) (s := r) z v b hb (.start _)
  exact ha.append h

theorem prices : ∀ a b v x : R, a ≠ 0 → b ≠ 0 →
    fee b a v + Sweep.charge 1 x = 2+miss v b+paid x := by native_decide

section
variable {g V : Unitriangular d 3} {p i : Fin (d+1)} {Y x : Fin (d+1) → ZMod 3}
  {a b v : ZMod 3} {e : Fin d} {n : ℕ}

theorem expand (hp : p < e.castSucc) (hb : b*b = 1)
    (st : Stage g p e.castSucc (inc g e Y v) b V x n) (a : R) :
    ∃ W, Stage g p e.succ Y a W x (n+fee b a v) ∧
      win p e.succ (top (g*W) p) = win p e.castSucc (top (g*V) p) ++
        [top g p e.castSucc - b • head p (inc g e Y v)] ∧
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
    · exact win_eq fun l _ hl => congrArg (head p) (ho _ (hl.trans hlt))
    unfold top
    rw [ho _ hlt,← map_smul,← map_sub]
    congr 1
    apply head_eq
    intro l hl
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,C,st.pivot,st.pre l hl,zero_add,
      mul_neg,sub_eq_add_neg]
  rw [win_end _ _ hp,st.post _ le_rfl,inc,matrix_diagonal,mul_one]

end


theorem Program.run (h : Program (grid g p) (p.val+1) l r s o n)
    (hj : p < j) (hl : win p j (top g p) = l) (hg : Head g p k)
    (Y : I → R) (hy : Clean g p Y) (hs : s = ⟨full p Y,head p Y⟩) (c : R) (hc : c ≠ 0) :
    ∃ V x m, Stage g p j Y c V x m ∧ win p j (top (g*V) p) = o ∧
      m + ((win p j x).map (Sweep.charge 1)).sum = k*budget 3 k + n := by
  induction h generalizing j Y c with
  | start =>
    have he : j.val = p.val+1 := by have := congrArg List.length hl; simp at this; omega
    obtain ⟨V,x,hh⟩ := Sweep.start g _ j _ hg he c Y hy
    have hz {α} (f : I → α) : win p j f = [] := List.length_eq_zero_iff.mp (by simp [he])
    exact ⟨V,x,_,hh,hz _,by simp [hz]⟩
  | @push l r s o n z v b hb h ih =>
    obtain ⟨e,rfl⟩ : ∃ e : Fin d, e.succ = j :=
      ⟨⟨j.val-1,by omega⟩,by ext; simp; omega⟩
    have he : p.val+1+l.length = e.castSucc.val := by
      have := congrArg List.length hl; simp at this; simp; omega
    have hp : p < e.castSucc := by omega
    rw [win_end _ _ hp,List.append_singleton_inj] at hl
    obtain ⟨hl,hh⟩ := hl
    subst z s
    have hy' : step (grid g p) (p.val+1+l.length) (top g p e.castSucc)
        ⟨full p Y,head p Y⟩ v = ⟨full p (inc g e Y v),head p (inc g e Y v)⟩ := by
      have heq : inc g e Y v = Y + v • C g e.castSucc := rfl
      rw [he,step,heq,map_add,map_smul,map_add,map_smul]
      unfold add; rw [grid_app hp]; rfl
    obtain ⟨V,x,m,hm,hV,hc'⟩ := ih hp hl _ (clean_inc hy hp v) hy' b hb
    obtain ⟨W,hw,hw',hx⟩ := expand hp (inv3 _ hb) hm c
    refine ⟨_,_,_,hw,?_,?_⟩
    · have heq : inc g e Y v = Y + v • C g e.castSucc := rfl
      rw [hw',hV,heq,map_add,map_smul]; rfl
    rw [hx,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,he]
    have hY : full p Y e.castSucc.val = Y e.castSucc := by
      simp [full,show e.val ≤ d by omega,show e.val ≠ p.val by simp [Fin.lt_def] at hp; omega]; rfl
    dsimp only; rw [hY]; have := prices _ _ v (Y e.castSucc + v) hc hb; omega



theorem row {y u : Col} (h : Route y l u o n) (π : (I → R) →ₗ[R] Col)
    (hj : p ≤ j) (hg : Fixed a g) (ht : Tail j.val g)
    (ha : a ≤ p.val) (hk : p.val ≤ a+k) (hy : y ∈ frame a p.val)
    (hπ : ∀ x, full p x = y → π x = y) (hl : seg p j (fun i => π (C g i)) = l) :
    ∃ H, Fixed a H ∧ Tail j.val H ∧ seg p j (fun i => π (C H i)) = o ∧
      Reach g H (k*budget 3 k+n) := by
  obtain ⟨A,hc,hA,hT,hy',ho⟩ := scratch hg ht ha hk hj hy
  obtain ⟨H,hH,_,he,hf,hr⟩ := h.apply π p j hj A hT 1 one_ne_zero
    (by rw [one_smul]; exact hπ _ hy') ((seg_move π (fun i h _ => ho i h)).trans hl)
  exact ⟨_,fun i hi => hf i (by omega) (hA i hi),hH,he,hc.trans hr⟩

theorem column {b : Fin (d+1)} (hj : p < j) (hb : b.val+1 = j.val)
    (hg : Fixed a g) (ht : Tail j.val g) (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (hl : region g p j = l ++ [top g p j])
    (h : Program (grid g p) (p.val+1) l r ⟨full p (C g j),top g p j⟩ o n) :
    ∃ H, Fixed a H ∧ Tail b.val H ∧ region H p b = o ∧ Reach g H ((k+1)*budget 3 (k+1)+n) := by
  have he : win p j (top g p) = l := by
    unfold region at hl; rw [seg_end _ _ hj,List.append_singleton_inj] at hl; exact hl.1
  obtain ⟨V,x,m,hs,hh,hm⟩ := h.run hj he (k := k+1) (fun i hi => hg i (by omega)) (C g j)
    (fun i hi hi' => by simp [C,hi',Matrix.one_apply_ne (hi.trans_lt hj).ne]) rfl 1 one_ne_zero
  obtain ⟨U,hf,ht',hc,hcol⟩ := column_word p j hj x hs.pre 1 1 (by simp)
  simp only [true_or,ite_true,add_zero] at hc
  obtain ⟨H,hT,hE,hF,hC⟩ := hs.close hj ht hf ht' hc hcol
  rw [← hm]
  refine ⟨H,fun i hi => hF i (by omega) (hg _ hi),by rwa [show b.val = j.val-1 by omega],?_,hC⟩
  rw [← hh]
  have hw : win p j (top (g*V) p) = seg p b (top (g*V) p) := by
    apply List.ext_getElem
    · simp; omega
    intro i hi hj; simp [win,seg]
  rw [hw]
  exact seg_eq fun l _ _ => head_eq (fun i hi => congrFun (hE i hi) l)


end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
