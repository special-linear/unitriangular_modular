module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.Boundary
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

variable {π : Col →ₗ[R] Col} {U Y y z : Col} {P : Columns → Prop} {e : Read}


def strip (B : Columns) (i n : ℕ) := List.ofFn (fun j : Fin n => B (i+j.val))

@[simp] theorem strip_length (B : Columns) (i n : ℕ) : (strip B i n).length = n := by simp [strip]

theorem strip_join (B : Columns) (i n k : ℕ) :
    strip B i (n+k) = strip B i n ++ strip B (i+n) k := by
  apply List.ext_getElem
  · simp
  intro b hb hb'
  rw [List.getElem_append]
  split <;> rename_i hh
  · simp [strip]
  simp at hh
  simp [strip]
  congr 1; omega

theorem strip_single (B : Columns) (i : ℕ) : strip B i 1 = [B i] := by simp [strip]

theorem strip_source : strip (grid g p) (p.val+1) (j.val-p.val) = source g p j := by
  unfold strip source seg
  congr 1
  funext b
  exact grid_app (show p < (⟨p.val+1+b.val,by omega⟩ : I) by simp [Fin.lt_def]; omega)

theorem strip_fact {o : List Col}
    (h : strip B i (l.length+o.length) = (l++o)) :
    strip B i l.length = l ∧ strip B (i+l.length) o.length = o := by
  rw [strip_join] at h
  exact ⟨List.append_inj_left h (by simp),List.append_inj_right h (by simp)⟩

theorem sep {α : Type} {x y z w : List α} (h : x++y = z++w) (he : x.length = z.length) :
    x = z ∧ y = w := ⟨List.append_inj_left h he,List.append_inj_right h he⟩

theorem direct {u : Col} (h : Chain.Direct f B i u U l o y Y P)
    (ht : Chain.Tri B) (hU : Chain.Above U i) (hu : π U = u)
    (hl : (strip B i l.length).map π = l) (hw : Held W l)
    (hz : u ∈ W) (hf : f u = 1) :
    Chain.Above Y (i+l.length) ∧ π Y = y ∧ y ∈ W ∧ f y = 1 ∧ Held (reduce W f) o ∧
    ∃ r n, Route U (strip B i l.length) Y r n ∧ r.map π = o ∧
      (∀ C, strip C i l.length = r → P C) ∧
      (n:ℚ)+Chain.gain f l = 2*l.length := by
  induction h with
  | start => exact ⟨hU,hu,hz,hf,by simp [Held],[],0,.nil _,rfl,fun _ _ => trivial,by simp [Chain.gain]⟩
  | @push l o y Y P h z t ht' ih =>
    rw [List.length_append,List.length_singleton,strip_join,strip_single,List.map_append,
      List.map_singleton,List.append_singleton_inj] at hl
    obtain ⟨hW,hz'⟩ := held_append.mp hw
    obtain ⟨hy,he,hm,hf',ho,r,n,hr,hr',hp,hc⟩ := ih hl.1 hW
    have hz' := hz' _ (by simp : z ∈ [z])
    have hn : Chain.tailCol (f z) z y ∈ reduce W f :=
      ⟨W.sub_mem hz' (W.smul_mem _ hm),by simp [Chain.tailCol,hf']⟩
    rw [List.length_append,List.length_singleton,strip_join,strip_single,← Nat.add_assoc]
    have he' : π (Chain.tailCol (f z) (B (i+l.length)) Y) = Chain.tailCol (f z) z y := by
      simp [Chain.tailCol,hl.2,he]
    have h₁ := hr.append (Route.cons (f z) t ht'.1 (z := B (i+l.length)) (.nil _))
    refine ⟨Chain.advanced ht hy _ _,by rw [Chain.advanceY,map_add,map_smul,he,he']; rfl,
      W.add_mem hm (W.smul_mem _ hn.1),by simp [Chain.advanceY,Chain.tailCol,hf'],
      held_append.mpr ⟨ho,by simp [Held,hn]⟩,_,_,h₁,by simp [hr',he'],?_,?_⟩
    · intro C hC
      rw [strip_join,strip_single,List.append_singleton_inj] at hC
      exact ⟨hp _ hC.1,hC.2⟩
    have h₂ : (miss (f z) t:ℚ)+nz (f z) = 1 := by
      by_cases h0 : f z = 0
      · simp [miss,nz,h0,Ne.symm ht'.1]
      simp [miss,nz,h0,ht'.2 h0]
    unfold Chain.gain at *
    simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    push_cast; linarith


/-- Blocks for a direct sweep followed by a paired sweep. Each block
accepts every admissible incoming column. Its charge includes the direct
savings and the token potential. -/
inductive Requests (f e : Read) (B : Columns) (L : ℕ) : ℕ → ℕ → List Col → ℚ → Prop where
  | nil (i : ℕ) : Requests f e B L i 0 [] 0
  | push {i N : ℕ} {l o : List Col} {b : ℕ} {u v : ℚ} (hl : l.length ≤ L)
      (hp : ∀ y Y, Chain.Above Y i → Chain.Finished f e B i y Y l b u)
      (h : Requests f e B L (i+l.length) N o v) :
    Requests f e B L i (N+1) (l++o) (fund L*b+(u-Chain.gain f l)+v)

theorem Requests.run (h : Requests f e B L i N l v)
    (ht : Chain.Tri B) (hU : Chain.Above U i)
    (hl : (strip B i l.length).map π = l) (hw : Held W l)
    (hz : π U ∈ W) (hf : f (π U) = 1) :
    ∃ Y r n u, Route U (strip B i l.length) Y r n ∧ Held (reduce W f) (r.map π) ∧
      (∀ C, strip C i l.length = r → Orders e C L i N (r.map π) u) ∧
      (n:ℚ)+u = 2*l.length+v := by
  induction h generalizing U with
  | nil => exact ⟨U,[],0,0,.nil _,by simp [Held],fun _ _ => .nil _,by simp⟩
  | @push i N l o b u v he hp h ih =>
    rw [List.length_append,strip_join,List.map_append] at hl
    obtain ⟨hl,ho⟩ := sep hl (by simp)
    rw [held_append] at hw
    obtain ⟨a,y,Y,P,hd,hp'⟩ := hp (π U) U hU
    obtain ⟨hy,hey,hm,hy',ha,r,n,hr,hr',hh,hc⟩ := direct hd ht hU rfl hl hw.1 hz hf
    obtain ⟨Z,t,m,w,ht',ht'',ho',hm'⟩ := ih hy ho hw.2 (by rwa [hey]) (by rwa [hey])
    rw [List.length_append,strip_join]
    refine ⟨_,_,_,fund L*b+u+w,hr.append ht',?_,?_,?_⟩
    · rw [List.map_append,hr',held_append]; exact ⟨ha,ht''⟩
    · intro C hC
      rw [strip_join] at hC
      have hlen : r.length = l.length := by simpa [hd.size] using congrArg List.length hr'
      obtain ⟨hC,hC'⟩ := sep hC (by simp [hlen])
      rw [List.map_append,hr']
      exact Orders.push (hd.size.le.trans he) (hp' C (hh _ hC)) (by rw [hd.size]; exact ho' C hC')
    push_cast; linarith

theorem Requests.apply (hj : p < j) (hg : Fixed a g) (ht : Tail j.val g)
    (ha : a ≤ p.val) (hk : p.val ≤ a+k)
    (h : Requests f e (grid g p) L (p.val+1) N (region g p j) v)
    (hw : GoodRow W f) (hl : Held W (region g p j)) (hf : W ≤ frame a p.val) :
    ∃ H n u, Fixed a H ∧ Tail j.val H ∧ Reach g H n ∧ Held (reduce W f) (region H p j) ∧
      Orders e (grid H p) L (p.val+1) N (region H p j) u ∧
      (n:ℚ)+u = (k*budget 3 k:ℕ)+2*(j.val-p.val:ℕ)+v := by
  obtain ⟨U,hU,hu⟩ := hw
  have he : Chain.Above U (p.val+1) := fun i hi => hf hU i (.inr (by omega))
  have hs : (strip (grid g p) (p.val+1) (j.val-p.val)).map (face p.val) = region g p j := by
    rw [strip_source,region_map]
  have hlen : (region g p j).length = j.val-p.val := length_seg ..
  obtain ⟨Y,r,n,u,hr,hm,ho,hc⟩ := h.run (π := face p.val) (grid_tri g p) he
    (by rwa [hlen]) hl (by rwa [frame_face (hf hU)]) (by rwa [frame_face (hf hU)])
  rw [hlen,strip_source] at hr
  rw [hlen] at ho hc
  obtain ⟨H,hH,hT,hh,hc'⟩ := row hr (full p) hj.le hg ht ha hk (hf hU) (fun _ h => h) rfl
  change source H p j = r at hh
  have he' : region H p j = r.map (face p.val) := by rw [region_map,hh]
  refine ⟨H,_,u,hH,hT,hc',by rwa [he'],?_,by rw [Nat.cast_add]; linarith⟩
  rw [he']; exact ho _ (by rw [strip_source,hh])



theorem feasible {x X : Col} (h : Chain.Direct f B i x X l o y Y P) :
    ∃ C : Columns, ∀ D : Columns, (∀ j < i+l.length, D j = C j) → P D := by
  induction h with
  | start => exact ⟨0,fun _ _ => trivial⟩
  | @push l o y Y P h z t ht ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨Function.update C (i+l.length) (Chain.tailCol (f z) (B (i+l.length)) Y),?_⟩
    intro D hD
    simp only [List.length_append,List.length_singleton] at hD
    exact ⟨hC D (fun j hj => by rw [hD j (by omega),Function.update_of_ne hj.ne]),
      by rw [hD _ (by omega),Function.update_self]⟩

theorem Requests.floor (h : Requests f e B L i N l v) (hw : GoodRow W e) :
    -(l.length:ℚ) ≤ v := by
  induction h with
  | nil => simp
  | @push i N l o b u v he hp h ih =>
    obtain ⟨_,_,_,_,hd,hh⟩ := hp 0 0 (by simp [Chain.Above])
    obtain ⟨C,hC⟩ := feasible hd
    have hc := block_nonneg (L := L) (hh C (hC C (fun _ _ => rfl))) hw
    have hg : ∀ l, Chain.gain f l ≤ l.length := by
      intro a
      induction a with
      | nil => simp [Chain.gain]
      | cons z r ih =>
        have hz : (nz (f z):ℚ) ≤ 1 := by unfold nz; split <;> norm_num
        simp only [Chain.gain,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ] at *
        linarith
    rw [List.length_append,Nat.cast_add]; linarith [hg l]


end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
