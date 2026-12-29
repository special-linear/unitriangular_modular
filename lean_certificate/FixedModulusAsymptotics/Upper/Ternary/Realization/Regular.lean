module

public import FixedModulusAsymptotics.Upper.Ternary.Realization.FullDirect
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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


def span (l : List Col) : Space := Submodule.span R {v | v ∈ l}

inductive Regular : List Col → List Col → ℕ → ℕ → Prop where
  | nil (x : List Col) : Regular x [] 0 0
  | blank {x l : List Col} {b t : ℕ} : Regular (x++[0]) l b t → Regular x (0::l) b t
  | one {x l : List Col} {b t : ℕ} (z : Col) (hz : z ∉ span x) :
    Regular (x++[z]) l b t → Regular x (z::l) (b+1) t
  | pair {x l : List Col} {b t : ℕ} (z : Col) (hz : z ∉ span x) (c : R) (hc : c ≠ 0) :
    Regular (x++[z,c • z]) l b t → Regular x (z::c • z::l) (b+1) (t+1)

theorem Regular.paint (h : Regular x l b t) : Paint l b t := by
  induction h with
  | nil => exact .nil
  | blank _ h => exact .blank h
  | one z _ _ h => exact .single _ h
  | pair z _ c hc _ h => exact .double _ c hc h

def Picks (x : List Col) (Z : Columns) (r : List ℕ) :=
  ∀ (f : Read) (v : ℕ → R), ∃ g : Read, (∀ z ∈ x, g z = f z) ∧ ∀ j ∈ r, g (Z j) = v j

theorem Picks.cons {r : List ℕ} (h : Picks (x++(Z i::l)) Z r)
    (hz : Z i ∉ span x) : Picks x Z (i::r) := by
  intro f v
  obtain ⟨u,hu,hu'⟩ := LinearMap.exists_extend_of_notMem (f.comp (span x).subtype) hz (v i)
  obtain ⟨g,hg,hg'⟩ := h u v
  refine ⟨g,fun z hz => ?_,?_⟩
  · rw [hg _ (by simp [hz])]
    exact DFunLike.congr_fun hu (⟨z,Submodule.subset_span (by exact hz : z ∈ {v | v ∈ x})⟩ : span x)
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact (hg _ (by simp)).trans hu'
  exact hg' j hj

theorem strip_cons : strip Z i (l.length+1) = Z i :: strip Z (i+1) l.length := by
  rw [Nat.add_comm,strip_join,strip_single,List.singleton_append]

theorem Regular.tiles (h : Regular x l b t) (he : strip Z i l.length = l) :
    ∃ r a k, Tiles Z i l r t a k ∧ r.length = b ∧ Picks x Z r := by
  induction h generalizing i with
  | nil => exact ⟨_,_,_,.nil _,rfl,fun f v => ⟨f,by simp⟩⟩
  | @blank x l b t h ih =>
    rw [List.length_cons,strip_cons,List.cons.injEq] at he
    obtain ⟨r,a,k,hh,hr,hp⟩ := ih he.2
    refine ⟨_,_,_,.zero hh,hr,?_⟩
    intro f v
    obtain ⟨g,hg,hv⟩ := hp f v
    exact ⟨g,fun z hz => hg _ (by simp [hz]),hv⟩
  | @one x l b t z hz h ih =>
    rw [List.length_cons,strip_cons,List.cons.injEq] at he
    obtain ⟨rfl,he⟩ := he
    obtain ⟨r,a,k,hh,hr,hp⟩ := ih he
    have hs := hp.cons hz
    cases k with
    | false => exact ⟨_,_,_,.one hh,by simp [hr],hs⟩
    | true =>
      cases hh with
      | pair hu ht => exact ⟨_,_,_,.triple hu ht,by simp [hr],hs⟩
  | @pair x l b t z hz c hc h ih =>
    rw [List.length_cons,strip_cons,List.cons.injEq,List.length_cons,strip_cons,List.cons.injEq] at he
    obtain ⟨rfl,_,he⟩ := he
    obtain ⟨r,a,k,hh,hr,hp⟩ := ih he
    exact ⟨_,_,_,.pair ⟨c,hc,rfl⟩ hh,by simp [hr],hp.cons hz⟩

theorem realize_strip (l : List Col) (i : ℕ) : ∃ Z : Columns, strip Z i l.length = l := by
  refine ⟨fun j => l[j-i]?.getD 0,?_⟩
  apply List.ext_getElem (by simp)
  intro j hj hj'; simp [strip]

end Realize

end Ternary

end UnitriangularModularDiameter.FixedModulus
