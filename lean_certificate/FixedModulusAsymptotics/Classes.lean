module

public import FixedModulusAsymptotics.Exclusions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Signed continuation classes and the seven columns of the A4 table -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

open Filter

set_option autoImplicit false

namespace Syllables.Refined

variable {d m N : ℕ} {i j k : Fin d} {s t r : ℤˣ}

set_option maxHeartbeats 800000

variable {a b c : ℕ} {V U w : Word d} {z : ℤˣ}

def one (i : Fin d) (s : ℤˣ) := atom [(i,s)]

def A₀ (m N : ℕ) (i : Fin d) (s t : ℤˣ) : Lang d :=
  {w | ∃ c U, w = run (down i) t 1 ++ (run i s (c+1) ++ U) ∧
    Pattern m N i s 0 t 0 [] s c U}

def A₁ (m N : ℕ) (i : Fin d) (s t r : ℤˣ) : Lang d :=
  {w | ∃ V c U, w = run (down i) t 1 ++ (V ++ (run i s (c+1) ++ U)) ∧
    Pattern m N i s 0 t 0 V s c U ∧ V ∈ Start m (N-1) (down (down i)) r}

def Opp (m N : ℕ) (i : Fin d) (s t : ℤˣ) (a : ℕ) : Lang d :=
  {w | ∃ b V c U, w = run (down i) t (b+1) ++ (V ++ (run i (-s) (c+1) ++ U)) ∧
    Pattern m N i s 0 t b V (-s) c U ∧ min b 1 = a}

def belowReturn (m N : ℕ) (i : Fin d) (t : ℤˣ) :=
  cat (Many m (N-1) (down i) t) (both (Start m (N-1) i))

theorem shorten (h : Pattern m N i s a t b V z c U) : Pattern m N i s 0 t b V z c U := by
  refine ⟨h.adj,h.far,h.low,h.nextX,h.rest,?_⟩
  have ha := h.adm
  rw [run_add i s a 1] at ha
  simp only [List.append_assoc] at ha ⊢
  exact ha.append.2

theorem classes (h : w ∈ Back m N i s a t) :
    w ∈ belowReturn m N i t ∨ w ∈ Opp m N i s t 1 ∨
    (Single i t w ∧ (w ∈ A₀ m N i s t ∨ (∃ r, w ∈ A₁ m N i s t r) ∨
      (a = 0 ∧ w ∈ Opp m N i s t 0))) := by
  rcases parse_back h with h | ⟨b,V,z,c,U,rfl,hp⟩
  · exact Or.inl h
  rw [List.append_assoc]
  right
  cases b with
  | succ b =>
    have := hp.long
    subst z
    exact Or.inl ⟨_,_,_,_,rfl,shorten hp,by omega⟩
  | zero =>
    right
    refine ⟨⟨V,z,run i z c ++ U,hp.far,by simp [run,List.replicate_succ]⟩,?_⟩
    rcases signs s z with rfl | rfl
    · rcases hp.low with he | hv | hv
      · subst V; exact Or.inl ⟨_,_,rfl,shorten hp⟩
      · exact Or.inr (Or.inl ⟨1,_,_,_,rfl,shorten hp,hv⟩)
      · exact Or.inr (Or.inl ⟨-1,_,_,_,rfl,shorten hp,hv⟩)
    exact Or.inr (Or.inr ⟨hp.opposite.1,_,_,_,_,rfl,shorten hp,rfl⟩)

/-- The five switches control initial z after a short or long y, and the
two signs of the next return. The last switch concerns long y only. -/
structure Mask where
  zs : Bool
  zl : Bool
  same : Bool
  opp : Bool
  long : Bool

def Allowed (g : Mask) (i : Fin d) (s t r : ℤˣ) (w : Word d) : Prop :=
  (∀ b u, w = run (down i) t (b+1) ++ (down (down i),r)::u →
    (if b = 0 then g.zs else g.zl) = true) ∧
  (∀ b V v u, Far i V → w = run (down i) t (b+1) ++ (V ++ (i,v)::u) →
    (if b = 0 then if v = s then g.same else g.opp else if v = s then true else g.long) = true)

def permit (a : Bool) (L : Lang d) : Lang d := {w | a = true ∧ w ∈ L}

def pick (a : Bool) (r : ℤˣ) (F : ℤˣ → Lang d) : Lang d :=
  F (-r) ∪ permit a (F r)

def entry (m N : ℕ) (i : Fin d) (t : ℤˣ) (a : ℕ) (r : ℤˣ) : Lang d :=
  let j := down i
  cat (if a = 0 then one j t else runs (j,t) 2)
    (Start m N (down j) r ∪ cat (Back m N j t a r) (atom [] ∪ both (Start m N i)))

def pieces (m N : ℕ) (i : Fin d) (s t r : ℤˣ) (g : Mask) : Lang d :=
  runs (down i,t) 1 ∪
  (pick g.zs r (entry m N i t 0) ∪
  (pick g.zl r (entry m N i t 1) ∪
  (permit g.same (A₀ m N i s t ∪ pick g.zs r (A₁ m N i s t)) ∪
  (permit g.opp (Opp m N i s t 0) ∪ permit g.long (Opp m N i s t 1)))))

private theorem pick_mem {F : ℤˣ → Lang d} {a : Bool} (h : w ∈ F z)
    (he : z = r → a = true) : w ∈ pick a r F := by
  rcases signs r z with rfl | rfl
  · exact Or.inr ⟨he rfl,h⟩
  exact Or.inl h

private theorem cons_of_head {l : Letter d} (h : w.head? = some l) : ∃ v, w = l::v := by
  cases w with
  | nil => simp at h
  | cons x v => exact ⟨v, by simp_all⟩

private theorem entry_mem {g : Mask}
    (hw : Allowed g i s t r (run (down i) t (b+1) ++ U))
    (hu : U ∈ Start m N (down (down i)) z ∪
      cat (Back m N (down i) t (min b 1) z) (atom [] ∪ both (Start m N i))) :
    run (down i) t (b+1) ++ U ∈ pieces m N i s t r g := by
  have he (h : z = r) : (if b = 0 then g.zs else g.zl) = true := by
    subst z
    obtain ⟨v,hv⟩ : ∃ v, U = (down (down i),r)::v := by
      rcases hu with hs | ⟨w,hb,v,_,rfl⟩
      · exact cons_of_head hs.2.2.1
      obtain ⟨x,rfl⟩ := cons_of_head hb.2.1
      exact ⟨_,rfl⟩
    exact hw.1 b v (by rw [hv])
  cases b with
  | zero =>
    exact Or.inr (Or.inl (pick_mem (F := entry m N i t 0) (z := z)
      (join (show run (down i) t 1 ∈ one _ _ from rfl) hu) he))
  | succ b =>
    rw [min_eq_right (by omega : 1 ≤ b+1)] at hu
    exact Or.inr (Or.inr (Or.inl (pick_mem (F := entry m N i t 1) (z := z)
      (join (run_mem (by omega : 2 ≤ b+1+1)) hu) he)))

theorem pieces_mem {g : Mask} (h : w ∈ Start m N (down i) t ∨ w ∈ Back m N i s 0 t)
    (hw : Allowed g i s t r w) : w ∈ pieces m N i s t r g := by
  rcases h with hs | hb
  · obtain ⟨b,V,rfl,ht,_⟩ := first_run hs
    rcases tail_cases ht with rfl | ⟨v,hv | hv⟩
    · rw [List.append_nil]; exact Or.inl (run_mem (by omega))
    · exact entry_mem hw (z := v) (Or.inl ⟨hv.1,hv.2.1,hv.2.2.1,by have := hv.2.2.2; omega⟩)
    exact entry_mem hw (z := v) (Or.inr ⟨V,⟨tail_mono (tail_short ht (min_le_left _ _))
      (by omega),hv.2⟩,[],Or.inl rfl,List.append_nil _⟩)
  rcases classes hb with ⟨_,⟨b,V,rfl,hv⟩,U,hU,rfl⟩ | ho | ⟨_,ha | ⟨v,hv⟩ | ⟨_,ho⟩⟩
  · rw [List.append_assoc] at hw ⊢
    have hu : U ∈ both (Start m N i) := by
      rcases hU with h | h
      · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,by have := h.2.2.2; omega⟩
      exact Or.inr ⟨h.1,h.2.1,h.2.2.1,by have := h.2.2.2; omega⟩
    rcases hv with h | h
    · exact entry_mem hw (z := 1) (Or.inr (join
        (show V ∈ Back m N _ _ _ _ from ⟨tail_mono h.1 (by omega),h.2⟩) (Or.inr hu)))
    exact entry_mem hw (z := -1) (Or.inr (join
      (show V ∈ Back m N _ _ _ _ from ⟨tail_mono h.1 (by omega),h.2⟩) (Or.inr hu)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_,ho⟩))))
    obtain ⟨b,V,c,U,rfl,hp,he⟩ := ho
    have := hw.2 b V (-s) (run i (-s) c ++ U) hp.far (by rw [run_succ]; rfl)
    have hn : -s ≠ s := by rcases Int.units_eq_one_or s with rfl | rfl <;> decide
    simpa [show b ≠ 0 by omega,hn] using this
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,Or.inl ha⟩)))
    obtain ⟨c,U,rfl,hp⟩ := ha
    simpa using hw.2 0 [] s (run i s c ++ U) hp.far (by rw [run_succ]; rfl)
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,Or.inr (pick_mem hv ?_)⟩)))
    · obtain ⟨V,c,U,rfl,hp,_⟩ := hv
      simpa using hw.2 0 V s (run i s c ++ U) hp.far (by rw [run_succ]; rfl)
    · intro he
      subst v
      obtain ⟨V,c,U,rfl,_,hV⟩ := hv
      obtain ⟨x,rfl⟩ := cons_of_head hV.2.2.1
      exact hw.1 0 _ rfl
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_,ho⟩))))
  obtain ⟨b,V,c,U,rfl,hp,he⟩ := ho
  have := hw.2 b V (-s) (run i (-s) c ++ U) hp.far (by rw [run_succ]; rfl)
  have hn : -s ≠ s := by rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  simpa [show b = 0 by omega,hn] using this

end Syllables.Refined

end UnitriangularModularDiameter.FixedModulus
