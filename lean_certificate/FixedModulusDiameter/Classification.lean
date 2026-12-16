module

public import FixedModulusDiameter.Rules

/-! # Parsing admissible words and their first returns -/

@[expose] public section

namespace UnitriangularModularDiameter.FixedModulus

set_option autoImplicit false

variable {d m : ℕ}

namespace Syllables

variable {i j : Fin d} {s t : ℤˣ} {a N : ℕ} {u v w : Word d}

def Below (i : Fin d) (w : Word d) := ∀ b ∈ w, b.1 ≤ i

def Hit (i : Fin d) (w : Word d) := ∃ b ∈ w, b.1 = i

def Start (m N : ℕ) (i : Fin d) (s : ℤˣ) : Lang d :=
  {w | Admissible m w ∧ Below i w ∧ w.head? = some (i,s) ∧ w.length ≤ N}

/-- a counts the letters after the first in the initial syllable. -/
def Tail (m N : ℕ) (i : Fin d) (s : ℤˣ) (a : ℕ) : Lang d :=
  {w | Admissible m (run i s (a+1) ++ w) ∧ Below i w ∧
    (∀ b, w.head? = some b → b.1 ≠ i) ∧ w.length ≤ N}

def Back (m N : ℕ) (i : Fin d) (s : ℤˣ) (a : ℕ) (t : ℤˣ) : Lang d :=
  {w | w ∈ Tail m N i s a ∧ w.head? = some (down i,t) ∧ Hit i w}

def Single (i : Fin d) (t : ℤˣ) (w : Word d) :=
  ∃ (V : Word d) (z : ℤˣ) (U : Word d), Far i V ∧ w = (down i,t) :: (V ++ (i,z) :: U)

def Heavy (m N : ℕ) (i : Fin d) (s : ℤˣ) (a : ℕ) (t : ℤˣ) : Lang d :=
  {w | w ∈ Back m N i s a t ∧ ¬ Single i t w}

def both (F : ℤˣ → Lang d) := F 1 ∪ F (-1)

theorem mem_both {F : ℤˣ → Lang d} (s : ℤˣ) (h : w ∈ F s) : w ∈ both F := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Or.inl h
  exact Or.inr h

theorem drop_prefix (u : Word d) {v : Word d} (h : Admissible m (u ++ v)) :
    Admissible m v := h.append.2

theorem tail_short (h : w ∈ Tail m N i s a) {b : ℕ} (hb : b ≤ a) :
    w ∈ Tail m N i s b := by
  refine ⟨?_,h.2⟩
  apply drop_prefix (run i s (a-b))
  rw [← List.append_assoc, ← run_add, show a-b+(b+1) = a+1 by omega]
  exact h.1

theorem tail_first (h : w ∈ Tail m N i s a) (hw : w ≠ []) :
    ∃ t, w.head? = some (down i,t) ∧ (down i).val+1 = i.val := by
  cases w with
  | nil => contradiction
  | cons b w =>
    have hh := (tail_short h (Nat.zero_le _)).1
    have hd : i.val ≤ b.1.val + 1 :=
      Admissible.descent (a := (i,s)) (b := b) (w := w) hh
    have hl := h.2.1 b (by simp)
    have hn := h.2.2.1 b rfl
    have he : b.1 = down i := Fin.ext (by dsimp [down]; omega)
    exact ⟨b.2, by simp [← he], by dsimp [down]; omega⟩

theorem tail_below (h : w ∈ Tail m N i s a) (hh : ¬Hit i w) : Below (down i) w := by
  intro b hb
  have hn : b.1 ≠ i := fun e => hh ⟨b,hb,e⟩
  have := h.2.1 b hb
  apply Fin.le_def.mpr
  dsimp [down]
  omega

theorem tail_cases (h : w ∈ Tail m N i s a) :
    w = [] ∨ ∃ t, w ∈ Start m N (down i) t ∨ w ∈ Back m N i s a t := by
  by_cases hw : w = []
  · exact Or.inl hw
  obtain ⟨t,ht,_⟩ := tail_first h hw
  by_cases hh : Hit i w
  · exact Or.inr ⟨t,Or.inr ⟨h,ht,hh⟩⟩
  exact Or.inr ⟨t,Or.inl ⟨h.1.append.2,tail_below h hh,ht,h.2.2.2⟩⟩

private theorem run_prefix (x : Letter d) (w : Word d) :
    ∃ k : ℕ, ∃ u : Word d, List.replicate k x ++ u = w ∧ u.head? ≠ some x := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons b w ih =>
    by_cases h : b = x
    · obtain ⟨k,u,he,hu⟩ := ih
      exact ⟨k+1,u,by simp [List.replicate_succ,h,he],hu⟩
    exact ⟨0,b::w,rfl,by simp [h]⟩

theorem first_run (h : w ∈ Start m N i s) :
    ∃ k : ℕ, ∃ u : Word d, w = run i s (k+1) ++ u ∧ u ∈ Tail m (N-1) i s k ∧
      k+1+u.length ≤ N := by
  obtain ⟨ha,hb,he,hl⟩ := h
  cases w with
  | nil => simp at he
  | cons b w =>
    have : b = (i,s) := by simpa using he
    subst b
    obtain ⟨k,u,hu,hn⟩ := run_prefix (i,s) w
    have e : (i,s)::w = run i s (k+1) ++ u := by rw [run_succ]; simp [run,hu]
    rw [e] at ha hb hl
    rw [List.length_append,run_length] at hl
    refine ⟨k,u,e,⟨ha,fun c hc => hb _ (List.mem_append_right _ hc),?_,by omega⟩,hl⟩
    rintro ⟨j,t⟩ ht (hji : j = i)
    subst j
    rcases signs s t with rfl | hneg
    · exact hn ht
    subst t
    cases u with
    | nil => simp at ht
    | cons b u =>
      have : b = (i,-s) := by simpa using ht
      subst b
      rw [run_add,List.append_assoc] at ha
      exact no_inverse i s (Admissible.append (u := [(i,s),(i,-s)]) (v := u) ha.append.2).1

theorem split_back (h : w ∈ Back m N i s a t) :
    ∃ (b : Word d) (z : ℤˣ) (v : Word d), w = b ++ v ∧
      b ∈ Start m (N-1) (down i) t ∧ v ∈ Start m (N-1) i z ∧ (down i).val+1 = i.val := by
  obtain ⟨ht,hh,hx⟩ := h
  obtain ⟨_,_,hi⟩ := tail_first ht (by intro h; simp [h] at hh)
  obtain ⟨u,v,rfl,hu,hv⟩ := split_record i w ht.2.1
  have hv' : v.head?.map Prod.fst = some i := hv.resolve_left (by
    intro he
    subst v
    rw [List.append_nil] at hx
    obtain ⟨b,hb,hb'⟩ := hx
    exact (hu b hb).ne hb')
  have hu' : u.head? = some (down i,t) := by
    cases u with
    | nil =>
      change v.head? = _ at hh
      rw [hh] at hv'
      simp at hv'
      exfalso; omega
    | cons => exact hh
  have hl := ht.2.2.2
  rw [List.length_append] at hl
  have h₁ : 0 < u.length := List.length_pos_iff.mpr (by rintro rfl; simp at hu')
  have h₂ : 0 < v.length := List.length_pos_iff.mpr (by rintro rfl; simp at hv')
  have ha := ht.1.append.2.append
  have huv (b) (hb : b ∈ u) : b.1 ≤ down i := by have := hu b hb; omega
  have hvv (b) (hb : b ∈ v) : b.1 ≤ i := ht.2.1 _ (List.mem_append_right _ hb)
  obtain ⟨z,hz⟩ : ∃ z, v.head? = some (i,z) := by
    cases v with
    | nil => simp at hv'
    | cons b v => exact ⟨b.2,by simp [← (show b.1 = i by simpa using hv')]⟩
  exact ⟨u,z,v,rfl,⟨ha.1,huv,hu',by omega⟩,⟨ha.2,hvv,hz,by omega⟩,hi⟩

def Many (m N : ℕ) (i : Fin d) (s : ℤˣ) : Lang d :=
  {w | ∃ b : ℕ, ∃ V : Word d, w = run i s (b+1) ++ V ∧
    V ∈ both (Back m (N-1) i s (min b 1))}

structure Pattern (m N : ℕ) (i : Fin d) (s : ℤˣ) (a : ℕ) (t : ℤˣ)
    (b : ℕ) (V : Word d) (z : ℤˣ) (c : ℕ) (U : Word d) : Prop where
  adj : (down i).val+1 = i.val
  far : Far i V
  low : V = [] ∨ V ∈ both (Start m (N-1) (down (down i)))
  nextX : run i z (c+1) ++ U ∈ Start m (N-1) i z
  rest : U ∈ Tail m (N-1) i z c
  adm : Admissible m (run i s (a+1) ++ run (down i) t (b+1) ++ V ++ run i z (c+1) ++ U)

theorem tail_mono (h : w ∈ Tail m N i s a) {M : ℕ} (hle : N ≤ M) :
    w ∈ Tail m M i s a := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hle⟩

theorem parse_back (h : w ∈ Back m N i s a t) :
    (w ∈ cat (Many m (N-1) (down i) t) (both (Start m (N-1) i))) ∨
    ∃ b V z c U, w = run (down i) t (b+1) ++ V ++ (run i z (c+1) ++ U) ∧
      Pattern m N i s a t b V z c U := by
  obtain ⟨u,z,v,rfl,hu,hv,hi⟩ := split_back h
  obtain ⟨b,V,hb,ht,_⟩ := first_run hu
  by_cases hh : Hit (down i) V
  · have hh' : V ≠ [] := by rintro rfl; simp [Hit] at hh
    obtain ⟨r,hr,_⟩ := tail_first ht hh'
    have hret : V ∈ Back m (N-1-1) (down i) t (min b 1) r :=
      ⟨tail_short ht (min_le_left _ _),hr,hh⟩
    exact Or.inl ⟨u,⟨b,V,hb,mem_both (F := Back m (N-1-1) (down i) t (min b 1)) r hret⟩,
      v,mem_both (F := Start m (N-1) i) z hv,rfl⟩
  obtain ⟨c,U,he,hU,_⟩ := first_run hv
  subst u v
  refine Or.inr ⟨b,V,z,c,U,rfl,hi,?_,?_,hv,tail_mono hU (by omega),?_⟩
  · intro l hl
    have := ht.2.1 l hl
    have : l.1 ≠ down i := fun e => hh ⟨l,hl,e⟩
    omega
  · by_cases h0 : V = []
    · exact Or.inl h0
    obtain ⟨r,hr,_⟩ := tail_first ht h0
    exact Or.inr (mem_both (F := Start m (N-1) (down (down i))) r
      ⟨ht.1.append.2,tail_below ht hh,hr,ht.2.2.2.trans (by omega)⟩)
  simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using h.1.1

variable {b c : ℕ} {V U : Word d} {z : ℤˣ}

theorem Pattern.factor (h : Pattern m N i s a t b V z c U)
    {l r : ℕ} (hl : l ≤ a+1) (hr : r ≤ c+1) :
    Admissible m (run i s l ++ run (down i) t (b+1) ++ V ++ run i z r) := by
  apply drop_prefix (run i s (a+1-l))
  apply (Admissible.append (v := run i z (c+1-r) ++ U) ?_).1
  have ha := h.adm
  rw [show run i s (a+1) = run i s (a+1-l) ++ run i s l by
    rw [← run_add, Nat.sub_add_cancel hl],
    show run i z (c+1) = run i z r ++ run i z (c+1-r) by rw [← run_add, Nat.add_sub_of_le hr]] at ha
  simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using ha

theorem Pattern.long (h : Pattern m N i s a t (b+1) V z c U) : z = -s := by
  rcases signs s z with he | he
  · subst z
    exact False.elim (((long_same (m := m) h.adj s t b).across h.far).exclude rfl
      (h.factor (l := 1) (r := 1) (by omega) (by omega)))
  exact he

theorem Pattern.opposite (h : Pattern m N i s a t 0 V (-s) c U) :
    a = 0 ∧ c = 0 := by
  constructor
  · by_contra hn
    exact ((opposite_left (m := m) h.adj s t).across h.far).exclude rfl
      (h.factor (l := 2) (r := 1) (by omega) (by omega))
  by_contra hn
  exact ((opposite_right (m := m) h.adj s t).across h.far).exclude rfl
    (h.factor (l := 1) (r := 2) (by omega) (by omega))

theorem Pattern.finish (h : Pattern m N i s a t b [] (-s) 0 U) : U = [] := by
  by_contra hn
  obtain ⟨v,hv,_⟩ := tail_first h.rest hn
  obtain ⟨w,rfl⟩ : ∃ w, U = (down i,v)::w := by
    cases U with
    | nil => contradiction
    | cons l w => exact ⟨w, by simpa using hv⟩
  have ha := h.adm
  rw [run_add i s a 1] at ha
  simp only [List.append_nil,List.append_assoc] at ha
  have hh : Admissible m (run i s 1 ++ run (down i) t (b+1) ++ run i (-s) 1 ++ run (down i) v 1) := by
    apply (Admissible.append (v := w) ?_).1
    simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using ha.append.2
  exact (terminal_return h.adj s t v (b+1)).exclude rfl hh

theorem Pattern.same (h : Pattern m N i s a t 0 [] s c U) :
    U ∈ atom [] ∪ (Start m (N-1) (down i) t ∪ Heavy m (N-1) i s 0 t) := by
  by_cases hn : U = []
  · exact Or.inl hn
  obtain ⟨v,hv,_⟩ := tail_first h.rest hn
  have ha := h.adm
  rw [run_add i s a 1] at ha
  simp only [List.append_nil,List.append_assoc] at ha
  have hh : Admissible m ((run i s 1 ++ run (down i) t 1 ++ run i s (c+1)) ++ U) := by
    simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using ha.append.2
  have he : v = t := by
    rcases signs t v with he | he
    · exact he
    subst v
    obtain ⟨w,rfl⟩ : ∃ w, U = (down i,-t)::w := by
      cases U with
      | nil => contradiction
      | cons l w => exact ⟨w, by simpa using hv⟩
    exfalso
    apply (reversed_y (m := m) h.adj s t (c+1)).exclude rfl
    apply (Admissible.append (v := w) ?_).1
    simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using hh
  subst v
  by_cases hx : Hit i U
  · refine Or.inr (Or.inr ⟨⟨tail_short h.rest (Nat.zero_le _),hv,hx⟩,?_⟩)
    rintro ⟨W,z,l,hf,rfl⟩
    have hu : Admissible m
        (run i s 1 ++ run (down i) t 1 ++ run i s (c+1) ++ run (down i) t 1 ++ W ++ run i z 1) := by
      apply (Admissible.append (v := l) ?_).1
      simpa only [List.append_assoc,run,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using hh
    rcases signs s z with he | he <;> subst z
    · exact ((third_same (m := m) h.adj s t c).across hf).exclude rfl hu
    exact ((third_opposite (m := m) h.adj s t c).across hf).exclude rfl hu
  exact Or.inr (Or.inl ⟨h.rest.1.append.2,tail_below h.rest hx,hv,h.rest.2.2.2⟩)

local infixr:65 " ⋄ " => cat

theorem join {L M : Lang d} (h : u ∈ L) (h' : v ∈ M) : u ++ v ∈ L ⋄ M :=
  ⟨u,h,v,h',rfl⟩

theorem run_mem {l k : ℕ} (h : k ≤ l) : run i s l ∈ runs (i,s) k :=
  ⟨l-k, by rw [Nat.add_sub_of_le h]; rfl⟩

/-- Case 1. At least two letters of the adjacent lower color. -/
def caseS (m N : ℕ) (i : Fin d) (s t : ℤˣ) : Lang d :=
  let j := down i
  (Many m N j t ⋄ both (Start m N i)) ∪
  (runs (j,t) 2 ⋄ ((both (Start m N (down j)) ⋄ Start m N i (-s)) ∪
    (atom [(i,-s)] ∪ (runs (i,-s) 2 ⋄ Tail m N i (-s) 1))))

/-- Case 2. One lower letter and a return with the same sign. -/
def caseA (m N : ℕ) (i : Fin d) (s t : ℤˣ) : Lang d :=
  let j := down i
  atom [(j,t)] ⋄ ((both (Start m N (down j)) ⋄ Start m N i s) ∪
    (runs (i,s) 1 ⋄ (atom [] ∪ (Start m N j t ∪ Heavy m N i s 0 t))))

/-- Case 3. One lower letter and a return with the opposite sign. -/
def caseB (m N : ℕ) (i : Fin d) (s t : ℤˣ) : Lang d :=
  let j := down i
  atom [(j,t)] ⋄ (atom [(i,-s)] ∪
    (both (Start m N (down j)) ⋄ atom [(i,-s)] ⋄ Tail m N i (-s) 0))

theorem parse_cases (h : w ∈ Back m N i s a t) :
    w ∈ caseS m (N-1) i s t ∨
    (Single i t w ∧ (w ∈ caseA m (N-1) i s t ∨ (a = 0 ∧ w ∈ caseB m (N-1) i s t))) := by
  rcases parse_back h with h₁ | ⟨b,V,z,c,U,rfl,hp⟩
  · exact Or.inl (Or.inl h₁)
  cases b with
  | succ b =>
    have he := hp.long
    subst z
    apply Or.inl
    apply Or.inr
    rw [List.append_assoc]
    refine join (run_mem (by omega)) ?_
    rcases hp.low with he | hv
    · subst V
      rw [List.nil_append]
      apply Or.inr
      cases c with
      | zero =>
        have := hp.finish
        subst U
        exact Or.inl (show run i (-s) (0+1) ++ [] = [(i,-s)] by simp [run])
      | succ c => exact Or.inr (join (run_mem (by omega)) (tail_short hp.rest (by omega)))
    exact Or.inl (join hv hp.nextX)
  | zero =>
    apply Or.inr
    constructor
    · exact ⟨V,z,run i z c ++ U,hp.far,by simp [run,List.replicate_succ]⟩
    rw [List.append_assoc]
    rcases signs s z with he | he <;> subst z
    · refine Or.inl (join (show run (down i) t 1 ∈ atom [(down i,t)] from rfl) ?_)
      rcases hp.low with he | hv
      · subst V
        rw [List.nil_append]
        exact Or.inr (join (run_mem (by omega)) hp.same)
      exact Or.inl (join hv hp.nextX)
    obtain ⟨rfl,rfl⟩ := hp.opposite
    refine Or.inr ⟨rfl,join (show run (down i) t 1 ∈ atom [(down i,t)] from rfl) ?_⟩
    rcases hp.low with he | hv
    · subst V
      have := hp.finish
      subst U
      exact Or.inl (show [] ++ (run i (-s) (0+1) ++ []) = [(i,-s)] by simp [run])
    exact Or.inr (join hv (join (show run i (-s) 1 ∈ atom [(i,-s)] from rfl) hp.rest))

theorem heavy_sub :
    Heavy m N i s a t ⊆ caseS m (N-1) i s t :=
  fun _ hw => (parse_cases hw.1).resolve_right (fun hs => hw.2 hs.1)

theorem tail_sub :
    Tail m N i s a ⊆ atom [] ∪ (both (Start m N (down i)) ∪ both (Back m N i s a)) := by
  intro w hw
  rcases tail_cases hw with he | ⟨v,hv | hv⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl (mem_both (F := Start m N (down i)) v hv))
  exact Or.inr (Or.inr (mem_both (F := Back m N i s a) v hv))

/-- Use a single letter or a run of at least two, keeping the sign fixed. -/
def syllable (i : Fin d) (s : ℤˣ) (F : ℕ → Lang d) :=
  (atom [(i,s)] ⋄ F 0) ∪ (runs (i,s) 2 ⋄ F 1)

theorem syllable_mem {F : ℕ → Lang d} (k : ℕ) (h : w ∈ F (min k 1)) :
    run i s (k+1) ++ w ∈ syllable i s F := by
  cases k with
  | zero => exact Or.inl (join (show run i s 1 ∈ atom [(i,s)] from rfl) h)
  | succ k =>
    rw [min_eq_right (by omega : 1 ≤ k+1)] at h
    exact Or.inr (join (run_mem (by omega)) h)

theorem start_sub :
    Start m N i s ⊆ syllable i s (Tail m (N-1) i s) := by
  intro w hw
  obtain ⟨k,u,rfl,h,_⟩ := first_run hw
  exact syllable_mem k (tail_short h (min_le_left _ _))

theorem many_sub :
    Many m N i s ⊆ syllable i s (fun a => both (Back m (N-1) i s a)) := by
  rintro _ ⟨k,u,rfl,h⟩
  exact syllable_mem (F := fun a => both (Back m (N-1) i s a)) k h

end Syllables

end UnitriangularModularDiameter.FixedModulus
