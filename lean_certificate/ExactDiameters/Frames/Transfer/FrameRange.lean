module

public import ExactDiameters.Frames.Transfer.FrameData

/-! # Coverage over a range of successive required lengths -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames.Relay.Cluster

set_option autoImplicit false

variable {k q t cap budget radius target : ℕ} {E F : Type} {o : Ops k q E}
    {z : Ops (k+1) q F} {u : Arithmetic F} {r : Link E F} {b : E} {g y : F}
    {ps : Plans (k+1) q F} {v : Arithmetic E} {d : Data k q E F} {accept : F → Bool} {keys : List ℕ}
    (M : Model o) (N : Model z)
    {base first undo threshold layers a e : ℕ} {times ts : List ℕ}

def Aligned (r : Link E F) :=
  (q+1)%2 = 0 → ∀ x b, z.shade (z.mul x (z.inv (r.embed b))) = (z.shade x + M.len b)%2

theorem residual_parity (h : Correct M N d base first radius undo) (hz : Accurate N)
    (hra : Aligned M (z := z) r) (ht : t ≤ target)
    (hy : High target (N.decode y)) (hc : (get d.outer (z.col y)).word.length = t)
    (he : z.mul (get d.outer (z.col y)).build (z.inv (r.embed b)) = y)
    (heven : (q+1)%2 = 0) : M.len b % 2 = (target-t)%2 := by
  have hh : N.len y % 2 = target%2 := by
    have := congrArg ZMod.val (hy.2 (Nat.dvd_of_mod_eq_zero heven))
    simpa only [Model.len,ZMod.val_natCast] using this
  have he' := hra heven (get d.outer (z.col y)).build b
  rw [he,hz heven,hh] at he'
  have heq := (h.color _ (N.col_lt y)).resolve_left (by omega)
  rw [heq,hc] at he'
  omega

theorem range_handled [BEq F] [LawfulBEq F] (h : Correct M N d base first radius undo)
    (hr : Fits M N r) (hc : AllSigns M) (hc' : AllSigns N) (hl : Compatible o z r)
    (hv : Agrees o v) (hu : Agrees z u) (hm : Ceiling M cap)
    (ho : Accurate M) (hz : Accurate N) (hra : Aligned M (z := z) r)
    (ht : 0 < target) (ht' : t ≤ target) (hth : threshold ≤ target-t)
    (hband : range o z v u r d cap target threshold layers keys times ts = true)
    (hall : ∀ i, threshold ≤ base+i → i ≤ first → i ∈ ts) (hin : t ∈ times) :
    Handled z N d.outer target keys t := by
  let accept := conclude o z v u r d cap target keys
  have hacc : Recognizes N target keys accept := conclude_sound M N h hr hv hu hm hz ht
  refine ranked_transfer M N (fun l => (q+1)%2 = 0 → l%2 = (target-t)%2)
    hr hc hc' hl hu h.stable h.large h.largeGood hacc h.small h.smallGood h.perm h.valid
    hv hband hall hth ?_ ?_
  · intro y b hy he hh
    exact residual_parity M N h hz hra ht' hy he hh
  intro b hb hpar hf
  let testAt := test o (testRow o z u r d.outer accept (index o z u d.outer t))
  have hm' : (target-t,testAt) ∈ tests o z v u r d cap target keys times :=
    List.mem_map.mpr ⟨t,hin,rfl⟩
  have hh := List.all_eq_true.mp hf _ hm'
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at hh
  rcases hh with (⟨he,hne⟩|⟨hp,hq|hs⟩)|h
  · exact (hne ((ho he b).trans (hpar he))).elim
  · have := fast_cost M N h hv _ _ hq
    omega
  · have := strong_cost M N h hv _ _ hs
    omega
  exact h

end UnitriangularModularDiameter.Exact.Frames.Relay.Cluster
