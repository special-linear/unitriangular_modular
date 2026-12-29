module

public import ExactDiameters.WindowAffine
public import ExactDiameters.Binary.WindowPaths
public import ExactDiameters.WindowLabels
public import ExactDiameters.Results.BinaryNine

/-! # Using the affine sweeps and the checked labels to bound length -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.DoubleSweep

set_option autoImplicit false

open FixedModulus.Binary
open BinaryBall (size distance)

set_option maxHeartbeats 1500000

private theorem lookup {n : ℕ} (f : ℕ → Guide) (i : ℕ) (hi : i < n) :
    (Vector.ofFn (n := n) fun j => f j.val).toArray[i]! = f i := by
  let v : Vector Guide n := Vector.ofFn fun j => f j.val
  have h : i < v.toArray.size := by simpa using hi
  change v.toArray[i]! = _
  rw [getElem!_pos v.toArray i h]
  change v[i] = _
  rw [show v = Vector.ofFn (n := n) (fun j => f j.val) from rfl, Vector.getElem_ofFn]

theorem at9_eq (x : W) : at9 x = guide 8 (col9 x) :=
  lookup (guide 8) _ (col9_lt x)

theorem at10_eq (g : Key) : at10 g = guide 9 (col10 g) :=
  lookup (guide 9) _ (col10_lt g)


private theorem travel_v (x y v : W) (w : Path) :
    (travel ⟨x,v⟩ w).v = (travel ⟨y,v⟩ w).v := by
  induction w generalizing x y v with
  | nil => rfl
  | cons i w ih => exact ih (move9 i.val x) (move9 i.val y) (moveCol i.val v)

theorem guide10_up {v : Nat} (hv : v < 512) (x : W) :
    lift (guide 9 v) x = travel (embed x) (prepare 9 v).up := by
  have hc := guides10 ⟨v,hv⟩
  have hu := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  have ht := (Bool.and_eq_true_iff.mp hc).2
  have he : (travel (embed 0) (prepare 9 v).up).v = (prepare 9 v).col :=
    beq_iff_eq.mp (Bool.or_eq_true_iff.mp ht |>.resolve_left (by decide))
  have hs : (travel (embed x) (prepare 9 v).up).v = (prepare 9 v).col :=
    (travel_v x 0 0 _).trans he
  have hx : (travel (embed x) (prepare 9 v).up).x = (guide 9 v).up.act x := by
    rw [travel_x]
    exact (compile_act hu x).symm
  show Key.mk ((guide 9 v).up.act x) (prepare 9 v).col = _
  rw [← hs, ← hx]

theorem gather_lt (x : W) : (gather x).toNat < size :=
  UInt64.lt_iff_toNat_lt.mp (gather_bound x)

theorem restored (x : W) (h : x >>> 56 = 0) :
    small (spread (gather x)) = small x := by
  apply ext_upper
  intro i j hij
  rw [small_entry _ hij, small_entry _ hij]
  exact congrArg val ((restoreBits x h).apply i.castSucc j.castSucc (by simpa))

theorem label_cap {a : ByteArray} (ha : labels a = true) {k : ℕ} (hk : k < size) :
    distance a k ≤ 34 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Slices.spec ha k (Nat.zero_le _) (by simpa using hk))).1

theorem label_sound {a : ByteArray} (ha : labels a = true) {k : ℕ} (hk : k < size) :
    size9 (spread k.toUInt64) ≤ distance a k := by
  suffices ∀ d k, k < size → distance a k = d → size9 (spread k.toUInt64) ≤ d from
    this _ _ hk rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx hd
    have ht := (Bool.and_eq_true_iff.mp
      (Slices.spec ha x (Nat.zero_le _) (by simpa using hx))).2
    have go (i : Fin 7) (hs : shorter a (spread x.toUInt64) (distance a x) i.val = true) :
        size9 (spread x.toUInt64) ≤ d := by
      have hl := of_decide_eq_true hs
      rw [hd] at hl
      have hu := ih _ hl _ (gather_lt _) rfl
      have he := restored _ (move_clear _ (spread_clear x.toUInt64) i)
      have hm := short_move9 (spread x.toUInt64) i.castSucc
      rw [Fin.val_castSucc] at hm
      unfold size9 at *
      rw [Nat.toUInt64, UInt64.ofNat_toNat, he] at hu
      exact hm.trans (Nat.succ_le_of_lt (hu.trans_lt hl))
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with ((((((he | h) | h) | h) | h) | h) | h) | h
    · have h0 : small (spread (0 : ℕ).toUInt64) = 1 := by
        apply ext_upper
        intro i j hij
        rw [small_entry _ hij]
        refine Eq.trans ?_ (Matrix.one_apply_ne hij.ne).symm
        change val (entry (embed 0) i.val j.val) = 0
        simp [val, entry, bit, embed]
      rw [he,size9,h0]
      exact (wordLength_le_iff _ _).mpr ⟨[], rfl, Nat.zero_le _⟩
    · exact go 0 h
    · exact go 1 h
    · exact go 2 h
    · exact go 3 h
    · exact go 4 h
    · exact go 5 h
    · exact go 6 h

theorem clear_bound {a : ByteArray} (ha : labels a = true) {x : W} (h : x >>> 56 = 0) :
    size9 x ≤ distance a (gather x).toNat := by
  have hl := label_sound ha (gather_lt x)
  rw [Nat.toUInt64, UInt64.ofNat_toNat, size9, restored x h] at hl
  exact hl

theorem bound9_sound {a : ByteArray} (ha : labels a = true) (x : W) :
    size9 x ≤ bound9 a x := by
  have h := clear_bound ha (clear9 checked_plans x)
  have ht := (short_run x (plan9 x).down).trans (Nat.add_le_add_right h _)
  rw [bound9, at9_eq, guide9_down (col9_lt x)]
  rw [plan9_eq] at ht
  exact ht

theorem reduction (g : Key) :
    len g ≤ size9 ((at10 g).down.act g.x) + (at10 g).cost := by
  have ht := short_travel g (plan10 g).down
  have he := clear_eq _ (clear10 checked_plans g)
  unfold len at ht
  rw [he] at ht
  have hl := ht.trans (Nat.add_le_add_right (embed_le _) _)
  rw [travel_x, plan10_eq] at hl
  rw [at10_eq, guide10_down (col10_lt g)]
  exact hl

theorem limit9 (x : W) : size9 x ≤ 43 := diameter_le_iff.mp upper_9_mod_2 (small x)

end UnitriangularModularDiameter.Exact.DoubleSweep
