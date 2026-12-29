module

public import LiftFrames
public import ExactDiameters.Common.ColumnLift
public import ExactDiameters.Common.Orbits

/-! # Coordinate laws for the row and block method -/

@[expose] public section

namespace UnitriangularModularDiameter.Exact.Frames

set_option autoImplicit false

open FixedModulus.Binary

variable {k q : ℕ} {E : Type}

/-- Matrix identities used by the finite tests. Every use of a coordinate
encoding supplies the laws for that size and for every modulus. -/
structure Model (o : Ops k q E) where
  pack : Unitriangular (k+1) (q+1) → E
  decode : E → Unitriangular (k+1) (q+1)
  encode : ∀ b, pack (decode b) = b
  restore : ∀ g, decode (pack g) = g
  pack_one : pack 1 = o.zero
  zero_col : o.col o.zero = 0
  col_eq : ∀ {g h}, o.col (pack g) = o.col (pack h) ↔ lastColumn g = lastColumn h
  product : ∀ b c, decode (o.mul b c) = decode b * decode c
  reflection : ∀ b, matrix (decode (o.mirror b)) = reflect (matrix (decode b))
  inverse : ∀ b, decode (o.inv b) = (decode b)⁻¹
  unit : Bool → ℤˣ
  action : ∀ b i n, decode (o.move b (i,n)) = X i (unit n : ℤ) * decode b
  read_key : ∀ t, o.read t = pack (ofKey (k+1) (q+1) t)
  colors : ℕ → Fin (k+1) → ℤˣ
  conjugate : ∀ s, s < signs k → ∀ b, matrix (decode (o.flip s b)) =
    signDiagonal (q+1) (colors s) * matrix (decode b) * signDiagonal (q+1) (colors s)
  positive : 0 < k
  sign_bound : ∀ s, s < innerSigns k → 2*s+1 < signs k
  col_lt : ∀ b, o.col b < count k q
  row_lt : ∀ b, o.row b < width k q
  top_lt : ∀ b, o.top b < tops k q
  block_lt : ∀ b, o.block b < blocks k q
  col_join : ∀ h r, o.col (o.join h r) = 0
  join_eta : ∀ {b}, o.col b = 0 → o.join (o.block b) (o.row b) = b
  join_zero : o.join 0 0 = o.zero
  inv_zero : ∀ {b}, o.col b = 0 → o.col (o.inv b) = 0
  mul_zero : ∀ {b u}, o.col b = 0 → o.col u = 0 → o.col (o.mul b u) = 0
  flip_zero : ∀ s, ∀ {b}, o.col b = 0 → o.col (o.flip s b) = 0
  flip_col : ∀ s b, o.col (o.flip s (o.column (o.col b))) = o.col (o.flip s b)
  flip_row : ∀ s b, o.row (o.flip s (o.join 0 (o.row b))) = o.row (o.flip s b)
  flip_block : ∀ s, s < innerSigns k → ∀ b,
    o.block (o.flip (2*s) b) = orientBlock o (o.block b) s ∧
    o.block (o.flip (2*s+1) b) = orientBlock o (o.block b) s
  step_zero : ∀ h r (i : Fin (k+1)), i.val < k → ∀ n, o.col (o.move (o.join h r) (i,n)) = 0
  first_block : ∀ h r n, o.block (o.move (o.join h r) (0,n)) = o.block (o.join h 0)
  first_row : ∀ h r n, o.row (o.move (o.join h r) (0,n)) =
    o.row (o.move (o.withRow (o.first (o.top (o.join h 0))) r) (0,n))
  step_block : ∀ h r (i : Step k), 0 < i.1.val → o.block (o.move (o.join h r) i) =
    o.block (o.move (o.join h 0) i)
  step_row : ∀ h b (i : Step k), 0 < i.1.val → o.row (o.move (o.join h (o.row b)) i) = o.row b
  row_mul : ∀ b u, o.row (o.mul (o.join 0 (o.row b)) u) = o.row (o.mul b u)
  block_mul : ∀ b u, o.block (o.mul (o.join (o.block b) 0) u) = o.block (o.mul b u)
  inverse_row : ∀ {b}, o.col b = 0 → ∀ u, o.col (o.mirror (o.mul (o.join 0 (o.row b)) u)) =
    o.col (o.mirror (o.mul b u))
  split_end : ∀ {b}, o.col b = 0 → ∀ u, o.col (o.mul b u) =
    o.col (o.mul (o.join 0 (o.row b)) u) % (q+1) +
    (q+1) * (o.col (o.mul (o.join (o.block b) 0) u) / (q+1))

variable {o : Ops k q E}

namespace Model

variable (M : Model o)

noncomputable def enc : ColumnLift.Encoding (k+1) (q+1) E where
  pack := M.pack
  decode := M.decode
  encode := M.encode
  restore := M.restore
  col := o.col
  col_one := by rw [M.pack_one,M.zero_col]
  col_eq := M.col_eq
  mul := o.mul
  product := M.product
  mirror := o.mirror
  reflection := M.reflection
  inv := o.inv
  inverse := M.inverse
  move := o.move
  unit := M.unit
  action := M.action

noncomputable def len (b : E) := wordLength (M.decode b)

theorem len_flip (s : ℕ) (hs : s < signs k) (b : E) : M.len (o.flip s b) = M.len b :=
  length_signs _ (M.conjugate s hs b)

theorem len_mirror (b : E) : M.len (o.mirror b) = M.len b := M.enc.len_mirror b

theorem len_inv (b : E) : M.len (o.inv b) = M.len b := M.enc.len_inv b

theorem run_le (w : Path k) : M.len (run o w) ≤ w.length := by
  rw [run, ← M.pack_one]
  exact M.enc.path_le w

end Model

theorem all_spec {f : ℕ → Bool} {n : ℕ} (h : all f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he | hl
    · exact he.symm ▸ h.1
    exact ih h.2 i hl

theorem atV_ofFn {α : Type} [Inhabited α] {i n : ℕ} (f : Fin n → α) (hi : i < n) :
    atV (Vector.ofFn f) i = f ⟨i,hi⟩ := by
  simp [atV, getElem!_pos, hi]

end UnitriangularModularDiameter.Exact.Frames
