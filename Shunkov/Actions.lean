module
public import Shunkov.Generic
public import Shunkov.Regular

/-!
# Permutation modules and their equivariant endomorphisms
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι H : Type} [Group H]

def permute (R k : Type) [Field R] [Field k] [Module R k]
    (ρ : H →* Equiv.Perm ι) : H →* ((ι → k) ≃ₗ[R] (ι → k)) where
  toFun g := LinearEquiv.funCongrLeft R k (ρ g).symm
  map_one' := by
    ext x i
    change x ((ρ 1).symm i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x i
    change x ((ρ (g*h)).symm i) = x ((ρ h).symm ((ρ g).symm i))
    rw [map_mul]
    rfl

variable {k : Type} [Field k] [Fintype ι] [DecidableEq ι]

/-- Left action on column vectors. -/
def move (k : Type) [Field k] (σ : Equiv.Perm ι) : Matrix ι ι k :=
  Matrix.of (fun i j => if i = σ j then 1 else 0)

variable (σ : Equiv.Perm ι) (M : Matrix ι ι k)

theorem move_right (i j : ι) : (M * move k σ) i j = M i (σ j) := by
  simp [Matrix.mul_apply, move]

omit [Fintype ι] in
theorem move_def (i j : ι) : move k σ i j = if j = σ.symm i then 1 else 0 := by
  simp only [move, of_apply, Equiv.eq_symm_apply, eq_comm (a := i)]

theorem move_left (i j : ι) : (move k σ * M) i j = M (σ.symm i) j := by
  simp [Matrix.mul_apply, move_def]

theorem move_vec (v : ι → k) (i : ι) : (move k σ *ᵥ v) i = v (σ.symm i) := by
  simp [mulVec, dotProduct, move_def]

theorem move_action (R : Type) [Field R] [Module R k] (ρ : H →* Equiv.Perm ι)
    (a : H) (v : ι → k) : move k (ρ a) *ᵥ v = permute R k ρ a v := by
  ext i
  exact move_vec _ _ i

omit [Fintype ι] in
theorem move_one : move k (1 : Equiv.Perm ι) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem move_ortho : move k σ * (move k σ)ᵀ = 1 := by
  ext i j
  rw [move_left, transpose_apply, move, of_apply, Equiv.apply_symm_apply, Matrix.one_apply]
  simp only [eq_comm (a := j)]

theorem move_unit : IsUnit (move k σ) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (move_ortho σ))

theorem dual_move : dual (move k σ) = move k σ := by
  rw [dual, inv_eq_right_inv (move_ortho σ), transpose_transpose]

omit [Fintype ι] in
theorem transpose_move : (move k σ)ᵀ = move k σ⁻¹ := by
  ext i j
  rw [transpose_apply, move_def]
  rfl

def Respects (ρ : H →* Equiv.Perm ι) (P : Subgroup H) (T : Matrix ι ι k) : Prop :=
  ∀ a ∈ P, ∀ i j, T (ρ a i) (ρ a j) = T i j

variable {ρ : H →* Equiv.Perm ι} {P Q : Subgroup H} {T : Matrix ι ι k}

theorem respects_iff : Respects ρ P T ↔ ∀ a ∈ P, move k (ρ a) * T = T * move k (ρ a) := by
  constructor
  · intro h a ha
    ext i j
    rw [move_left, move_right, ← h a ha ((ρ a).symm i) j, Equiv.apply_symm_apply]
  intro h a ha i j
  have hh := congrArg (fun A : Matrix ι ι k => A (ρ a i) j) (h a ha)
  simpa only [move_left, move_right, Equiv.symm_apply_apply] using hh.symm

theorem respects_one : Respects ρ P (1 : Matrix ι ι k) :=
  respects_iff.mpr (fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one])

theorem Respects.dualize (h : Respects ρ P T) : Respects ρ P (dual T) := by
  refine respects_iff.mpr (fun a ha => ?_)
  have := congrArg dual (respects_iff.mp h a ha)
  rwa [dual_mul, dual_mul, dual_move] at this

/-- Independent equivariant changes on the two sides. -/
structure Pair (k : Type) [Field k] (ρ : H →* Equiv.Perm ι) (P Q : Subgroup H) where
  left : Matrix ι ι k
  right : Matrix ι ι k
  fst : Respects ρ P left
  snd : Respects ρ Q right

namespace Pair

def identity : Pair k ρ P Q := ⟨1, 1, respects_one, respects_one⟩

instance : Nonempty (Pair k ρ P Q) := ⟨identity⟩

def opp (a : Pair k ρ P Q) : Pair k ρ P Q :=
  ⟨dual a.left, dual a.right, a.fst.dualize, a.snd.dualize⟩

def lines : Lines k (Pair k ρ P Q) where
  line a b t := {
    left := (1-t) • a.left + t • b.left
    right := (1-t) • a.right + t • b.right
    fst := fun g hg i j => by simp [a.fst g hg, b.fst g hg]
    snd := fun g hg i j => by simp [a.snd g hg, b.snd g hg] }
  start a b := by simp
  finish a b := by simp

end Pair

end Shunkov
