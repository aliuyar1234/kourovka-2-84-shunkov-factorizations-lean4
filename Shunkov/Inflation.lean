module
public import Shunkov.Representation

/-!
# Twisted copies of a matrix group

Every original entry is replaced by a diagonal matrix of its images
under field endomorphisms. An independent basis change in each block
preserves the pattern of zero blocks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι J k : Type} [Field k] [DecidableEq ι] [Fintype ι] [Fintype J] [DecidableEq J]

def blocks (S : ι → Matrix J J k) : Matrix (J × ι) (J × ι) k :=
  Matrix.of (fun x y => if x.2 = y.2 then S x.2 x.1 y.1 else 0)

variable (S : ι → Matrix J J k) (M : Matrix (J × ι) (J × ι) k) (i j : ι)

omit [Fintype J] [DecidableEq J] [Fintype ι] in
theorem blocks_apply : block i j (blocks S) = if i = j then S i else 0 := by
  ext x y
  by_cases h : i = j <;> simp [block, blocks, h]

omit [DecidableEq J] in
theorem blocks_left : block i j (blocks S * M) = S i * block i j M := by
  ext x y
  simp [block, blocks, Matrix.mul_apply, Fintype.sum_prod_type]

omit [DecidableEq J] in
theorem blocks_right : block i j (M * blocks S) = block i j M * S j := by
  ext x y
  simp [block, blocks, Matrix.mul_apply, Fintype.sum_prod_type]

theorem blocks_product (T : ι → Matrix J J k) (h : ∀ i, S i * T i = 1) :
    blocks S * blocks T = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  change block i j (blocks S * blocks T) x y = _
  rw [blocks_left, blocks_apply]
  by_cases he : i = j
  · subst j
    simp [h, Matrix.one_apply]
  simp [he]

theorem blocks_inv (h : ∀ i, IsUnit (S i)) : (blocks S)⁻¹ = blocks (fun i => (S i)⁻¹) :=
  inv_eq_right_inv (blocks_product _ _ fun i =>
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h i)))

theorem blocks_unit (h : ∀ i, IsUnit (S i)) : IsUnit (blocks S) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse
    (blocks_product S (fun i => (S i)⁻¹) fun i =>
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h i))))

variable (τ : J → k →+* k)

def inflate : Matrix ι ι k →* Matrix (J × ι) (J × ι) k where
  toFun A := Matrix.of (fun x y => if x.1 = y.1 then τ x.1 (A x.2 y.2) else 0)
  map_one' := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;> simp [h, Matrix.one_apply]
  map_mul' A B := by
    ext ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y <;> simp [h, Matrix.mul_apply, Fintype.sum_prod_type, map_sum]

theorem inflate_block (A : Matrix ι ι k) :
    block i j (inflate τ A) = diagonal (fun x => τ x (A i j)) := by
  ext x y
  simp [block, inflate, diagonal_apply]

theorem inflate_inj [Nonempty J] : Function.Injective (inflate (ι := ι) τ) := by
  intro A B he
  let x := Classical.arbitrary J
  ext i j
  apply (τ x).injective
  have hh := congrArg (fun M : Matrix (J × ι) (J × ι) k => M (x,i) (x,j)) he
  simpa [inflate] using hh

def pack (A : Matrix ι ι k) := blocks S * inflate τ A * (blocks S)⁻¹

variable {S}

theorem pack_block (hs : ∀ i, IsUnit (S i)) (A : Matrix ι ι k) :
    block i j (pack S τ A) = S i * diagonal (fun x => τ x (A i j)) * (S j)⁻¹ := by
  rw [pack, blocks_inv _ hs, blocks_right, blocks_left, inflate_block]

theorem pack_zero (hs : ∀ i, IsUnit (S i)) {A : Matrix ι ι k} (h : A i j = 0) :
    block i j (pack S τ A) = 0 := by
  simp [pack_block i j τ hs A, h]

theorem pack_one (hs : ∀ i, IsUnit (S i)) {A : Matrix ι ι k} (h : A i i = 1) :
    block i i (pack S τ A) = 1 := by
  simp [pack_block i i τ hs A, h, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hs i))]

theorem pack_restore (hs : ∀ i, IsUnit (S i)) {A : Matrix ι ι k}
    (h : block i j (pack S τ A) = 0) : block i j (inflate τ A) = 0 := by
  rw [pack, blocks_inv _ hs, blocks_right, blocks_left] at h
  have hu : IsUnit ((S j)⁻¹) := isUnit_nonsing_inv_iff.mpr (hs j)
  exact (hs i).mul_right_inj.mp (by rw [Matrix.mul_zero]; exact hu.mul_left_inj.mp (by
    rw [Matrix.zero_mul]; exact h))

variable {H : Type} [Group H]

theorem pack_rep [Nonempty J] (hs : ∀ i, IsUnit (S i)) {f : H →* Matrix ι ι k}
    (hf : Function.Injective f) :
    ∃ r : H →* Matrix (J × ι) (J × ι) k,
      Function.Injective r ∧ ∀ g, r g = pack S τ (f g) := by
  have hu := blocks_unit _ hs
  have hi := isUnit_nonsing_inv_iff.mpr hu
  refine ⟨changeBasis ((inflate τ).comp f) hi, change_inj hi ((inflate_inj τ).comp hf), ?_⟩
  intro g
  change (blocks S)⁻¹⁻¹ * inflate τ (f g) * (blocks S)⁻¹ = _
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)]
  rfl

theorem pack_mul (hs : ∀ i, IsUnit (S i)) (A B : Matrix ι ι k) :
    pack S τ (A * B) = pack S τ A * pack S τ B := by
  have hu := (isUnit_iff_isUnit_det _).mp (blocks_unit _ hs)
  rw [pack, pack, pack, map_mul, Matrix.mul_assoc _ (blocks S)⁻¹, ← Matrix.mul_assoc (blocks S)⁻¹,
    nonsing_inv_mul_cancel_left _ _ hu]
  simp only [Matrix.mul_assoc]

end Shunkov
