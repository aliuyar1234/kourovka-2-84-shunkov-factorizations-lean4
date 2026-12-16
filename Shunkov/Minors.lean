module
public import Shunkov.Windows
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Principal minors

Keeping columns in the set and replacing all other columns by the
corresponding identity columns makes Cramer's rule and the identity
for complementary minors direct matrix calculations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix
open scoped Classical

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]

def trim (s : Set ι) (M : Matrix ι ι k) : Matrix ι ι k :=
  M * mask s + mask sᶜ

def minor (s : Set ι) (M : Matrix ι ι k) : k := (trim s M).det

variable (s : Set ι) (M : Matrix ι ι k)

omit [Fintype ι] in
theorem mask_add : (mask s : Matrix ι ι k) + mask sᶜ = 1 := by
  ext i j
  by_cases h : i ∈ s <;> by_cases he : i = j <;>
    simp_all [mask, Matrix.one_apply]

theorem mask_mul : (mask s : Matrix ι ι k) * mask s = mask s := by
  rw [mask, diagonal_mul_diagonal]
  congr 1
  ext i
  split <;> simp

theorem minor_eq : minor s M = (window s M).det := by
  have ha : trim s M = 1 + (M - 1) * mask s := by
    rw [Matrix.sub_mul, Matrix.one_mul, trim, ← mask_add s (k := k)]
    abel
  have hb : window s M = 1 + mask s * ((M - 1) * mask s) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, mask_mul, ← Matrix.mul_assoc,
      window, ← mask_add s (k := k)]
    abel
  rw [minor, hb, det_one_add_mul_comm, Matrix.mul_assoc, mask_mul, ha]

theorem minor_transpose : minor s Mᵀ = minor s M := by
  rw [minor_eq, window_transpose, det_transpose, ← minor_eq]

theorem trim_entry (i j : ι) :
    trim s M i j = if j ∈ s then M i j else (1 : Matrix ι ι k) i j := by
  rw [trim, Matrix.add_apply, mask, mul_diagonal, mask, diagonal_apply, Matrix.one_apply]
  by_cases h : j ∈ s <;> by_cases he : i = j <;> simp [he, h]

variable {s M}

theorem minor_ne : minor s M ≠ 0 ↔ Clear s M := by
  rw [minor_eq, Clear, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem trim_unit (h : Clear s M) : IsUnit (trim s M) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (minor_ne.mpr h))

theorem minor_dual (s : Set ι) (hm : IsUnit M) :
    minor s (dual M) = minor sᶜ M / M.det := by
  have he : M * trim s M⁻¹ = trim sᶜ M := by
    rw [trim, Matrix.mul_add, ← Matrix.mul_assoc, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp hm), Matrix.one_mul, trim, compl_compl, add_comm]
  rw [dual, minor_transpose, eq_div_iff ((isUnit_iff_isUnit_det _).mp hm).ne_zero,
    mul_comm, minor, minor, ← det_mul, he]

theorem minor_insert {i : ι} {x : ι → k} (h : trim s M *ᵥ x = M.col i) :
    minor (insert i s) M = minor s M * x i := by
  have he : trim (insert i s) M = (trim s M).updateCol i (M.col i) := by
    ext a b
    by_cases hb : b = i
    · subst b
      simp [trim_entry]
    simp [trim_entry, hb]
  rw [minor, he, ← cramer_apply, ← h, cramer_eq_adjugate_mulVec,
    mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  rfl

theorem minor_isolated {i : ι} (hi : ∀ j ∈ s, M j i = 0) :
    minor (insert i s) M = minor s M * M i i := by
  apply minor_insert (x := M.col i)
  have he : mask s *ᵥ M.col i = 0 := by
    ext j
    rw [mask_apply, col_apply]
    split
    · exact hi j ‹j ∈ s›
    · rfl
  rw [trim, add_mulVec, ← mulVec_mulVec, he, mulVec_zero, zero_add]
  ext j
  rw [mask_apply]
  split
  · rfl
  · exact (hi j (not_not.mp ‹j ∉ sᶜ›)).symm

end Shunkov
