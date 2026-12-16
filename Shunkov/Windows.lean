module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Principal submatrices and complementary tests

The window acts as the identity off the chosen indices. This keeps all
matrices the same size, including at the empty and full cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix
open scoped Classical

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]

def mask (s : Set ι) : Matrix ι ι k := diagonal (fun i => if i ∈ s then 1 else 0)

def window (s : Set ι) (M : Matrix ι ι k) : Matrix ι ι k :=
  mask s * M * mask s + mask sᶜ

def Clear (s : Set ι) (M : Matrix ι ι k) : Prop := IsUnit (window s M)

def Off (s : Set ι) (v : ι → k) : Prop := ∀ i ∈ s, v i = 0

variable {s : Set ι} {M : Matrix ι ι k} {v : ι → k}

theorem mask_apply (s : Set ι) (v : ι → k) (i : ι) :
    (mask s *ᵥ v) i = if i ∈ s then v i else 0 := by
  rw [mask, mulVec_diagonal]
  split <;> simp

theorem mask_eq (h : Off sᶜ v) : mask s *ᵥ v = v := by
  ext i
  rw [mask_apply]
  split
  · rfl
  · exact (h i ‹i ∉ s›).symm

theorem window_on (hi : ∀ i ∈ sᶜ, v i = 0) {i : ι} (h : i ∈ s) :
    (window s M *ᵥ v) i = (M *ᵥ v) i := by
  rw [window, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mask_eq hi,
    Pi.add_apply, mask_apply, mask_apply, ite_eq_left h, ite_eq_right (by simpa using h), add_zero]

theorem window_off {i : ι} (h : i ∈ sᶜ) : (window s M *ᵥ v) i = v i := by
  rw [window, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    Pi.add_apply, mask_apply, mask_apply, ite_eq_right h, ite_eq_left h, zero_add]

theorem clear_iff : Clear s M ↔
    ∀ x : ι → k, Off sᶜ x → Off s (M *ᵥ x) → x = 0 := by
  rw [Clear, ← mulVec_injective_iff_isUnit]
  constructor
  · intro h x h₁ h₂
    apply h
    rw [mulVec_zero]
    ext i
    by_cases hi : i ∈ s
    · exact (window_on h₁ hi).trans (h₂ i hi)
    exact (window_off hi).trans (h₁ i hi)
  intro h x y he
  have hh : window s M *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
  have hs : Off sᶜ (x - y) :=
    fun i hi => (window_off (M := M) hi).symm.trans (congrFun hh i)
  exact sub_eq_zero.mp (h _ hs (fun i hi =>
    (window_on hs hi).symm.trans (congrFun hh i)))

theorem window_transpose (s : Set ι) (M : Matrix ι ι k) :
    window s Mᵀ = (window s M)ᵀ := by
  simp [window, mask, transpose_mul, Matrix.mul_assoc]

theorem clear_all_iff : Clear Set.univ M ↔ IsUnit M := by
  simp [Clear, window, mask]

def dual (M : Matrix ι ι k) : Matrix ι ι k := M⁻¹ᵀ

theorem dual_mul (M N : Matrix ι ι k) : dual (M * N) = dual M * dual N := by
  rw [dual, Matrix.mul_inv_rev, transpose_mul]
  rfl

theorem dual_transpose (M : Matrix ι ι k) : dual Mᵀ = (dual M)ᵀ := by
  rw [dual, dual, ← transpose_nonsing_inv]

theorem unit_dual (hm : IsUnit M) : IsUnit (dual M) := by
  rwa [dual, isUnit_transpose, isUnit_nonsing_inv_iff]

theorem dual_dual (hm : IsUnit M) : dual (dual M) = M := by
  rw [dual, dual, ← transpose_nonsing_inv, transpose_transpose,
    nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hm)]

end Shunkov
