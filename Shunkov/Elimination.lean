module
public import Shunkov.Unitriangular
public import Shunkov.Pivots
public import Shunkov.Ordering

/-!
# Elimination with a specified order

For each column, solve only against the earlier columns. Cramer's rule
identifies the resulting diagonal with consecutive ratios of minors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι k : Type} [Field k] {n : ℕ}

variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι k} {e : ι ≃ Fin n}

theorem elimination (h : ∀ i, Clear (prior e i) M) :
    ∃ R : Matrix ι ι k, Upper e R ∧ Down e (M * R) ∧
      ∀ i, (M * R) i i = pivot (prior e i) (insert i (prior e i)) M := by
  have hex (i : ι) : ∃ x, trim (prior e i) M *ᵥ x = M.col i :=
    mulVec_surjective_iff_isUnit.mpr (trim_unit (h i)) (M.col i)
  choose x hx using hex
  let R : Matrix ι ι k := Matrix.of (fun j i =>
    (1 : Matrix ι ι k) j i - (mask (prior e i) *ᵥ x i) j)
  have he (i : ι) : (M*R).col i = mask (prior e i)ᶜ *ᵥ x i := by
    have hh := hx i
    rw [trim, add_mulVec, ← mulVec_mulVec] at hh
    change M *ᵥ ((1 : Matrix ι ι k).col i - mask (prior e i) *ᵥ x i) = _
    rw [mulVec_sub, show M *ᵥ (1 : Matrix ι ι k).col i = M.col i by
      change (M * 1).col i = _
      rw [Matrix.mul_one], ← hh, add_sub_cancel_left]
  refine ⟨R, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j i hi
    unfold R
    rw [of_apply, Matrix.one_apply_ne (ne_of_apply_ne e hi.ne'),
      mask_apply, ite_eq_right (mem_prior.not.mpr hi.not_gt), sub_zero]
  · intro i
    simp [R, mask_apply, mem_prior]
  · intro i j hj
    change (M*R).col i j = 0
    rw [he, mask_apply, ite_eq_right (fun h => h (mem_prior.mpr hj))]
  intro i
  change (M*R).col i i = _
  rw [he, mask_apply, ite_eq_left (show i ∈ (prior e i)ᶜ from mem_prior.not.mpr (lt_irrefl _)),
    pivot, minor_insert (hx i), mul_div_cancel_left₀ _ (minor_ne.mpr (h i))]

theorem quotient_diag {A B : Matrix ι ι k} (ha : Down e A) (hb : Down e B)
    (hu : IsUnit A) (i : ι) :
    (A⁻¹ * B) i i = B i i / A i i := by
  have hi := down_inv ha hu
  have he := down_diag hi ha i
  rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.one_apply_eq] at he
  rw [down_diag hi hb, mul_comm, div_eq_mul_inv, ← inv_eq_of_mul_eq_one_left he.symm]

end Shunkov
