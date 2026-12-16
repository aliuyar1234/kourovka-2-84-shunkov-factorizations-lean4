module
public import Shunkov.Pairings

/-!
# Repeated blocks

In all but one active copy we will see the entire block. On the
remaining copy we arrange that the pairing is a nonzero scalar matrix.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {H I k : Type} [Field k]

def block (i j : I) (M : Matrix (H × I) (H × I) k) : Matrix H H k :=
  Matrix.of (fun x y => M (x,i) (y,j))

def stacked (I : Type) [DecidableEq I] (A : Matrix H H k) :
    Matrix (H × I) (H × I) k :=
  Matrix.of (fun x y => if x.2 = y.2 then A x.1 y.1 else 0)

variable [DecidableEq I] (A B : Matrix H H k) (M : Matrix (H × I) (H × I) k) (i j : I)

theorem block_stacked : block i j (stacked I A) = if i = j then A else 0 := by
  ext x y
  by_cases h : i = j <;> simp [block, stacked, h]

theorem stacked_transpose : (stacked I A)ᵀ = stacked I Aᵀ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [stacked, of_apply, transpose_apply, eq_comm (a := j)]

theorem stacked_one [DecidableEq H] : stacked I (1 : Matrix H H k) = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases h : i = j <;> simp [stacked, Matrix.one_apply, h]

variable [Fintype H] [Fintype I]

theorem block_left : block i j (stacked I A * M) = A * block i j M := by
  ext x y
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, stacked]

theorem block_right : block i j (M * stacked I B) = block i j M * B := by
  ext x y
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, stacked]

theorem stacked_mul : stacked I (A * B) = stacked I A * stacked I B := by
  ext ⟨x, i⟩ ⟨y, j⟩
  change block i j (stacked I (A * B)) x y = block i j (stacked I A * stacked I B) x y
  rw [block_left, block_stacked, block_stacked]
  split <;> simp

variable [DecidableEq H] {A B M}

theorem stacked_inv (h : IsUnit A) : (stacked I A)⁻¹ = stacked I A⁻¹ :=
  inv_eq_right_inv (by rw [← stacked_mul, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp h), stacked_one])

theorem dual_stacked (h : IsUnit A) : dual (stacked I A) = stacked I (dual A) := by
  rw [dual, stacked_inv h, stacked_transpose]
  rfl

theorem stacked_unit (h : IsUnit A) : IsUnit (stacked I A) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse
    (B := stacked I A⁻¹) (by rw [← stacked_mul, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp h), stacked_one]))

variable {s : Set (H × I)} {d : I} {J : Set I}

/-- Exactly the active copies other than d are full copies. -/
def Cut (s : Set (H × I)) (d : I) (J : Set I) : Prop :=
  d ∈ J ∧ ∀ x i, ((x,i) ∈ s → i ∈ J) ∧ (i ∈ J → i ≠ d → (x,i) ∈ s)

omit [DecidableEq H] [DecidableEq I] in
theorem block_eval {v : H × I → k} (hv : Off sᶜ v) (hs : Cut s d J)
    (hz : ∀ j ∈ J, i ≠ j → block i j M = 0) (x : H) :
    (M *ᵥ v) (x,i) = (block i i M *ᵥ fun y => v (y,i)) x := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    by_cases hj' : j ∈ J
    · have h : M (x,i) (y,j) = 0 := congrArg (fun N => N x y) (hz j hj' (Ne.symm hj))
      rw [h, zero_mul]
    rw [hv _ (fun h => hj' ((hs.2 y j).1 h)), mul_zero]
  · simp

theorem clear_blocks {c : k} (hs : Cut s d J) (hc : c ≠ 0) (hd : block d d M = c • 1)
    (hu : ∀ i ∈ J, i ≠ d → IsUnit (block i i M))
    (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → block i j M = 0) : Clear s M := by
  rw [clear_iff]
  intro v hv he
  ext ⟨x, i⟩
  by_cases hx : (x,i) ∈ s
  · have hi := (hs.2 x i).1 hx
    have hh := block_eval i hv hs (hz i hi)
    by_cases hid : i = d
    · subst i
      have ht := he (x,d) hx
      rw [hh, hd, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left hc
    have h : (fun y => v (y,i)) = 0 := by
      apply mulVec_injective_iff_isUnit.mpr (hu i hi hid)
      rw [mulVec_zero]
      exact funext fun y => (hh y).symm.trans (he (y,i) ((hs.2 y i).2 hi hid))
    exact congrFun h x
  exact hv _ hx

end Shunkov
