module
public import Shunkov.Ordering

/-!
# Detecting the first subgroup

A two-by-two minor of a column and its translate witnesses that the
annihilating hyperplane moves. A single orbit of rows already suffices
for this test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι H I k : Type} [Group H] [Field k]

def Detect (U : Matrix ι ι k) (σ : Equiv.Perm ι) (i j : ι) : Prop :=
  U i j * U i j - U (σ.symm i) j * U (σ i) j ≠ 0

variable [Fintype ι] [DecidableEq ι]

theorem Detect.moves {U : Matrix ι ι k} {σ : Equiv.Perm ι} {i j : ι}
    (h : Detect U σ i j) :
    ∃ v, (Uᵀ *ᵥ v) j = 0 ∧ (Uᵀ *ᵥ move k σ *ᵥ v) j ≠ 0 := by
  let v : ι → k := Pi.single (σ.symm i) (U i j) - Pi.single i (U (σ.symm i) j)
  have he (A : Matrix ι ι k) : (A *ᵥ v) j =
      A j (σ.symm i) * U i j - A j i * U (σ.symm i) j := by
    unfold v
    rw [mulVec_sub, Pi.sub_apply]
    simp [mulVec, dotProduct, Pi.single_apply]
  refine ⟨v, ?_, ?_⟩
  · rw [he, transpose_apply, transpose_apply, mul_comm, sub_self]
  rw [mulVec_mulVec, he, move_right, move_right, Equiv.apply_symm_apply, transpose_apply,
    transpose_apply, mul_comm (U (σ i) j)]
  exact h

theorem entry_ne {A : Matrix ι ι k} (h : IsUnit A) (j : ι) : ∃ i, A i j ≠ 0 := by
  by_contra! hz
  have he : (A⁻¹ * A) j j = 0 := by simp [Matrix.mul_apply, hz]
  rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h), Matrix.one_apply_eq] at he
  exact one_ne_zero he

variable [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I] {P Q : Subgroup H}
  {A : Matrix (H × I) (H × I) k}

theorem detect_one (h : IsUnit A) (i : I) (j : H × I) {a : H} (ha : a ∉ P) :
    ∃ b : Pair k (copies H I) P Q,
      Detect (b.left * A) (copies H I a) (1,i) j := by
  classical
  obtain ⟨z, hz⟩ := entry_ne h j
  let T : Matrix (H × I) (H × I) k :=
    Matrix.of (fun u v => if u.1 ∈ P then (if v = copies H I u.1 z then 1 else 0) else 0)
  have ht : Respects (copies H I) P T := by
    intro p hp u v
    have hh : (copies H I p u).1 = p*u.1 := rfl
    simp only [T, of_apply, hh, P.mul_mem_cancel_left hp, map_mul, Equiv.Perm.mul_apply,
      Equiv.apply_eq_iff_eq]
  refine ⟨⟨T, 1, ht, respects_one⟩, ?_⟩
  have he : (T*A) (1,i) j = A z j := by
    simp [T, Matrix.mul_apply]
  have he' : (T*A) (copies H I a (1,i)) j = 0 := by
    change (T*A) (a*1,i) j = _
    simp [T, Matrix.mul_apply, ha]
  change Detect (T*A) _ _ _
  rw [Detect, he, he', mul_zero, sub_zero]
  exact mul_ne_zero hz hz

theorem detect_viable (h : IsUnit A) (i : I) (j : H × I) (a : H) :
    Viable Pair.lines 2 (fun b : Pair k (copies H I) P Q =>
      a ∉ P → Detect (b.left * A) (copies H I a) (1,i) j) := by
  by_cases ha : a ∈ P
  · exact ⟨⟨Pair.identity, fun h' => (h' ha).elim⟩,
      fun _ _ => ⟨1, by simp, fun t => by simp [ha]⟩⟩
  obtain ⟨b, hb⟩ := detect_one (Q := Q) h i j ha
  refine ⟨⟨b, fun _ => hb⟩, fun x y => ?_⟩
  have hm := (x.left_path y).mul (MatrixPath.const A)
  obtain ⟨p, hp, he⟩ := ((hm (1,i) j).mul (hm (1,i) j)).sub
    ((hm ((copies H I a).symm (1,i)) j).mul (hm (copies H I a (1,i)) j))
  exact ⟨p, hp, fun t => by rw [he]; simp only [ha, not_false_eq_true,
    true_implies, Detect]⟩

end Shunkov
