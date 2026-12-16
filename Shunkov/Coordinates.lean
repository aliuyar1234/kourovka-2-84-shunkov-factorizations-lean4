module
public import Shunkov.Elimination
public import Shunkov.Transport

/-!
# Vector and covector coordinates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix Module Submodule

variable {ι H k : Type} [Group H] [Fintype ι] [DecidableEq ι] [Field k]
  {n : ℕ} {e : ι ≃ Fin n} {W : Matrix ι ι k} {s : Set ι} {v : ι → k}
  {P : Subgroup H} {ρ : H →* Equiv.Perm ι}

theorem column_span (hv : v ∈ span k (W.col '' s)) : ∃ x, Off sᶜ x ∧ W *ᵥ x = v := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨Pi.single i 1, fun j hj => ?_, mulVec_single_one W i⟩
    exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj hi) _
  | zero => exact ⟨0, fun _ _ => rfl, mulVec_zero _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨x+y, fun i hi => by rw [Pi.add_apply, hx i hi, hy i hi, zero_add],
      mulVec_add _ _ _⟩
  | smul a _ _ hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨a • x, fun i hi => by rw [Pi.smul_apply, hx i hi, smul_zero], mulVec_smul _ _ _⟩

theorem Adapted.vector (h : Adapted ρ P e W) {a : H} (ha : a ∈ P) :
    ∃ C : Matrix ι ι k, Upper e C ∧ move k (ρ a) * W = W * C := by
  choose x hx he using fun i => column_span (h a ha i)
  let C := Matrix.of (fun i j => (1 : Matrix ι ι k) i j + x j i)
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have hh : i ∉ initial e (e j).val := not_lt_of_ge hij.le
    change (1 : Matrix ι ι k) i j + x j i = 0
    rw [Matrix.one_apply_ne (ne_of_apply_ne e hij.ne'), hx j i hh, zero_add]
  · intro i
    change (1 : Matrix ι ι k) i i + x i i = _
    rw [Matrix.one_apply_eq, hx i i (not_lt_of_ge (Nat.le_refl _)), add_zero]
  ext i j
  change (move k (ρ a) *ᵥ W.col j) i =
    (W *ᵥ ((1 : Matrix ι ι k).col j + x j)) i
  have hh : W *ᵥ (1 : Matrix ι ι k).col j = W.col j := by
    change (W*1).col j = _
    rw [Matrix.mul_one]
  rw [move_action k ρ, mulVec_add, hh, he j, add_sub_cancel]

theorem Adapted.covector (h : Adapted ρ P e W) {a : H} (ha : a ∈ P) :
    ∃ C : Matrix ι ι k, Lower e C ∧ Wᵀ * move k (ρ a) = C * Wᵀ := by
  obtain ⟨C, hc, he⟩ := h.vector (P.inv_mem ha)
  rw [map_inv, ← transpose_move] at he
  have hh := congrArg Matrix.transpose he
  rw [transpose_mul, transpose_transpose, transpose_mul] at hh
  exact ⟨Cᵀ, hc.transposed, hh⟩

theorem Detect.not_lower {i j : ι} {σ : Equiv.Perm ι} (h : Detect W σ i j)
    (hj : (e j).val = 0) {L : Matrix ι ι k} (hl : Down e L)
    (he : Wᵀ * move k σ = L * Wᵀ) : False := by
  obtain ⟨v,hv,hn⟩ := h.moves
  apply hn
  rw [mulVec_mulVec, he, ← mulVec_mulVec, mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : j = t
  · subst t
    rw [hv, mul_zero]
  have hi : e j < e t := by
    exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) (e.injective.ne ht)
  rw [down_zero hl hi, zero_mul]

theorem conjugate_up {C R : Matrix ι ι k} (hC : Upper e C) (hR : Upper e R) :
    Upper e (R⁻¹ * C * R) := (hR.inv.mul hC).mul hR

theorem conjugate_down {C L : Matrix ι ι k} (hC : Lower e C) (hl : Down e L)
    (hu : IsUnit L) : Lower e (L⁻¹ * C * L) := by
  have hi := down_inv hl hu
  refine ⟨down_mul (down_mul hi hC.1) hl, fun i => ?_⟩
  have he := down_diag hi hl i
  rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.one_apply_eq] at he
  rw [down_diag (down_mul hi hC.1) hl, down_diag hi hC.1, hC.2, mul_one, ← he]

end Shunkov
