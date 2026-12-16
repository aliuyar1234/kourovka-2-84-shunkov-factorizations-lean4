module
public import Shunkov.Inflation

/-!
# Ordering by the original position, then by the copy
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι k : Type} [Field k] {n m : ℕ}

def refineOrder (e : ι ≃ Fin n) (m : ℕ) : Fin m × ι ≃ Fin (n*m) :=
  (Equiv.prodCongr (Equiv.refl _) e).trans (order (Equiv.refl _))

variable {e : ι ≃ Fin n} {M : Matrix (Fin m × ι) (Fin m × ι) k}

theorem between_lt {i j : ι} (h : e i < e j) (x y : Fin m) :
    refineOrder e m (x,i) < refineOrder e m (y,j) :=
  order_lt (Equiv.refl _) x y h

theorem within_lt {i : ι} {x y : Fin m} :
    refineOrder e m (x,i) < refineOrder e m (y,i) ↔ x < y := by
  change x.val + m*(e i).val < y.val + m*(e i).val ↔ x.val < y.val
  exact Nat.add_lt_add_iff_right

theorem blocks_upper (he : ∀ i j, e j < e i → block i j M = 0)
    (hd : ∀ i, Upper (Equiv.refl _) (block i i M)) : Upper (refineOrder e m) M := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    change block i j M x y = 0
    rcases lt_trichotomy (e i) (e j) with hi | hi | hi
    · exact ((between_lt hi x y).not_gt h).elim
    · have hji := e.injective hi
      subst j
      exact (hd i).1 (within_lt.mp h)
    rw [he i j hi]
    rfl
  rintro ⟨x,i⟩
  exact (hd i).2 x

theorem blocks_lower (he : ∀ i j, e i < e j → block i j M = 0)
    (hd : ∀ i, Lower (Equiv.refl _) (block i i M)) : Lower (refineOrder e m) M := by
  have hh : Upper (refineOrder e m) Mᵀ := by
    refine blocks_upper ?_ (fun i => (hd i).transposed)
    intro i j h
    change (block j i M)ᵀ = 0
    rw [he j i h, transpose_zero]
  exact ⟨hh.1, hh.2⟩

variable [DecidableEq ι] [Fintype ι] {S : ι → Matrix (Fin m) (Fin m) k}
  {A : Matrix ι ι k} (τ : Fin m → k →+* k)

theorem pack_lower (hs : ∀ i, IsUnit (S i)) (h : Lower e A) :
    Lower (refineOrder e m) (pack S τ A) := by
  apply blocks_lower
  · intro i j hij
    exact pack_zero i j τ hs (down_zero h.1 hij)
  intro i
  rw [pack_one i τ hs (h.2 i)]
  exact lower_one

theorem pack_upper (hs : ∀ i, IsUnit (S i)) (h : Upper e A) :
    Upper (refineOrder e m) (pack S τ A) := by
  apply blocks_upper
  · intro i j hij
    exact pack_zero i j τ hs (h.1 hij)
  intro i
  rw [pack_one i τ hs (h.2 i)]
  exact upper_one

theorem pack_reflect (hs : ∀ i, IsUnit (S i)) (l : Fin m)
    (h : Down (refineOrder e m) (pack S τ A)) : Down e A := by
  intro j i hij
  have hz : block i j (pack S τ A) = 0 :=
    Matrix.ext fun x y => down_zero h (between_lt hij x y)
  have he := pack_restore i j τ hs hz
  rw [inflate_block] at he
  have hh := congrArg (fun N => N l l) he
  simp only [diagonal_apply_eq, Matrix.zero_apply] at hh
  exact (τ l).injective (hh.trans (map_zero _).symm)

omit [Fintype ι] in
theorem blocks_strict {T : ι → Matrix (Fin m) (Fin m) k}
    (h : ∀ i, Upper (Equiv.refl _) (T i)) : Upper (refineOrder e m) (blocks T) := by
  apply blocks_upper
  · intro i j hij
    rw [blocks_apply, ite_eq_right (ne_of_apply_ne e hij.ne')]
  intro i
  rw [blocks_apply, ite_eq_left rfl]
  exact h i

theorem pack_split (hs : ∀ i, IsUnit (S i)) (ha : Down e A)
    {L R : ι → Matrix (Fin m) (Fin m) k}
    (hl : ∀ i, Lower (Equiv.refl _) (L i))
    (hr : ∀ i, Upper (Equiv.refl _) (R i))
    (he : ∀ i, S i * diagonal (fun x => τ x (A i i)) * (S i)⁻¹ = L i * R i) :
    ∃ B C, pack S τ A = B*C ∧ Lower (refineOrder e m) B ∧ Upper (refineOrder e m) C := by
  have hu : ∀ i, IsUnit (R i) := fun i => (hr i).unit
  refine ⟨pack S τ A * (blocks R)⁻¹, blocks R, ?_, ?_, blocks_strict hr⟩
  · exact (nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).mp (blocks_unit _ hu))).symm
  rw [blocks_inv _ hu]
  apply blocks_lower
  · intro i j hij
    rw [blocks_right, pack_zero i j τ hs (down_zero ha hij), Matrix.zero_mul]
  intro i
  rw [blocks_right, pack_block i i τ hs, he i,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp (hu i))]
  exact hl i

end Shunkov
