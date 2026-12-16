module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.PGroup

/-!
# Opposite unitriangular groups over a field of characteristic p
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι k : Type} [Field k] {n : ℕ}

abbrev Up (e : ι ≃ Fin n) (A : Matrix ι ι k) : Prop := A.BlockTriangular e

abbrev Down (e : ι ≃ Fin n) (A : Matrix ι ι k) : Prop := Up e Aᵀ

def Upper (e : ι ≃ Fin n) (A : Matrix ι ι k) : Prop := Up e A ∧ ∀ i, A i i = 1

def Lower (e : ι ≃ Fin n) (A : Matrix ι ι k) : Prop := Down e A ∧ ∀ i, A i i = 1

variable {e : ι ≃ Fin n} {A B : Matrix ι ι k}

theorem Lower.transposed (h : Lower e A) : Upper e Aᵀ := ⟨h.1, h.2⟩

theorem Upper.transposed (h : Upper e A) : Lower e Aᵀ :=
  ⟨by rw [Down, transpose_transpose]; exact h.1, h.2⟩

theorem down_zero (h : Down e A) {i j : ι} (hi : e i < e j) : A i j = 0 := h hi

variable [Fintype ι]

theorem down_mul (h : Down e A) (h' : Down e B) : Down e (A*B) := by
  rw [Down, transpose_mul]
  exact h'.mul h

theorem up_diag (h : Up e A) (h' : Up e B) (i : ι) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne (e.injective.ne hj) with he | he
    · rw [h he, zero_mul]
    rw [h' he, mul_zero]
  · simp

theorem down_diag (h : Down e A) (h' : Down e B) (i : ι) :
    (A*B) i i = A i i * B i i := by
  rw [← transpose_apply (M := A*B), transpose_mul, up_diag h' h, transpose_apply,
    transpose_apply, mul_comm]

theorem Upper.mul (h : Upper e A) (h' : Upper e B) : Upper e (A*B) :=
  ⟨h.1.mul h'.1, fun i => by rw [up_diag h.1 h'.1, h.2, h'.2, one_mul]⟩

theorem Lower.mul (h : Lower e A) (h' : Lower e B) : Lower e (A*B) :=
  ⟨down_mul h.1 h'.1, fun i => by rw [down_diag h.1 h'.1, h.2, h'.2, one_mul]⟩

variable [DecidableEq ι]

theorem up_inv (h : Up e A) (hu : IsUnit A) : Up e A⁻¹ := by
  obtain ⟨_⟩ := hu.nonempty_invertible
  exact blockTriangular_inv_of_blockTriangular h

theorem down_inv (h : Down e A) (hu : IsUnit A) : Down e A⁻¹ := by
  rw [Down, transpose_nonsing_inv]
  exact up_inv h ((isUnit_transpose _).mpr hu)

theorem Upper.strict_power (h : Upper e A) (l : ℕ) {i j : ι}
    (hi : (e j).val < (e i).val + l) : ((A-1)^l) i j = 0 := by
  induction l generalizing i j with
  | zero =>
    have hn : i ≠ j := by rintro rfl; omega
    rw [pow_zero, Matrix.one_apply_ne hn]
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : (e t).val < (e i).val + l
    · rw [ih ht, zero_mul]
    have hj : e j ≤ e t := Fin.le_def.mpr (by omega)
    rw [Matrix.sub_apply]
    rcases hj.eq_or_lt with he | he
    · rw [e.injective he, h.2, Matrix.one_apply_eq, sub_self, mul_zero]
    rw [h.1 he, Matrix.one_apply_ne (ne_of_apply_ne e he.ne'), sub_zero, mul_zero]

theorem Upper.unit (h : Upper e A) : IsUnit A := by
  have hn : IsNilpotent (A - 1) := ⟨n, Matrix.ext fun i j => h.strict_power n (by omega)⟩
  simpa only [add_sub_cancel] using hn.isUnit_one_add

theorem Lower.unit (h : Lower e A) : IsUnit A :=
  (isUnit_transpose _).mp h.transposed.unit

theorem Upper.inv (h : Upper e A) : Upper e A⁻¹ := by
  have hi := up_inv h.1 h.unit
  refine ⟨hi, fun i => ?_⟩
  have hd := up_diag h.1 hi i
  rwa [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.unit), Matrix.one_apply_eq,
    h.2, one_mul, eq_comm] at hd

theorem Lower.inv (h : Lower e A) : Lower e A⁻¹ := by
  have hh := h.transposed.inv.transposed
  rwa [← transpose_nonsing_inv, transpose_transpose] at hh

omit [Fintype ι] in
theorem upper_one : Upper e (1 : Matrix ι ι k) :=
  ⟨fun _ _ h => Matrix.one_apply_ne (ne_of_apply_ne e h.ne'), fun _ => Matrix.one_apply_eq _⟩

omit [Fintype ι] in
theorem lower_one : Lower e (1 : Matrix ι ι k) :=
  ⟨by rw [Down, transpose_one]; exact upper_one.1, fun _ => Matrix.one_apply_eq _⟩

def topGroup (e : ι ≃ Fin n) (k : Type) [Field k] : Subgroup (Matrix ι ι k)ˣ where
  carrier := {u | Upper e u.val}
  one_mem' := upper_one
  mul_mem' := fun {a b} h h' => Upper.mul h h'
  inv_mem' := by
    intro a h
    change Upper e (↑a⁻¹ : Matrix ι ι k)
    rw [Matrix.coe_units_inv]
    exact Upper.inv h

def bottomGroup (e : ι ≃ Fin n) (k : Type) [Field k] : Subgroup (Matrix ι ι k)ˣ where
  carrier := {u | Lower e u.val}
  one_mem' := lower_one
  mul_mem' := fun {a b} h h' => Lower.mul h h'
  inv_mem' := by
    intro a h
    change Lower e (↑a⁻¹ : Matrix ι ι k)
    rw [Matrix.coe_units_inv]
    exact Lower.inv h

theorem opposite_groups (e : ι ≃ Fin n) (k : Type) [Field k] :
    Disjoint (bottomGroup e k) (topGroup e k) := by
  apply Subgroup.disjoint_def.mpr
  intro u h h'
  change Lower e u.val at h
  change Upper e u.val at h'
  apply Units.ext
  change u.val = 1
  ext i j
  rcases lt_trichotomy (e i) (e j) with he | he | he
  · rw [down_zero h.1 he, Matrix.one_apply_ne (ne_of_apply_ne e he.ne)]
  · rw [e.injective he, h.2, Matrix.one_apply_eq]
  rw [h'.1 he, Matrix.one_apply_ne (ne_of_apply_ne e he.ne')]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem Upper.power (h : Upper e A) : A ^ p ^ n = 1 := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact Subsingleton.elim _ _
  | inr he =>
    have hz : (A-1) ^ p ^ n = 0 := by
      have hh := Nat.lt_pow_self (n := n) (Fact.out (p := p.Prime)).one_lt
      exact Matrix.ext fun i j => h.strict_power _ (by omega)
    have hh := add_pow_char_pow_of_commute p n (Commute.one_left (A-1))
    simpa only [add_sub_cancel, one_pow, hz, add_zero] using hh

theorem upper_p (e : ι ≃ Fin n) : IsPGroup p (topGroup e k) := by
  intro a
  exact ⟨n, Subtype.ext (Units.ext (Upper.power p a.property))⟩

theorem lower_p (e : ι ≃ Fin n) : IsPGroup p (bottomGroup e k) := by
  intro a
  have h := (Lower.transposed a.property).power p
  rw [← transpose_pow, ← transpose_one (n := ι) (α := k)] at h
  exact ⟨n, Subtype.ext (Units.ext (transpose_injective h))⟩

end Shunkov
