module
public import Shunkov.Unitriangular
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

/-!
# An explicit factorization after one Frobenius twist

Let q be the field size, m = q - p, and a a scalar moved by Frobenius.
The diagonal with m-1 entries a and one entry a^p is similar to a
rank-one perturbation of a scalar matrix. Geometric sums factor this
perturbation into opposite unitriangular matrices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov
namespace Shear

open Matrix

variable {k : Type} [Field k] {m : ℕ} (a : k)

def coeff (i : ℕ) := (1-a) * (a⁻¹)^i

def left : Matrix (Fin m) (Fin m) k :=
  Matrix.of (fun i j => if j < i then coeff a i.val * a^j.val else 0)

def right : Matrix (Fin m) (Fin m) k :=
  Matrix.of (fun i j => if i < j then 1-a else 0)

def rankOne : Matrix (Fin m) (Fin m) k :=
  Matrix.of (fun i j => a * (1 : Matrix (Fin m) (Fin m) k) i j + coeff a i.val)

theorem low : Lower (Equiv.refl (Fin m)) (1 + left a) := by
  constructor
  · intro j i hi
    have hij : i < j := hi
    simp [left, hij.not_gt, hij.ne]
  intro i
  simp [left]

theorem high : Upper (Equiv.refl (Fin m)) (1 + right a) := by
  constructor
  · intro i j hi
    have hji : j < i := hi
    simp [right, hji.not_gt, hji.ne']
  intro i
  simp [right]

theorem telescope (c : k) (t : ℕ) (ht : t ≤ m) :
    (∑ l : Fin m, if l.val < t then c * a^l.val * (1-a) else 0) = c - c * a^t := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l < t then c * a^l * (1-a) else 0) m]
  have hs : (Finset.range m).filter (· < t) = Finset.range t := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi ht
  rw [← Finset.sum_filter, hs]
  calc
    _ = ∑ l ∈ Finset.range t, (c * a^l - c * a^(l+1)) := by
      exact Finset.sum_congr rfl fun l _ => by rw [pow_succ]; ring
    _ = _ := by rw [Finset.sum_range_sub' (fun l => c * a^l), pow_zero, mul_one]

theorem cross (i j : Fin m) :
    (left a * right a : Matrix (Fin m) (Fin m) k) i j =
      coeff a i.val - coeff a i.val * a^(min i.val j.val) := by
  rw [Matrix.mul_apply, ← telescope a _ _ (show min i.val j.val ≤ m from
    (min_le_left _ _).trans i.isLt.le)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [left, right, of_apply, lt_min_iff, Fin.lt_def]
  split_ifs <;> simp_all

variable {a}

theorem coeff_mul (ha : a ≠ 0) (i : ℕ) : coeff a i * a^i = 1-a := by
  rw [coeff, mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, mul_one]

theorem factor (ha : a ≠ 0) :
    (1 + left a) * (1 + right a) = rankOne (m := m) a := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, cross]
  simp only [left, right, rankOne, of_apply]
  rcases lt_trichotomy i j with hi | hi | hi
  · rw [Matrix.one_apply_ne hi.ne, ite_eq_right hi.not_gt, ite_eq_left hi,
      min_eq_left (show i.val ≤ j.val from hi.le), coeff_mul ha]
    ring
  · subst j
    simp only [Matrix.one_apply_eq, lt_self_iff_false, ite_false, min_self, coeff_mul ha]
    ring
  rw [Matrix.one_apply_ne hi.ne', ite_eq_left hi, ite_eq_right hi.not_gt,
    min_eq_right (show j.val ≤ i.val from hi.le)]
  ring

theorem coeff_sum [Fintype k] {p : ℕ} (h : m + p = Fintype.card k) (ha : a ≠ 0) :
    ∑ i : Fin m, coeff a i.val = a^p - a := by
  have he : a * (a⁻¹)^m = a^p := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ ha), ← pow_add, Nat.add_comm,
      h, FiniteField.pow_card]
  rw [Fin.sum_univ_eq_sum_range (coeff a)]
  calc
    _ = ∑ j ∈ Finset.range m, (a * (a⁻¹)^(j+1) - a * (a⁻¹)^j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff, pow_succ', ← mul_assoc, mul_inv_cancel₀ ha, sub_mul, one_mul]
    _ = _ := by
      rw [Finset.sum_range_sub (fun l => a * (a⁻¹)^l), he, pow_zero, mul_one]



variable (l : Fin m) (a : k)

/-- All columns except l span the sum-zero hyperplane. -/
def eigen : Matrix (Fin m) (Fin m) k :=
  Matrix.of (fun i j => if j = l then coeff a i.val else
    (1 : Matrix (Fin m) (Fin m) k) i j - (1 : Matrix (Fin m) (Fin m) k) i l)

theorem column_sum (j : Fin m) :
    ∑ i, eigen l a i j = if j = l then ∑ i : Fin m, coeff a i.val else 0 := by
  by_cases hj : j = l
  · simp [eigen, hj]
  simp [eigen, hj, Finset.sum_sub_distrib, Matrix.one_apply]

theorem total (x : Fin m → k) :
    ∑ i, (eigen l a *ᵥ x) i = (∑ i : Fin m, coeff a i.val) * x l := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, column_sum]

theorem row (x : Fin m → k) {i : Fin m} (hi : i ≠ l) :
    (eigen l a *ᵥ x) i = coeff a i.val * x l + x i := by
  have he (j : Fin m) : eigen l a i j * x j =
      (if j = l then coeff a i.val * x j else 0) + (if i = j then x j else 0) := by
    by_cases hj : j = l <;> simp [eigen, hj, hi, Matrix.one_apply]
  simp [mulVec, dotProduct, he, Finset.sum_add_distrib]

variable {a}

theorem eigen_unit (h : (∑ i : Fin m, coeff a i.val) ≠ 0) : IsUnit (eigen l a) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  have hl : x l = y l := mul_left_cancel₀ h (by rw [← total, ← total, he])
  ext i
  by_cases hi : i = l
  · exact hi.symm ▸ hl
  have hh := congrFun he i
  rwa [row l a x hi, row l a y hi, hl, add_right_inj] at hh

def spectrum (p : ℕ) (a : k) : Matrix (Fin m) (Fin m) k :=
  diagonal (fun i => if i = l then a^p else a)

theorem diagonalize {p : ℕ} (h : (∑ i : Fin m, coeff a i.val) = a^p - a) :
    rankOne a * eigen l a = eigen l a * spectrum l p a := by
  ext i j
  have he : (rankOne a * eigen l a : Matrix (Fin m) (Fin m) k) i j =
      a * eigen l a i j + coeff a i.val * (∑ t, eigen l a t j) := by
    simp [Matrix.mul_apply, rankOne, add_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Matrix.one_apply]
  rw [he, column_sum, h, spectrum, mul_diagonal]
  by_cases hj : j = l
  · rw [ite_eq_left hj, ite_eq_left hj, eigen, of_apply, ite_eq_left hj]
    ring
  rw [ite_eq_right hj, ite_eq_right hj, mul_zero, add_zero, mul_comm]

theorem conjugate [Fintype k] {p : ℕ} (hp : 0 < p) (h : m + p = Fintype.card k)
    (ha : a^p ≠ a) :
    IsUnit (eigen l a) ∧ eigen l a * spectrum l p a * (eigen l a)⁻¹ =
      (1 + left a) * (1 + right a) := by
  have hn : a ≠ 0 := fun h => ha (by rw [h, zero_pow hp.ne'])
  have ht := coeff_sum h hn
  have hu := eigen_unit l (ht.symm ▸ sub_ne_zero.mpr ha)
  exact ⟨hu, by rw [← diagonalize l ht, factor hn, mul_nonsing_inv_cancel_right _ _
    ((isUnit_iff_isUnit_det _).mp hu)]⟩

end Shear
end Shunkov
