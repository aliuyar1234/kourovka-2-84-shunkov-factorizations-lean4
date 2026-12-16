module
public import Shunkov.Minors
public import Shunkov.Generic

/-!
# Keeping consecutive pivot ratios outside the prime field

The test is homogeneous. Passing to complementary minors interchanges
its two inputs and scales them by a common nonzero factor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix Polynomial

variable {ι k : Type} [Field k] {p : ℕ}

def DistinctPower (p : ℕ) (x y : k) : Prop := x ^ p * y - y ^ p * x ≠ 0

theorem distinctPower_iff {x y : k} (hp : 0 < p) :
    DistinctPower p x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ (x/y)^p ≠ x/y := by
  by_cases hy : y = 0
  · simp [DistinctPower, hy, zero_pow hp.ne']
  by_cases hx : x = 0
  · simp [DistinctPower, hx, zero_pow hp.ne']
  rw [DistinctPower, sub_ne_zero, div_pow, and_iff_right hx, and_iff_right hy]
  simp only [ne_eq]
  rw [div_eq_div_iff (pow_ne_zero _ hy) hy,
    mul_comm x]

theorem DistinctPower.swap {x y : k} (h : DistinctPower p x y) :
    DistinctPower p y x := sub_ne_zero.mpr (sub_ne_zero.mp h).symm

theorem DistinctPower.scale {x y d : k} (h : DistinctPower p x y) (hd : d ≠ 0) :
    DistinctPower p (x / d) (y / d) := by
  rw [DistinctPower, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, ← sub_div]
  exact div_ne_zero h (mul_ne_zero (pow_ne_zero _ hd) hd)

variable [Fintype ι] [DecidableEq ι] {s t : Set ι} {A B : Matrix ι ι k}

def pivot (s t : Set ι) (M : Matrix ι ι k) : k := minor t M / minor s M

def Mixed (p : ℕ) (s t : Set ι) (A B : Matrix ι ι k) : Prop :=
  DistinctPower p (minor t B * minor s A) (minor s B * minor t A)

theorem mixed_iff (hp : 0 < p) : Mixed p s t A B ↔
    Clear s A ∧ Clear s B ∧ Clear t A ∧ Clear t B ∧
    (pivot s t B / pivot s t A)^p ≠ pivot s t B / pivot s t A := by
  rw [Mixed, distinctPower_iff hp, mul_ne_zero_iff, mul_ne_zero_iff, minor_ne, minor_ne,
    minor_ne, minor_ne, pivot, pivot, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  tauto

theorem Mixed.opposite (hm : Mixed p s t A B) (ha : IsUnit A) (hb : IsUnit B) :
    Mixed p tᶜ sᶜ (dual A) (dual B) := by
  rw [Mixed, minor_dual _ hb, minor_dual _ ha, minor_dual _ hb, minor_dual _ ha,
    compl_compl, compl_compl, div_mul_div_comm, div_mul_div_comm]
  exact DistinctPower.scale (DistinctPower.swap hm)
    (mul_ne_zero ((isUnit_iff_isUnit_det _).mp hb).ne_zero
      ((isUnit_iff_isUnit_det _).mp ha).ne_zero)

theorem mixed_isolated {i : ι} (hp : 0 < p) (ha : Clear s A) (hb : Clear s B)
    (h₁ : ∀ j ∈ s, A j i = 0) (h₂ : ∀ j ∈ s, B j i = 0)
    (hai : A i i = 1) (hbi : (B i i)^p ≠ B i i) :
    Mixed p s (insert i s) A B := by
  have hn : B i i ≠ 0 := by
    intro he
    exact hbi (by rw [he, zero_pow hp.ne'])
  rw [mixed_iff hp]
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · rw [← minor_ne, minor_isolated h₁, hai, mul_one]
    exact minor_ne.mpr ha
  · rw [← minor_ne, minor_isolated h₂]
    exact mul_ne_zero (minor_ne.mpr hb) hn
  rw [pivot, pivot, minor_isolated h₁, minor_isolated h₂, hai,
    mul_div_cancel_left₀ _ (minor_ne.mpr ha), mul_div_cancel_left₀ _ (minor_ne.mpr hb), div_one]
  exact hbi

theorem Path.pow {n : ℕ} {f : k → k} (h : Path n f) (p : ℕ) :
    Path (p*n) (fun x => f x ^ p) := by
  obtain ⟨P, hp, he⟩ := h
  exact ⟨P^p, by rw [natDegree_pow]; exact Nat.mul_le_mul_left p hp, fun t => by
    rw [eval_pow, he]⟩

theorem MatrixPath.minor_path {n : ℕ} {M : k → Matrix ι ι k}
    (h : MatrixPath n M) (s : Set ι) :
    Path (Fintype.card ι * n) (fun t => minor s (M t)) := by
  simp only [minor_eq]
  exact (h.windowed s).det

def cost (p d : ℕ) := p * (d+d) + (d+d)

theorem viable_mixed {D : Type} {L : Lines k D} {M N : D → Matrix ι ι k}
    (h : ∃ a, Mixed p s t (M a) (N a))
    (hM : ∀ a b, MatrixPath 2 (fun x => M (L.line a b x)))
    (hN : ∀ a b, MatrixPath 2 (fun x => N (L.line a b x))) :
    Viable L (cost p (Fintype.card ι * 2)) (fun a => Mixed p s t (M a) (N a)) := by
  refine ⟨h, fun a b => ?_⟩
  have hx := ((hN a b).minor_path t).mul ((hM a b).minor_path s)
  have hy := ((hN a b).minor_path s).mul ((hM a b).minor_path t)
  obtain ⟨f, hf, he⟩ := ((hx.pow p).mul hy).sub ((hy.pow p).mul hx)
  exact ⟨f,hf,fun x => by rw [he]; rfl⟩

end Shunkov
