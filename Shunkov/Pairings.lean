module
public import Shunkov.Actions
public import Shunkov.Pivots

/-!
# Pairing tests

A test for the complementary set in the two dual bases yields a
test for the original set. Invertibility is imposed at the same
time as the complementary test, before taking inverse transposes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι H k : Type} [Group H] [Field k] [Fintype ι] [DecidableEq ι]
  {ρ : H →* Equiv.Perm ι} {P Q : Subgroup H}

def pairing (U W : Matrix ι ι k) (σ : Equiv.Perm ι) : Matrix ι ι k :=
  Uᵀ * move k σ * W

namespace Pair

def test (a : Pair k ρ P Q) (A B : Matrix ι ι k) (σ : Equiv.Perm ι) : Matrix ι ι k :=
  pairing (a.left * A) (a.right * B) σ

variable (a b : Pair k ρ P Q) (A B : Matrix ι ι k) (σ : Equiv.Perm ι)

theorem test_dual : dual (a.test A B σ) = a.opp.test (dual A) (dual B) σ := by
  simp only [test, pairing, dual_mul, dual_transpose, dual_move, opp]

omit [DecidableEq ι] [Fintype ι] in
theorem left_path : MatrixPath 1 (fun t => (lines.line a b t).left) :=
  fun i j => Path.linear (a.left i j) (b.left i j)

omit [DecidableEq ι] [Fintype ι] in
theorem right_path : MatrixPath 1 (fun t => (lines.line a b t).right) :=
  fun i j => Path.linear (a.right i j) (b.right i j)

theorem test_path : MatrixPath 2 (fun t => (lines.line a b t).test A B σ) :=
  (((a.left_path b).mul (.const A)).transpose.mul (.const (move k σ))).mul
    ((a.right_path b).mul (.const B))

variable {A B σ} {s : Set ι}

theorem feasible (h : ∃ a : Pair k ρ P Q, Clear s (a.test A B σ)) :
    Viable lines (Fintype.card ι * 2)
      (fun a : Pair k ρ P Q => Clear s (a.test A B σ)) :=
  viable_clear h (fun a b => test_path a b A B σ)

variable {p : ℕ} {t : Set ι}

theorem mixed (h : ∃ a : Pair k ρ P Q, Mixed p s t (a.test A B 1) (a.test A B σ)) :
    Viable lines (cost p (Fintype.card ι * 2))
      (fun a : Pair k ρ P Q => Mixed p s t (a.test A B 1) (a.test A B σ)) :=
  viable_mixed h (fun a b => test_path a b A B 1) (fun a b => test_path a b A B σ)

theorem by_complement [Fintype k] (hA : IsUnit A) (hB : IsUnit B)
    (hc : let d := Fintype.card ι * 2
          cost p d + (d+d) < Fintype.card k)
    (h : ∃ a : Pair k ρ P Q, Mixed p tᶜ sᶜ
      (a.test (dual A) (dual B) 1) (a.test (dual A) (dual B) σ)) :
    ∃ a : Pair k ρ P Q, Mixed p s t (a.test A B 1) (a.test A B σ) := by
  have hall (τ : Equiv.Perm ι) :
      ∃ a : Pair k ρ P Q, Clear Set.univ (a.test (dual A) (dual B) τ) := by
    refine ⟨identity, clear_all_iff.mpr ?_⟩
    simp only [test, pairing, identity, Matrix.one_mul]
    exact (((isUnit_transpose _).mpr (unit_dual hA)).mul (move_unit τ)).mul (unit_dual hB)
  have both := (feasible (hall 1)).conj (feasible (hall σ))
    ((Nat.le_add_left _ _).trans_lt hc)
  obtain ⟨a, h₁, h₂, h₃⟩ := ((mixed h).conj both hc).witness
  have hh := h₁.opposite (clear_all_iff.mp h₂) (clear_all_iff.mp h₃)
  rw [compl_compl, compl_compl, test_dual, test_dual, dual_dual hA, dual_dual hB] at hh
  exact ⟨a.opp, hh⟩

end Pair

end Shunkov
