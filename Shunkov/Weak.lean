module
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Tactic.Group

/-!
# The finite problem before controlling conjugates
-/

@[expose] public section
set_option autoImplicit false

namespace Shunkov

variable {G : Type} [Group G]

/-- The factorization requirement for a single element. -/
def Covered (P Q : Subgroup G) (g : G) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, x * y = g

/-- The conclusion required of the finite linear algebra construction. -/
def Weak (p : ℕ) (P Q : Subgroup G) (g : G) : Prop :=
  ∃ (L : Type) (_ : Group L) (_ : Finite L) (e : G →* L), Function.Injective e ∧
    ∃ X Y : Subgroup L, IsPGroup p X ∧ IsPGroup p Y ∧ Disjoint X Y ∧
      X.comap e = P ∧ Q.map e ≤ Y ∧ Covered X Y (e g)

variable {D : Type} [Group D]

/-- Every conjugate of the second subgroup meets the first trivially. -/
def Apart (P Q : Subgroup D) : Prop :=
  ∀ ⦃g a b : D⦄, a ∈ P → b ∈ Q → a = g * b * g⁻¹ → a = 1

theorem Apart.symm {P Q : Subgroup D} (h : Apart P Q) : Apart Q P := by
  intro g a b ha hb he
  have hb1 := h (g := g⁻¹) hb ha (by rw [he]; group)
  simp [he, hb1]

end Shunkov
