module
public import Shunkov.Coordinates

/-!
# A common basis

Eliminating the two pairing matrices puts the two subgroups in
opposite unitriangular groups. The chosen element has a lower times
upper decomposition with controlled diagonal in the lower factor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι H k : Type} [Group H] [Fintype ι] [DecidableEq ι] [Field k]
  {n : ℕ} {e : ι ≃ Fin n} {U W S : Matrix ι ι k} {ρ : H →* Equiv.Perm ι}

def changeBasis (f : H →* Matrix ι ι k) (h : IsUnit S) : H →* Matrix ι ι k where
  toFun a := S⁻¹ * f a * S
  map_one' := by
    rw [map_one, Matrix.mul_one, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)]
  map_mul' a b := by
    rw [map_mul, Matrix.mul_assoc _ S, ← Matrix.mul_assoc S,
      mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp h)]
    simp only [Matrix.mul_assoc]

theorem change_eq (f : H →* Matrix ι ι k) (h : IsUnit S) (a : H) :
    S * changeBasis f h a = f a * S := by
  change S * (S⁻¹ * f a * S) = _
  rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp h)]

theorem change_inj {f : H →* Matrix ι ι k} (h : IsUnit S) (hf : Function.Injective f) :
    Function.Injective (changeBasis f h) := by
  intro a b hab
  exact hf (h.mul_left_inj.mp (by rw [← change_eq f h, hab, change_eq]))

def matrices (k : Type) [Field k] (ρ : H →* Equiv.Perm ι) : H →* Matrix ι ι k where
  toFun a := move k (ρ a)
  map_one' := by rw [map_one, move_one]
  map_mul' a b := by
    ext i j
    rw [map_mul, move_right]
    rfl

theorem matrices_inj (hρ : Function.Injective ρ) : Function.Injective (matrices k ρ) := by
  intro a b he
  apply hρ
  apply Equiv.Perm.ext
  intro i
  have hh : move k (ρ a) (ρ a i) i = move k (ρ b) (ρ a i) i :=
    congrArg (fun M => M (ρ a i) i) he
  by_contra hn
  simp [move, hn] at hh

def Prepared (p : ℕ) (e : ι ≃ Fin n) (P Q : Subgroup H) (g : H)
    (f : H →* Matrix ι ι k) : Prop :=
  Function.Injective f ∧ (∀ a ∈ P, Lower e (f a)) ∧ (∀ a ∈ Q, Upper e (f a)) ∧
  (∀ a, Down e (f a) → a ∈ P) ∧
  ∃ L R : Matrix ι ι k, f g = L * R ∧ Down e L ∧ Upper e R ∧ ∀ i, (L i i)^p ≠ L i i

theorem last_clear {M : Matrix ι ι k} (j : ι) (h : ∀ i, Clear (insert i (prior e i)) M) :
    IsUnit M := by
  let i := e.symm ⟨n-1, by have := (e j).isLt; omega⟩
  have hi := h i
  have he : n ≤ (e i).val+1 := by simp [i]; omega
  rwa [through_eq, initial_all e he, clear_all_iff] at hi

theorem prepare {P Q : Subgroup H} {p : ℕ} (hp : 0 < p) (g : H)
    (hρ : Function.Injective ρ) (hU : Adapted ρ P e U) (hW : Adapted ρ Q e W)
    (h : ∀ z, let s := prior e z
              Mixed p s (insert z s) (pairing U W 1) (pairing U W (ρ g)))
    {i j : ι} (hj : (e j).val = 0) (hd : ∀ a ∉ P, Detect U (ρ a) i j) :
    ∃ f : H →* Matrix ι ι k, Prepared p e P Q g f := by
  let A := Uᵀ * W
  let B := Uᵀ * move k (ρ g) * W
  have hh (t : ι) := (mixed_iff hp).mp (h t)
  simp only [pairing, move_one, Matrix.mul_one] at hh
  have hu : IsUnit A := last_clear j (e := e) (fun t => (hh t).2.2.1)
  have hw : IsUnit W := by
    rw [isUnit_iff_isUnit_det] at hu ⊢
    rw [show A = Uᵀ * W from rfl, det_mul, IsUnit.mul_iff] at hu
    exact hu.2
  obtain ⟨R, hr, hl, h₁⟩ := elimination (e := e) (M := A) (fun t => (hh t).1)
  obtain ⟨T, ht, hm, h₂⟩ := elimination (e := e) (M := B) (fun t => (hh t).2.1)
  let L := A*R
  let M := B*T
  have hL : IsUnit L := hu.mul hr.unit
  have hS : IsUnit (W*R) := hw.mul hr.unit
  let f := changeBasis (matrices k ρ) hS
  have he (a : H) : W * R * f a = move k (ρ a) * (W * R) := change_eq _ hS a
  have hc : L = Uᵀ * (W*R) := Matrix.mul_assoc _ _ _
  have hx (a : H) : L * f a = Uᵀ * move k (ρ a) * (W*R) := by
    rw [hc, Matrix.mul_assoc, he, Matrix.mul_assoc]
  refine ⟨f, change_inj hS (matrices_inj hρ), ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨C, hC, hC'⟩ := hU.covector ha
    have hz : f a = L⁻¹ * C * L := by
      apply hL.mul_right_inj.mp
      rw [hx, hC', ← Matrix.mul_assoc L, mul_nonsing_inv_cancel_left _ _
        ((isUnit_iff_isUnit_det _).mp hL), hc, Matrix.mul_assoc]
    rw [hz]
    exact conjugate_down hC hl hL
  · intro a ha
    obtain ⟨C, hC, hC'⟩ := hW.vector ha
    have hz : f a = R⁻¹ * C * R := by
      apply hS.mul_right_inj.mp
      rw [he, ← Matrix.mul_assoc, hC', ← Matrix.mul_assoc (W*R), ← Matrix.mul_assoc (W*R) R⁻¹,
        mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hr.unit)]
    rw [hz]
    exact conjugate_up hC hr
  · intro a ha
    by_contra hn
    have he' : Uᵀ * move k (ρ a) = (L * f a * L⁻¹) * Uᵀ := by
      apply hS.mul_left_inj.mp
      rw [← hx, Matrix.mul_assoc (L * f a * L⁻¹), ← hc, nonsing_inv_mul_cancel_right _ _
        ((isUnit_iff_isUnit_det _).mp hL)]
    exact (hd a hn).not_lower hj (down_mul (down_mul hl ha) (down_inv hl hL)) he'
  refine ⟨L⁻¹ * M, T⁻¹ * R, ?_, down_mul (down_inv hl hL) hm, ht.inv.mul hr, ?_⟩
  · apply hL.mul_right_inj.mp
    rw [hx, ← Matrix.mul_assoc L, mul_nonsing_inv_cancel_left _ _
      ((isUnit_iff_isUnit_det _).mp hL), ← Matrix.mul_assoc M, show M = B*T from rfl,
      mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp ht.unit)]
    exact (Matrix.mul_assoc _ _ _).symm
  intro t
  change ((A*R)⁻¹ * (B*T)) t t ^ p ≠ ((A*R)⁻¹ * (B*T)) t t
  rw [quotient_diag hl hm hL, h₁, h₂]
  exact (hh t).2.2.2.2

end Shunkov
