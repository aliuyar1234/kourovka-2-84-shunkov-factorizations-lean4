module
public import Mathlib.GroupTheory.PGroup

/-!
# Coordinating regular actions

A free action of a finite group extends to a free action of a prescribed
finite overgroup as soon as the number of copies has the right divisibility.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {T G L : Type} [Group T] [Group G] [Group L]

def byCard {A B : Type} [Finite A] [Finite B] (h : Nat.card A = Nat.card B) : A ≃ B :=
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

/-- Coordinates with the subgroup acting on the first variable from the left. -/
def regular {f : T →* G} (hf : Function.Injective f) : T × (G ⧸ f.range) ≃ G :=
  Equiv.ofBijective (fun p => f p.1 * (Quotient.out p.2)⁻¹) (by
    constructor
    · rintro ⟨a, i⟩ ⟨b, j⟩ he
      change f a * (Quotient.out i)⁻¹ = f b * (Quotient.out j)⁻¹ at he
      have h (x : T) (k : G ⧸ f.range) :
          (↑((f x * (Quotient.out k)⁻¹)⁻¹) : G ⧸ f.range) = k := by
        rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _
          (f.range.inv_mem (show f x ∈ f.range from ⟨x, rfl⟩)), QuotientGroup.out_eq']
      have hij : i = j := by rw [← h a i, he, h]
      subst j
      exact Prod.ext (hf (mul_right_cancel he)) rfl
    · intro g
      let i : G ⧸ f.range := ↑(g⁻¹)
      have hi : (↑(g⁻¹) : G ⧸ f.range) = ↑(Quotient.out i) :=
        (QuotientGroup.out_eq' i).symm
      obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hi
      rw [inv_inv] at ha
      exact ⟨(a, i), by change f a * _ = g; rw [ha, mul_inv_cancel_right]⟩)

theorem regular_mul {f : T →* G} (hf : Function.Injective f) (x y : T)
    (i : G ⧸ f.range) :
    regular hf (x * y, i) = f x * regular hf (y, i) := by
  change f (x * y) * _ = _ * (f y * _)
  rw [map_mul, mul_assoc]

variable {A B : Type}

def copies (G A : Type) [Group G] : G →* Equiv.Perm (G × A) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl A)
  map_one' := by
    apply Equiv.Perm.ext
    rintro ⟨a, i⟩
    exact Prod.ext (one_mul a) rfl
  map_mul' g h := by
    apply Equiv.Perm.ext
    rintro ⟨a, i⟩
    exact Prod.ext (mul_assoc g h a) rfl

theorem copies_inj [Nonempty A] : Function.Injective (copies G A) := by
  intro x y he
  let i := Classical.arbitrary A
  have h : x * 1 = y * 1 := congrArg (fun z => (z (1, i)).1) he
  exact mul_right_cancel h

/-- Extend translation by T on the same permutation set. -/
theorem induceCopies (f : T →* G) (hf : Function.Injective f) [Nonempty A]
    (e : (G ⧸ f.range) × A ≃ B) :
    ∃ j : G →* Equiv.Perm (T × B), Function.Injective j ∧
      ∀ t, j (f t) = copies T B t := by
  let b := ((Equiv.prodCongr (regular hf).symm (Equiv.refl A)).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr (Equiv.refl T) e)
  have he (t : T) (i : G ⧸ f.range) (a : A) :
      b (regular hf (t, i), a) = (t, e (i, a)) := by
    simp [b]
  refine ⟨b.permCongrHom.toMonoidHom.comp (copies G A),
    b.permCongrHom.injective.comp copies_inj, ?_⟩
  intro t
  apply Equiv.Perm.ext
  intro y
  obtain ⟨⟨g, a⟩, rfl⟩ := b.surjective y
  obtain ⟨⟨u, i⟩, rfl⟩ := (regular hf).surjective g
  change b (copies G A (f t) (b.symm (b (regular hf (u, i), a)))) =
    copies T B t (b (regular hf (u, i), a))
  rw [b.symm_apply_apply]
  change b (f t * regular hf (u, i), a) = _
  rw [← regular_mul, he, he]
  rfl

/-- Two finite groups sharing a subgroup have a common faithful permutation action. -/
theorem joinFinite [Finite G] [Finite L]
    (f : T →* G) (hf : Function.Injective f) (g : T →* L) (hg : Function.Injective g) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (i : G →* D) (j : L →* D),
      Function.Injective i ∧ Function.Injective j ∧ ∀ t, i (f t) = j (g t) := by
  let _ : Finite T := Finite.of_injective _ hf
  let B := (G ⧸ f.range) × (L ⧸ g.range)
  obtain ⟨i, hi, hif⟩ := induceCopies f hf (Equiv.refl B)
  obtain ⟨j, hj, hjg⟩ := induceCopies g hg (Equiv.prodComm _ (G ⧸ f.range))
  exact ⟨Equiv.Perm (T × B), inferInstance, inferInstance, i, j, hi, hj,
    fun t => (hif t).trans (hjg t).symm⟩

/-- The extension is uniform over all inclusions of size at most n. -/
theorem extendCopies [Finite G] [Finite L] (n : ℕ) (hL : Nat.card L ≤ n)
    (f : T →* G) (hf : Function.Injective f) (g : T →* L) (hg : Function.Injective g) :
    ∃ j : L →* Equiv.Perm (G × Fin n.factorial), Function.Injective j ∧
      ∀ t, j (g t) = copies G _ (f t) := by
  let _ : Finite T := Finite.of_injective _ hf
  let A := L ⧸ g.range
  let B := G ⧸ f.range
  have hc : Nat.card A ≤ n := by
    have e := Nat.card_congr (regular hg)
    rw [Nat.card_prod] at e
    exact le_trans (Nat.le_mul_of_pos_left _ Nat.card_pos) (e.le.trans hL)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.card_pos (α := A)) hc
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ Nat.factorial_pos n : 0 < Nat.card A * m)
  let _ : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  let d : A × (B × Fin m) ≃ B × Fin n.factorial := by
    apply byCard
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, hm,
      mul_left_comm]
  obtain ⟨j, hj, he⟩ := induceCopies g hg d
  let b := (Equiv.prodAssoc T B (Fin n.factorial)).symm.trans
    (Equiv.prodCongr (regular hf) (Equiv.refl _))
  refine ⟨b.permCongrHom.toMonoidHom.comp j, b.permCongrHom.injective.comp hj, ?_⟩
  intro t
  apply Equiv.Perm.ext
  intro y
  obtain ⟨⟨u, i, a⟩, rfl⟩ := b.surjective y
  change b (j (g t) (b.symm (b (u, i, a)))) = copies G _ (f t) (b (u, i, a))
  rw [b.symm_apply_apply, he]
  exact Prod.ext (regular_mul hf t u i) rfl

end Shunkov
