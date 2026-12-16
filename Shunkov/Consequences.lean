module
public import Shunkov.Universal
public import Mathlib.GroupTheory.Nilpotent

/-!
# Consequences of exact factorization

Exact factorization forces separation, even on restriction to a subgroup.
The finite extension property supplies a copy of the symmetric group on
five letters. This gives a finite obstruction to local solubility.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open scoped Pointwise

variable {G H : Type} [Group G] [Group H]

theorem Apart.disjoint {A B : Subgroup G} (h : Apart A B) : Disjoint A B :=
  Subgroup.disjoint_def.mpr fun {_} ha hb => h (g := 1) ha hb (by simp)

theorem Apart.pull {A B : Subgroup G} (h : Apart A B) (e : H →* G)
    (he : Function.Injective e) : Apart (A.comap e) (B.comap e) := by
  intro g a b ha hb h'
  apply he
  rw [map_one]
  exact h (g := e g) (a := e a) (b := e b) ha hb (by rw [h']; simp)

theorem Apart.iff_disjoint {A B : Subgroup G} :
    Apart A B ↔ ∀ g : G, Disjoint A (B.map (MulAut.conj g).toMonoidHom) := by
  constructor
  · intro h g
    apply Subgroup.disjoint_def.mpr
    rintro a ha ⟨b, hb, rfl⟩
    exact h (g := g) ha hb rfl
  · intro h g a b ha hb he
    exact Subgroup.disjoint_def.mp (h g) ha ⟨b, hb, he.symm⟩

theorem separate_at {A B : Subgroup G} (hd : Disjoint A B) {g a b : G}
    (hg : g ∈ (A : Set G) * (B : Set G)) (ha : a ∈ A) (hb : b ∈ B)
    (he : a = g * b * g⁻¹) : a = 1 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
  have e : x⁻¹ * a * x = y * b * y⁻¹ := by rw [he]; group
  have h := Subgroup.disjoint_def.mp hd
    (A.mul_mem (A.mul_mem (A.inv_mem hx) ha) hx)
    (e.symm ▸ B.mul_mem (B.mul_mem hy hb) (B.inv_mem hy))
  calc
    a = x * (x⁻¹ * a * x) * x⁻¹ := by group
    _ = 1 := by rw [h]; group

theorem exact_apart {A B : Subgroup G} (hd : Disjoint A B)
    (hp : (A : Set G) * (B : Set G) = Set.univ) : Apart A B :=
  fun g _ _ => separate_at hd (hp.symm ▸ Set.mem_univ g)

theorem covered_apart {A B : Subgroup G} (hd : Disjoint A B) (e : H →* G)
    (he : Function.Injective e) (hc : ∀ x, e x ∈ (A : Set G) * (B : Set G)) :
    Apart (A.comap e) (B.comap e) := by
  intro g a b ha hb heq
  apply he
  rw [map_one]
  exact separate_at hd (hc g) ha (b := e b) hb (by rw [heq]; simp)

variable {p : ℕ}

theorem pull_p {A : Subgroup G} (ha : IsPGroup p A) (e : H →* G)
    (he : Function.Injective e) : IsPGroup p (A.comap e) :=
  ha.of_injective (e.subgroupComap A) (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h)))

theorem apart_bot (P : Subgroup H) : Apart P ⊥ := by
  intro g a b _ hb he
  simpa [Subgroup.mem_bot.mp hb] using he

def seed (p : ℕ) : Stage p where
  G := Unit
  grp := inferInstance
  finite := inferInstance
  A := ⊥
  B := ⊥
  K := ⊥
  left := IsPGroup.of_subsingleton _ _
  right := IsPGroup.of_subsingleton _ _
  sep := apart_bot _
  first := apart_bot _
  second := apart_bot _

theorem locally_nilpotent [Fact p.Prime] (lf : ∀ L : Subgroup G, L.FG → Finite L)
    {A : Subgroup G} (ha : IsPGroup p A) (L : Subgroup A) (hl : L.FG) :
    Group.IsNilpotent L := by
  have hf : (L.map A.subtype).FG := by
    obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff L).mp hl
    exact (Subgroup.fg_iff _).mpr
      ⟨_, by rw [← hs]; exact (A.subtype.map_closure s).symm, hfin.image A.subtype⟩
  have : Finite (L.map A.subtype) := lf _ hf
  have : Finite L := Finite.of_injective _
    (L.equivMapOfInjective A.subtype Subtype.val_injective).injective
  exact (ha.to_subgroup L).isNilpotent

theorem not_locally_soluble (j : Equiv.Perm (Fin 5) →* G) (hj : Function.Injective j) :
    ¬∀ K : Subgroup G, K.FG → Group.IsSolvable K := by
  intro h
  have : Finite j.range := Finite.of_surjective _ j.rangeRestrict_surjective
  have hf : j.range.FG := (Subgroup.fg_iff _).mpr ⟨_, Subgroup.closure_eq _, this⟩
  have : Group.IsSolvable j.range := h _ hf
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_isSolvable_injective (f := j.rangeRestrict)
      (fun _ _ he => hj (congrArg Subtype.val he)))

namespace Tower

variable (C : Tower p)

theorem pair_left : IsPGroup p C.first.union := C.first.pgroup (fun i => (C.node i).left)

theorem pair_right : IsPGroup p C.second.union := C.second.pgroup (fun i => (C.node i).right)

theorem pair_disjoint : Disjoint C.first.union C.second.union :=
  (C.first.apart C.second fun i => (C.node i).sep).disjoint

theorem pair_product : (C.first.union : Set C.Limit) * (C.second.union : Set C.Limit) =
    Set.univ := Set.eq_univ_of_forall (fun g => Set.mem_mul.mpr (C.factor g))

theorem infinite : Infinite C.Limit := by
  constructor
  intro h
  obtain ⟨j, hj⟩ := C.extension.universal
    (H := Multiplicative (ZMod (Nat.card C.Limit + 1))) (fun _ _ => inferInstance)
  have hle := Nat.card_le_card_of_injective (C.third.union.subtype.comp j)
    (Subtype.val_injective.comp hj)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hle
  exact Nat.not_succ_le_self _ hle

theorem contains_symm5 : ∃ f : Equiv.Perm (Fin 5) →* C.Limit, Function.Injective f := by
  obtain ⟨j, hj⟩ := C.extension.universal (H := Equiv.Perm (Fin 5)) (fun _ _ => inferInstance)
  exact ⟨C.third.union.subtype.comp j, Subtype.val_injective.comp hj⟩

theorem negative : ¬∀ K : Subgroup C.Limit, K.FG → Group.IsSolvable K := by
  obtain ⟨j, hj⟩ := C.contains_symm5
  exact not_locally_soluble j hj

theorem traces [Finite H] (P Q R : Subgroup H) :
    (∃ f : H →* C.Limit, Function.Injective f ∧ C.first.union.comap f = P ∧
      C.second.union.comap f = Q ∧ C.third.union.comap f = R) ↔
    IsPGroup p P ∧ IsPGroup p Q ∧ Apart P Q ∧ Apart P R ∧ Apart Q R := by
  constructor
  · rintro ⟨f, hf, rfl, rfl, rfl⟩
    exact ⟨pull_p C.pair_left f hf, pull_p C.pair_right f hf,
      (exact_apart C.pair_disjoint C.pair_product).pull f hf,
      (C.first.apart C.third fun i => (C.node i).first).pull f hf,
      (C.second.apart C.third fun i => (C.node i).second).pull f hf⟩
  rintro ⟨hp, hq, h, h₁, h₂⟩
  exact C.realizes ⟨H, inferInstance, inferInstance, P, Q, R, hp, hq, h, h₁, h₂⟩

end Tower
end Shunkov
