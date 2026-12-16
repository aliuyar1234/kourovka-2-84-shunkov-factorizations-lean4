module
public import Shunkov.Construction
public import Shunkov.Consequences

/-!
# Shunkov's question, Kourovka Notebook 2.84

Every prime works for both factors. There is one countable example for each
prime realizing exactly the possible finite traces, with a universal
locally finite subgroup separated from the two factors.
-/

@[expose] public section
set_option autoImplicit false

namespace Shunkov

open scoped Pointwise

theorem step_exists {p : ℕ} [Fact p.Prime] (T : Stage p) (g : T.G) :
    Weak p T.A T.B g :=
  finite_extension T.left T.right T.sep g

/-- A finite subgroup can be covered by a product of disjoint p-subgroups
with prescribed intersections precisely when the prescribed p-subgroups
meet each other's conjugates trivially inside the original group. -/
theorem finite_cover_iff (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [Finite H]
    (P Q : Subgroup H) :
    (∃ (D : Type) (_ : Group D) (_ : Finite D) (f : H →* D) (X Y : Subgroup D),
      Function.Injective f ∧ IsPGroup p X ∧ IsPGroup p Y ∧ Disjoint X Y ∧
      X.comap f = P ∧ Y.comap f = Q ∧ ∀ h : H, f h ∈ (X : Set D) * (Y : Set D)) ↔
    IsPGroup p P ∧ IsPGroup p Q ∧
      ∀ h : H, Disjoint P (Q.map (MulAut.conj h).toMonoidHom) := by
  constructor
  · rintro ⟨D, _, _, f, X, Y, hf, hx, hy, hd, rfl, rfl, hc⟩
    exact ⟨pull_p hx f hf, pull_p hy f hf, Apart.iff_disjoint.mp (covered_apart hd f hf hc)⟩
  rintro ⟨hp, hq, hs⟩
  let S : Stage p := ⟨H, inferInstance, inferInstance, P, Q, ⊥, hp, hq,
    Apart.iff_disjoint.mpr hs, apart_bot _, apart_bot _⟩
  obtain ⟨T, e, he⟩ := extend_all step_exists S
  refine ⟨T.G, T.grp, T.finite, e.f, T.A, T.B, e.inj, T.left, T.right, T.sep.disjoint,
    ?_, ?_, fun h => Set.mem_mul.mpr (he h)⟩
  · exact Subgroup.ext (fun _ => ⟨fun h => e.reflectA h, fun h => e.left h⟩)
  · exact Subgroup.ext (fun _ => ⟨fun h => e.reflectB h, fun h => e.right h⟩)

/-- One example per prime. The maps into K have the finite extension
property. The last equivalence describes all finite traces at once. -/
theorem universal_factorization (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (A B K : Subgroup G),
      Countable G ∧ Infinite G ∧ (∀ L : Subgroup G, L.FG → Finite L) ∧
      IsPGroup p A ∧ IsPGroup p B ∧ Disjoint A B ∧ (A : Set G) * (B : Set G) = Set.univ ∧
      (∀ g : G, Disjoint A (K.map (MulAut.conj g).toMonoidHom)) ∧
      (∀ g : G, Disjoint B (K.map (MulAut.conj g).toMonoidHom)) ∧
      (∀ (I J : Type) [Group I] [Group J] [Finite I] [Finite J]
        (f : I →* K) (g : I →* J), Function.Injective f → Function.Injective g →
          ∃ j : J →* K, Function.Injective j ∧ ∀ a, j (g a) = f a) ∧
      (∀ (H : Type) [Group H] [Countable H], (∀ L : Subgroup H, L.FG → Finite L) →
        ∃ j : H →* K, Function.Injective j) ∧
      (∀ (H : Type) [Group H] [Finite H] (P Q R : Subgroup H),
        (∃ f : H →* G, Function.Injective f ∧ A.comap f = P ∧ B.comap f = Q ∧ K.comap f = R) ↔
        IsPGroup p P ∧ IsPGroup p Q ∧
          (∀ h : H, Disjoint P (Q.map (MulAut.conj h).toMonoidHom)) ∧
          (∀ h : H, Disjoint P (R.map (MulAut.conj h).toMonoidHom)) ∧
          (∀ h : H, Disjoint Q (R.map (MulAut.conj h).toMonoidHom))) := by
  obtain ⟨C⟩ := Tower.exists_from step_exists (seed p)
  refine ⟨C.Limit, inferInstance, C.first.union, C.second.union, C.third.union, C.countable,
    C.infinite, C.local_finite, C.pair_left, C.pair_right, C.pair_disjoint, C.pair_product,
    Apart.iff_disjoint.mp (C.first.apart C.third fun i => (C.node i).first),
    Apart.iff_disjoint.mp (C.second.apart C.third fun i => (C.node i).second),
    C.extension, fun _ _ _ => C.extension.universal, ?_⟩
  intro H _ _ P Q R
  simpa only [Apart.iff_disjoint] using C.traces P Q R

/-- A counterexample containing a finite nonsoluble subgroup, with both
locally nilpotent factors p-groups for the prescribed prime. -/
theorem counterexample (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
      Countable G ∧ Infinite G ∧ (∀ H : Subgroup G, H.FG → Finite H) ∧
      IsPGroup p A ∧ IsPGroup p B ∧
      (∀ H : Subgroup A, H.FG → Group.IsNilpotent H) ∧
      (∀ H : Subgroup B, H.FG → Group.IsNilpotent H) ∧
      Disjoint A B ∧ (A : Set G) * (B : Set G) = Set.univ ∧
      (∃ f : Equiv.Perm (Fin 5) →* G, Function.Injective f) ∧
      ¬∀ H : Subgroup G, H.FG → Group.IsSolvable H := by
  obtain ⟨C⟩ := Tower.exists_from step_exists (seed p)
  exact ⟨C.Limit, inferInstance, C.first.union, C.second.union, C.countable, C.infinite,
    C.local_finite, C.pair_left, C.pair_right, locally_nilpotent C.local_finite C.pair_left,
    locally_nilpotent C.local_finite C.pair_right, C.pair_disjoint, C.pair_product,
    C.contains_symm5, C.negative⟩

/-- Negative answer to V. P. Shunkov, Kourovka Notebook, Problem 2.84. -/
theorem kourovka_2_84 :
    ¬∀ (G : Type) [Group G] (A B : Subgroup G),
      (∀ H : Subgroup G, H.FG → Finite H) →
      (∀ H : Subgroup A, H.FG → Group.IsNilpotent H) →
      (∀ H : Subgroup B, H.FG → Group.IsNilpotent H) →
      (A : Set G) * (B : Set G) = Set.univ →
        ∀ H : Subgroup G, H.FG → Group.IsSolvable H := by
  intro h
  obtain ⟨G, _, A, B, _, _, lf, _, _, ha, hb, _, prod, _, hn⟩ := counterexample 2
  exact hn (h G A B lf ha hb prod)

end Shunkov
