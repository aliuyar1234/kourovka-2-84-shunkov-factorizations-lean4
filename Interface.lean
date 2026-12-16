import Shunkov

/- Independent expected statements, entirely in the language of Mathlib.
   The four types below are also checked with the proof project excluded. -/

set_option autoImplicit false
open scoped Pointwise

/- The literal question, with all three local properties expanded. -/
example :
    ¬∀ (G : Type) [Group G] (A B : Subgroup G),
      (∀ L : Subgroup G, L.FG → Finite L) →
      (∀ L : Subgroup A, L.FG → Group.IsNilpotent L) →
      (∀ L : Subgroup B, L.FG → Group.IsNilpotent L) →
      (A : Set G) * (B : Set G) = Set.univ →
      ∀ L : Subgroup G, L.FG → Group.IsSolvable L :=
  @Shunkov.kourovka_2_84

/- Both p-subgroups use the same arbitrary prime. -/
example :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
        Countable G ∧ Infinite G ∧ (∀ L : Subgroup G, L.FG → Finite L) ∧
        IsPGroup p A ∧ IsPGroup p B ∧
        (∀ L : Subgroup A, L.FG → Group.IsNilpotent L) ∧
        (∀ L : Subgroup B, L.FG → Group.IsNilpotent L) ∧
        Disjoint A B ∧ (A : Set G) * (B : Set G) = Set.univ ∧
        (∃ i : Equiv.Perm (Fin 5) →* G, Function.Injective i) ∧
        ¬∀ L : Subgroup G, L.FG → Group.IsSolvable L :=
  @Shunkov.counterexample

/- A finite overgroup covering the given group. -/
example :
    ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [Finite H] (P Q : Subgroup H),
      (∃ (D : Type) (_ : Group D) (_ : Finite D) (i : H →* D) (X Y : Subgroup D),
        Function.Injective i ∧ IsPGroup p X ∧ IsPGroup p Y ∧ Disjoint X Y ∧
        X.comap i = P ∧ Y.comap i = Q ∧ (∀ h, i h ∈ (X : Set D) * (Y : Set D))) ↔
      IsPGroup p P ∧ IsPGroup p Q ∧
        ∀ h, Disjoint P (Q.map (MulAut.conj h).toMonoidHom) :=
  @Shunkov.finite_cover_iff

/- The ambient G, A, B, K are chosen before any embedding problem or finite traces. -/
example :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (G : Type) (_ : Group G) (A B K : Subgroup G),
        Countable G ∧ Infinite G ∧ (∀ L : Subgroup G, L.FG → Finite L) ∧
        IsPGroup p A ∧ IsPGroup p B ∧ Disjoint A B ∧
        (A : Set G) * (B : Set G) = Set.univ ∧
        (∀ x : G, Disjoint A (K.map (MulAut.conj x).toMonoidHom)) ∧
        (∀ x : G, Disjoint B (K.map (MulAut.conj x).toMonoidHom)) ∧
        (∀ (D E : Type) [Group D] [Group E] [Finite D] [Finite E]
          (u : D →* K) (v : D →* E), Function.Injective u → Function.Injective v →
          ∃ w : E →* K, Function.Injective w ∧ ∀ d, w (v d) = u d) ∧
        (∀ (T : Type) [Group T] [Countable T], (∀ L : Subgroup T, L.FG → Finite L) →
          ∃ i : T →* K, Function.Injective i) ∧
        (∀ (H : Type) [Group H] [Finite H] (P Q R : Subgroup H),
          (∃ i : H →* G, Function.Injective i ∧
            A.comap i = P ∧ B.comap i = Q ∧ K.comap i = R) ↔
          IsPGroup p P ∧ IsPGroup p Q ∧
          (∀ h : H, Disjoint P (Q.map (MulAut.conj h).toMonoidHom)) ∧
          (∀ h : H, Disjoint P (R.map (MulAut.conj h).toMonoidHom)) ∧
          (∀ h : H, Disjoint Q (R.map (MulAut.conj h).toMonoidHom))) :=
  @Shunkov.universal_factorization

/- Read exactness as a unique pair of elements, and isolate a finite
   nonsoluble subgroup without using the negated local conclusion. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
      (∀ L : Subgroup G, L.FG → Finite L) ∧
      (∀ L : Subgroup A, L.FG → Group.IsNilpotent L) ∧
      (∀ L : Subgroup B, L.FG → Group.IsNilpotent L) ∧
      (∀ g : G, ∃! pair : A × B, pair.1.val * pair.2.val = g) ∧
      ∃ L : Subgroup G, Finite L ∧ ¬Group.IsSolvable L := by
  obtain ⟨G, _, A, B, _, _, hf, _, _, ha, hb, hd, he, ⟨i, hi⟩, _⟩ := Shunkov.counterexample p
  refine ⟨G, inferInstance, A, B, hf, ha, hb, ?_, i.range,
    Finite.of_surjective _ i.rangeRestrict_surjective, ?_⟩
  · intro g
    have hm : g ∈ (A : Set G) * (B : Set G) := he.symm ▸ Set.mem_univ g
    obtain ⟨a, h₁, b, h₂, rfl⟩ := Set.mem_mul.mp hm
    exact ⟨(⟨a, h₁⟩, ⟨b, h₂⟩), rfl, fun _ h => Subgroup.mul_injective_of_disjoint hd h⟩
  intro hs
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_isSolvable_injective (f := i.rangeRestrict)
      (fun _ _ h => hi (congrArg Subtype.val h)))
