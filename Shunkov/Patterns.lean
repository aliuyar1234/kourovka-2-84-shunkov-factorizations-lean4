module
public import Shunkov.Glue

/-!
# Listing finite groups with three specified subgroups

There are countably many multiplication tables with three predicates.
The two inclusions into a direct product preserve and reflect all three.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {p : ℕ} {G D : Type} [Group G] [Group D]
variable {P Q : Subgroup G} {X Y : Subgroup D}

theorem Apart.prod (h : Apart P Q) (k : Apart X Y) : Apart (P.prod X) (Q.prod Y) := by
  intro g a b ha hb he
  exact Prod.ext (h (g := g.1) ha.1 hb.1 (congrArg Prod.fst he))
    (k (g := g.2) ha.2 hb.2 (congrArg Prod.snd he))

theorem prod_p [Fact p.Prime] [Finite G] [Finite D] (hp : IsPGroup p P)
    (hx : IsPGroup p X) : IsPGroup p (P.prod X) := by
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp hp
  obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hx
  apply IsPGroup.iff_card.mpr
  exact ⟨s + t, by rw [Nat.card_congr (P.prodEquiv X).toEquiv, Nat.card_prod, hs, ht, pow_add]⟩

namespace Stage

variable (S T : Stage p)

def prod [Fact p.Prime] : Stage p where
  G := S.G × T.G
  grp := inferInstance
  finite := inferInstance
  A := S.A.prod T.A
  B := S.B.prod T.B
  K := S.K.prod T.K
  left := prod_p S.left T.left
  right := prod_p S.right T.right
  sep := S.sep.prod T.sep
  first := S.first.prod T.first
  second := S.second.prod T.second

def inl [Fact p.Prime] : Step S (S.prod T) where
  f := MonoidHom.inl _ _
  inj _ _ h := congrArg Prod.fst h
  left _ h := ⟨h, T.A.one_mem⟩
  right _ h := ⟨h, T.B.one_mem⟩
  reflectA _ h := h.1
  reflectB _ h := h.1
  keep _ h := ⟨h, T.K.one_mem⟩
  reflectK _ h := h.1

def inr [Fact p.Prime] : Step T (S.prod T) where
  f := MonoidHom.inr _ _
  inj _ _ h := congrArg Prod.snd h
  left _ h := ⟨S.A.one_mem, h⟩
  right _ h := ⟨S.B.one_mem, h⟩
  reflectA _ h := h.2
  reflectB _ h := h.2
  keep _ h := ⟨S.K.one_mem, h⟩
  reflectK _ h := h.2

abbrev Table := Σ n : ℕ, (Fin n → Fin n → Fin n) ×
  (Fin n → Prop) × (Fin n → Prop) × (Fin n → Prop)

def records (m : Table) : Prop :=
  ∃ e : Fin m.1 ≃ S.G, (∀ i j, e (m.2.1 i j) = e i * e j) ∧
    (∀ i, e i ∈ S.A ↔ m.2.2.1 i) ∧ (∀ i, e i ∈ S.B ↔ m.2.2.2.1 i) ∧
      ∀ i, e i ∈ S.K ↔ m.2.2.2.2 i

theorem table : ∃ m : Table, S.records m := by
  let : Fintype S.G := Fintype.ofFinite _
  let e := (Fintype.equivFin S.G).symm
  exact ⟨⟨Fintype.card S.G, fun i j => e.symm (e i * e j), fun i => e i ∈ S.A,
    fun i => e i ∈ S.B, fun i => e i ∈ S.K⟩, e, fun _ _ => e.apply_symm_apply _,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem match_table {m : Table} (u : S.records m) (v : T.records m) : Nonempty (Step S T) := by
  obtain ⟨e, he, ea, eb, ek⟩ := u
  obtain ⟨f, hf, fa, fb, fk⟩ := v
  let i := e.symm.trans f
  have hi (a b : S.G) : i (a * b) = i a * i b := by
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    simp only [i, Equiv.trans_apply, ← he, e.symm_apply_apply, hf]
  have ha (a : S.G) : i a ∈ T.A ↔ a ∈ S.A := by
    simpa only [i, Equiv.trans_apply, e.apply_symm_apply] using (fa (e.symm a)).trans (ea _).symm
  have hb (a : S.G) : i a ∈ T.B ↔ a ∈ S.B := by
    simpa only [i, Equiv.trans_apply, e.apply_symm_apply] using (fb (e.symm a)).trans (eb _).symm
  have hk (a : S.G) : i a ∈ T.K ↔ a ∈ S.K := by
    simpa only [i, Equiv.trans_apply, e.apply_symm_apply] using (fk (e.symm a)).trans (ek _).symm
  exact ⟨⟨MonoidHom.mk' i hi, i.injective, fun a => (ha a).mpr, fun b => (hb b).mpr,
    fun a => (ha a).mp, fun b => (hb b).mp, fun k => (hk k).mpr, fun k => (hk k).mp⟩⟩

theorem enumerate (seed : Stage p) :
    ∃ t : ℕ → Stage p, ∀ X : Stage p, ∃ i, Nonempty (Step X (t i)) := by
  obtain ⟨m₀, _⟩ := seed.table
  have : Nonempty Table := ⟨m₀⟩
  obtain ⟨c, hc⟩ := exists_surjective_nat Table
  have aux (m : Table) : ∃ Y : Stage p, ∀ X : Stage p, X.records m → Nonempty (Step X Y) := by
    by_cases h : ∃ Y : Stage p, Y.records m
    · obtain ⟨Y, hY⟩ := h
      exact ⟨Y, fun X hX => X.match_table Y hX hY⟩
    exact ⟨seed, fun X hX => (h ⟨X, hX⟩).elim⟩
  refine ⟨fun i => (aux (c i)).choose, ?_⟩
  intro X
  obtain ⟨m, hm⟩ := X.table
  obtain ⟨i, rfl⟩ := hc m
  exact ⟨i, (aux (c i)).choose_spec X hm⟩

end Stage

theorem growWith [Fact p.Prime] (weak : ∀ (T : Stage p) (g : T.G), Weak p T.A T.B g)
    (n : ℕ) (V S : Stage p) :
    ∃ (U : Stage p) (d : Step S U), (∀ g, Covered U.A U.B (d.f g)) ∧ Room n d ∧
      Nonempty (Step V U) := by
  obtain ⟨T, e, he, hr⟩ := grow weak n S
  let d := T.inl V
  refine ⟨T.prod V, e.thenStep d, fun g => d.covered (he g), ?_, ⟨T.inr V⟩⟩
  intro I J _ _ _ hJ f g hf hg hK
  obtain ⟨j, hj, hkeep, heq⟩ := hr I J hJ f g hf hg hK
  exact ⟨d.f.comp j, d.inj.comp hj, fun b => d.keep (hkeep b), fun a => congrArg d.f (heq a)⟩

end Shunkov
