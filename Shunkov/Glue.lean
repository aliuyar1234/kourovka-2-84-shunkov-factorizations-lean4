module
public import Shunkov.Step
public import Shunkov.Regular

/-!
# Enlarging the distinguished subgroup

An ordinary finite amalgam need not preserve separation. Taking the
coset extension of its two vertex groups preserves it, even when the
second vertex group has no restriction on its order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {p : ℕ} [Fact p.Prime]

namespace Charge

variable {G D L : Type} [Group G] [Group D] [Group L]
variable {P Q : Subgroup G} {Y R : Subgroup D} [Fintype (Edge R)]

theorem stay_apart {e : G →* D} (he : Function.Injective e)
    (hp : IsPGroup p P) (hs : Apart P Q)
    (ha : Avoids (P.map e) e.range R) (hl : R ≤ e.range) :
    Apart (P.map (enter p R Y e)) (Q.map (enter p R Y e)) := by
  rintro w u v ⟨a, hpa, rfl⟩ ⟨b, hqb, rfl⟩ h
  by_cases hn : e a = 1
  · rw [show a = 1 from he (hn.trans (map_one e).symm), map_one]
  have hw : base p R (e a) * w.val = w.val * base p R (e b) :=
    congrArg Subtype.val (eq_mul_inv_iff_mul_eq.mp h)
  have he' : e a = w.val.right * e b * w.val.right⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr (congrArg SemidirectProduct.right hw)
  have hpa' : e a ∈ P.map e := ⟨a, hpa, rfl⟩
  obtain ⟨t, ht⟩ := old_conjugator (map_into_range _ _) ha hl w.property hpa' hn
    (pow_in (hp.map e) hpa') hw
  have heq : a = t * b * t⁻¹ := he (by rw [map_mul, map_mul, map_inv, ht, he'])
  rw [hs hpa hqb heq, map_one]

theorem avoid_vertex {e : G →* D} {j : L →* D} (he : Function.Injective e)
    (hp : IsPGroup p P) (ha : Avoids (P.map e) e.range R) (hl : R ≤ e.range)
    (k : L →* bridge p R e.range j.range) (hk : ∀ b, (k b).val = tilt p R (j b)) :
    Apart (P.map (enter p R j.range e)) k.range := by
  rintro w u v ⟨a, hpa, rfl⟩ ⟨b, rfl⟩ h
  have hw : base p R (e a) * w.val = w.val * (k b).val :=
    congrArg Subtype.val (eq_mul_inv_iff_mul_eq.mp h)
  rw [hk] at hw
  have hpa' : e a ∈ P.map e := ⟨a, hpa, rfl⟩
  have hn := no_tilt ha hl w.property hpa' (pow_in (hp.map e) hpa') hw
  rw [show a = 1 from he (hn.trans (map_one e).symm), map_one]

end Charge
open Charge

theorem enlarge (S : Stage p) {L : Type} [Group L] [Finite L]
    (i : S.K →* L) (hi : Function.Injective i) :
    ∃ (T : Stage p) (d : Step S T) (k : L →* T.G),
      Function.Injective k ∧ (∀ b, k b ∈ T.K) ∧ ∀ t, k (i t) = d.f t.val := by
  classical
  obtain ⟨D, _, _, e, j, he, hj, heq⟩ := joinFinite S.K.subtype Subtype.val_injective i hi
  let R := S.K.map e
  let : Fintype (Edge R) := Fintype.ofFinite _
  have hl : R ≤ e.range := map_into_range _ _
  let k := ((tilt p R).comp j).codRestrict (bridge p R e.range j.range)
    (fun b => tilt_mem (show j b ∈ j.range from ⟨b, rfl⟩))
  have hk (b : L) : (k b).val = tilt p R (j b) := rfl
  have he' (t : S.K) : k (i t) = enter p R j.range e t.val := by
    apply Subtype.ext
    rw [hk, ← heq]
    exact tilt_eq_base (show e t.val ∈ R from ⟨t.val, t.property, rfl⟩)
  let T : Stage p := {
    G := bridge p R e.range j.range
    grp := inferInstanceAs (Group (bridge p R e.range j.range))
    finite := inferInstanceAs (Finite (bridge p R e.range j.range))
    A := S.A.map (enter p R j.range e)
    B := S.B.map (enter p R j.range e)
    K := k.range
    left := S.left.map _
    right := S.right.map _
    sep := stay_apart he S.left S.sep (avoids_map he S.first) hl
    first := avoid_vertex he S.left (avoids_map he S.first) hl k hk
    second := avoid_vertex he S.right (avoids_map he S.second) hl k hk }
  let d : Step S T := {
    f := enter p R j.range e
    inj := enter_inj he
    left := fun _ h => Subgroup.mem_map_of_mem _ h
    right := fun _ h => Subgroup.mem_map_of_mem _ h
    reflectA := by
      rintro a ⟨b, hb, he'⟩
      exact enter_inj (R := R) (Y := j.range) he he' ▸ hb
    reflectB := by
      rintro a ⟨b, hb, he'⟩
      exact enter_inj (R := R) (Y := j.range) he he' ▸ hb
    keep := fun t ht => ⟨i ⟨t, ht⟩, he' ⟨t, ht⟩⟩
    reflectK := by
      rintro t ⟨u, hu⟩
      have htu : tilt p R (j u) = base p R (e t) :=
        (hk u).symm.trans (congrArg Subtype.val hu)
      obtain ⟨x, hx, hh⟩ := tilt_trace htu
      exact he hh ▸ hx }
  exact ⟨T, d, k, fun _ _ h => hj (congrArg (fun w => w.val.right) h),
    fun b => ⟨b, rfl⟩, he'⟩

/-- Finite extension property, with the size bound increasing along the chain. -/
def Room {S T : Stage p} (n : ℕ) (d : Step S T) : Prop :=
  ∀ (I J : Type) [Group I] [Group J] [Finite J], Nat.card J ≤ n →
    ∀ (f : I →* S.G) (g : I →* J), Function.Injective f → Function.Injective g →
      (∀ a, f a ∈ S.K) → ∃ j : J →* T.G, Function.Injective j ∧ (∀ b, j b ∈ T.K) ∧
        ∀ a, j (g a) = d.f (f a)

theorem grow (weak : ∀ (T : Stage p) (g : T.G), Weak p T.A T.B g) (n : ℕ) (S : Stage p) :
    ∃ (U : Stage p) (d : Step S U), (∀ g, Covered U.A U.B (d.f g)) ∧ Room n d := by
  let _ : Nonempty (Fin n.factorial) := ⟨⟨0, Nat.factorial_pos n⟩⟩
  obtain ⟨T, e, he⟩ := extend_all weak S
  obtain ⟨U, d, k, hk, hkU, hkT⟩ := enlarge T (copies T.K (Fin n.factorial)) copies_inj
  refine ⟨U, e.thenStep d, fun g => d.covered (he g), ?_⟩
  intro I J _ _ _ hJ f g hf hg hK
  let v := (e.f.comp f).codRestrict T.K (fun a => e.keep (hK a))
  have hv : Function.Injective v := fun _ _ h => hf (e.inj (congrArg Subtype.val h))
  obtain ⟨j, hj, hj'⟩ := extendCopies n hJ v hv g hg
  refine ⟨k.comp j, hk.comp hj, fun b => hkU (j b), ?_⟩
  intro a
  rw [MonoidHom.comp_apply, hj', hkT]
  rfl

end Shunkov
