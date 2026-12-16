module
public import Shunkov.Cuts

/-!
# Finite stages and the extension step

Two disjoint subgroups of a finite overgroup suffice at the linear algebra
step. The coset extension upgrades disjointness to disjointness from every
conjugate. A third subgroup K can be kept separate from both factors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {G D : Type} [Group G] [Group D]

/-- A finite group carrying two subgroups to be enlarged and a distinguished subgroup. -/
structure Stage (p : ℕ) where
  G : Type
  grp : Group G
  finite : Finite G
  A : Subgroup G
  B : Subgroup G
  K : Subgroup G
  left : IsPGroup p A
  right : IsPGroup p B
  sep : Apart A B
  first : Apart A K
  second : Apart B K

attribute [instance] Stage.grp Stage.finite

variable {p : ℕ}

structure Step (S T : Stage p) where
  f : S.G →* T.G
  inj : Function.Injective f
  left : ∀ ⦃a⦄, a ∈ S.A → f a ∈ T.A
  right : ∀ ⦃b⦄, b ∈ S.B → f b ∈ T.B
  reflectA : ∀ ⦃a⦄, f a ∈ T.A → a ∈ S.A
  reflectB : ∀ ⦃b⦄, f b ∈ T.B → b ∈ S.B
  keep : ∀ ⦃k⦄, k ∈ S.K → f k ∈ T.K
  reflectK : ∀ ⦃k⦄, f k ∈ T.K → k ∈ S.K

namespace Step

variable {S T U : Stage p}

def refl (S : Stage p) : Step S S where
  f := MonoidHom.id _
  inj := Function.injective_id
  left _ h := h
  right _ h := h
  reflectA _ h := h
  reflectB _ h := h
  keep _ h := h
  reflectK _ h := h

def thenStep (e : Step S T) (d : Step T U) : Step S U where
  f := d.f.comp e.f
  inj := d.inj.comp e.inj
  left _ h := d.left (e.left h)
  right _ h := d.right (e.right h)
  reflectA _ h := e.reflectA (d.reflectA h)
  reflectB _ h := e.reflectB (d.reflectB h)
  keep _ h := d.keep (e.keep h)
  reflectK _ h := e.reflectK (d.reflectK h)

theorem covered (e : Step S T) {g : S.G} (hg : Covered S.A S.B g) :
    Covered T.A T.B (e.f g) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hg
  exact ⟨_, e.left hx, _, e.right hy, (map_mul _ _ _).symm⟩

end Step

namespace Charge

variable {P Q K : Subgroup G} {X H Y R : Subgroup D}

theorem avoids_image {e : G →* D}
    (hp : X.comap e ≤ P) (hs : Apart P Q) : Avoids X e.range (Q.map e) := by
  rintro a k b ha ⟨t, rfl⟩ ⟨u, hu, rfl⟩ rfl
  have hc : e (t * u * t⁻¹) = e t * e u * (e t)⁻¹ := by simp
  rw [← hc] at ha ⊢
  rw [hs (hp ha) hu rfl, map_one]

theorem avoids_map {e : G →* D} (he : Function.Injective e) (hs : Apart P Q) :
    Avoids (P.map e) e.range (Q.map e) := by
  apply avoids_image _ hs
  rintro a ⟨b, hb, hba⟩
  exact he hba ▸ hb

theorem map_into_range (P : Subgroup G) (e : G →* D) : P.map e ≤ e.range := by
  rintro a ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩

theorem pow_in {a : D} (hx : IsPGroup p X) (ha : a ∈ X) :
    ∃ k : ℕ, a ^ p ^ k = 1 := by
  obtain ⟨k, hk⟩ := hx ⟨a, ha⟩
  exact ⟨k, congrArg Subtype.val hk⟩

variable [Fintype (Edge R)]

def enter (p : ℕ) (R Y : Subgroup D) [Fintype (Edge R)] (e : G →* D) : G →* bridge p R e.range Y :=
  ((base p R).comp e).codRestrict _ (fun g => base_mem (show e g ∈ e.range from ⟨g, rfl⟩))

theorem enter_inj {e : G →* D} (he : Function.Injective e) :
    Function.Injective (enter p R Y e) := by
  intro a b h
  exact he (congrArg (fun w : bridge p R e.range Y => w.val.right) h)

def lifted (p : ℕ) (X R H Y : Subgroup D) [Fintype (Edge R)] : Subgroup (bridge p R H Y) :=
  (side p R X H Y).subgroupOf (bridge p R H Y)

def other (p : ℕ) (R H Y : Subgroup D) [Fintype (Edge R)] : Subgroup (bridge p R H Y) :=
  (Y.map (tilt p R)).subgroupOf (bridge p R H Y)

variable [Fact p.Prime]

theorem lifted_apart (hx : IsPGroup p X) (hd : Disjoint X Y) (ha : Avoids X H R)
    (hl : R ≤ H) (hr : R ≤ Y) : Apart (lifted p X R H Y) (other p R H Y) := by
  intro w v z hv hz he
  have he' : v.val * w.val = w.val * z.val :=
    congrArg Subtype.val (eq_mul_inv_iff_mul_eq.mp he)
  obtain ⟨b, hb, hbz⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hz)
  rw [← hbz] at he'
  exact Subtype.ext (no_fusion hx hd ha hl hr hv w.property hb he')

theorem lifted_old {e : G →* D}
    (hx : IsPGroup p X) (hd : Disjoint X Y) (ha : Avoids X e.range R)
    (hl : R ≤ e.range) (hr : R ≤ Y)
    (hs : Apart (X.comap e) K) : Apart (lifted p X R e.range Y) (K.map (enter p R Y e)) := by
  rintro w v z hv ⟨k, hk, rfl⟩ h
  by_contra hn
  have hne : v.val ≠ 1 := fun hv1 => hn (Subtype.ext hv1)
  have he' : v.val * w.val = w.val * base p R (e k) :=
    congrArg Subtype.val (eq_mul_inv_iff_mul_eq.mp h)
  obtain ⟨j, ⟨t, rfl⟩, hj⟩ := first_trace hx hd ha hl hr hv w.property
    (show e k ∈ e.range from ⟨k, rfl⟩) he' hne
  have ht : t * k * t⁻¹ ∈ X.comap e := by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hj.1
  have hk1 := hs.symm (g := t⁻¹) hk ht (by group)
  rw [hk1, map_one, mul_one] at h
  exact hn (by simpa using h)

theorem tilt_old {e : G →* D} (he : Function.Injective e)
    (hy : IsPGroup p Y) (ha : Avoids (K.map e) e.range R) (hl : R ≤ e.range) :
    Apart (other p R e.range Y) (K.map (enter p R Y e)) := by
  apply Apart.symm
  rintro w v z ⟨k, hk, rfl⟩ hz h
  obtain ⟨b, hb, hbz⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hz)
  have he' : base p R (e k) * w.val = w.val * z.val :=
    congrArg Subtype.val (eq_mul_inv_iff_mul_eq.mp h)
  rw [← hbz] at he'
  have hg : e k * w.val.right = w.val.right * b := congrArg SemidirectProduct.right he'
  have hpow : ∃ n : ℕ, e k ^ p ^ n = 1 := by
    obtain ⟨n, hn⟩ := pow_in hy hb
    refine ⟨n, ?_⟩
    rw [← mul_inv_cancel_right (e k) w.val.right, hg, conj_pow, hn, mul_one, mul_inv_cancel]
  have hk1 := no_tilt ha hl w.property (Subgroup.mem_map.mpr ⟨k, hk, rfl⟩) hpow he'
  rw [show k = 1 from he (hk1.trans (map_one e).symm), map_one]

omit [Fintype (Edge R)] in
theorem tilt_trace {g y : D} (he : tilt p R y = base p R g) : g ∈ R := by
  classical
  have he' : y = g := congrArg SemidirectProduct.right he
  subst y
  have hz := congrArg (fun z => wt z (↑g)) he
  change wt (tilt p R g) (↑g) = wt (base p R g) (↑g) at hz
  rw [wt_tilt, wt_base, sub_eq_zero] at hz
  have hm : (↑(1 : D) : Edge R) = ↑g := by
    by_contra hn
    simp [atom, Ne.symm hn] at hz
  simpa only [inv_one, one_mul] using QuotientGroup.eq.mp hm

omit [Fact p.Prime] in
theorem covered_lift {e : G →* D} {g : G} (hc : Covered X Y (e g)) :
    Covered (lifted p X R e.range Y) (other p R e.range Y) (enter p R Y e g) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  let z : bridge p R e.range Y := ⟨tilt p R y, tilt_mem hy⟩
  refine ⟨enter p R Y e g * z⁻¹, ?_, z, ?_, inv_mul_cancel_right _ _⟩
  · change base p R (e g) * (tilt p R y)⁻¹ ∈ side p R X e.range Y
    rw [← hxy]
    exact split_side hx hy ⟨g, hxy.symm⟩
  · exact Subgroup.mem_map.mpr ⟨y, hy, rfl⟩

end Charge
open Charge

/-- Turn the weak result into a step preserving all three separations. -/
theorem extend_one [Fact p.Prime] (S : Stage p) (g : S.G) (h : Weak p S.A S.B g) :
    ∃ (T : Stage p) (e : Step S T), Covered T.A T.B (e.f g) := by
  classical
  obtain ⟨D, _, _, e, he, X, Y, hx, hy, hd, heX, heY, hc⟩ := h
  let R := S.B.map e
  let : Fintype (Edge R) := Fintype.ofFinite _
  have hl : R ≤ e.range := map_into_range _ _
  have ha : Avoids X e.range R := avoids_image heX.le S.sep
  have hs : Apart (X.comap e) S.K := heX.symm ▸ S.first
  let T : Stage p := {
    G := bridge p R e.range Y
    grp := inferInstanceAs (Group (bridge p R e.range Y))
    finite := inferInstanceAs (Finite (bridge p R e.range Y))
    A := lifted p X R e.range Y
    B := other p R e.range Y
    K := S.K.map (enter p R Y e)
    left := (side_p R e.range Y hx).comap_subtype
    right := (hy.map (tilt p R)).comap_subtype
    sep := lifted_apart hx hd ha hl heY
    first := lifted_old hx hd ha hl heY hs
    second := tilt_old he hy (avoids_map he S.second.symm) hl }
  let d : Step S T := {
    f := enter p R Y e
    inj := enter_inj he
    left := by
      intro a ha'
      exact base_side (show e a ∈ X from (show a ∈ X.comap e from heX.symm ▸ ha'))
    right := by
      intro b hb
      have hb' : e b ∈ R := ⟨b, hb, rfl⟩
      exact Subgroup.mem_map.mpr ⟨e b, heY hb', tilt_eq_base hb'⟩
    reflectA := by
      intro a ha'
      rw [← heX]
      exact (show base p R (e a) ∈ side p R X e.range Y from ha').1
    reflectB := by
      intro b hb'
      obtain ⟨y, _, hey⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hb')
      obtain ⟨z, hz, hez⟩ := tilt_trace (show tilt p R y = base p R (e b) from hey)
      exact he hez ▸ hz
    keep := fun k hk => Subgroup.mem_map.mpr ⟨k, hk, rfl⟩
    reflectK := by
      rintro k ⟨b, hb, hbk⟩
      exact enter_inj (p := p) (R := R) (Y := Y) he hbk ▸ hb }
  exact ⟨T, d, covered_lift hc⟩

/-- Local finite factorization only needs one target at a time. -/
theorem extend_all [Fact p.Prime]
    (weak : ∀ (T : Stage p) (g : T.G), Weak p T.A T.B g) (S : Stage p) :
    ∃ (T : Stage p) (e : Step S T), ∀ g, Covered T.A T.B (e.f g) := by
  classical
  let : Fintype S.G := Fintype.ofFinite _
  suffices ∀ s : Finset S.G, ∃ (T : Stage p) (e : Step S T),
      ∀ g ∈ s, Covered T.A T.B (e.f g) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨S, Step.refl S, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨T, e, he⟩ := ih
    obtain ⟨U, d, hd⟩ := extend_one T (e.f g) (weak _ _)
    refine ⟨U, e.thenStep d, ?_⟩
    intro x h
    rcases Finset.mem_insert.mp h with rfl | hx
    · exact hd
    exact d.covered (he x hx)

end Shunkov
