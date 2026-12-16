module
public import Shunkov.Charge

/-!
# Cuts in the coset incidence graph

The set XH of cosets swept out by X and the corresponding set XY
give a signed cut. An element above X cannot move weight across it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov.Charge

variable {p : ℕ} {D : Type} [Group D] {R H X Y : Subgroup D}

/-- Inside H, the conjugates of R avoid X. -/
def Avoids (X H R : Subgroup D) : Prop :=
  ∀ ⦃a k b : D⦄, a ∈ X → k ∈ H → b ∈ R → a = k * b * k⁻¹ → a = 1

/-- Edges above the X-orbit of the vertex H. -/
def zone (X H : Subgroup D) (i : Edge R) : Prop :=
  ∃ x ∈ X, ∃ h ∈ H, (↑(x * h) : Edge R) = i

open Classical in
def mark (p : ℕ) (X H : Subgroup D) (i : Edge R) : ZMod p := if zone X H i then 1 else 0

theorem mark_one {i : Edge R} (h : zone X H i) : mark p X H i = 1 := ite_eq_left h

theorem mark_zero {i : Edge R} (h : ¬zone X H i) : mark p X H i = 0 := ite_eq_right h

theorem mark_start : mark p X H (↑(1 : D) : Edge R) = 1 :=
  mark_one ⟨1, X.one_mem, 1, H.one_mem, by rw [mul_one]⟩

theorem zone_mk (hr : R ≤ H) (g : D) :
    zone X H (↑g : Edge R) ↔ ∃ x ∈ X, ∃ h ∈ H, x * h = g := by
  constructor
  · rintro ⟨x, hx, h, hh, he⟩
    refine ⟨x, hx, h * ((x * h)⁻¹ * g), H.mul_mem hh (hr (QuotientGroup.eq.mp he)), ?_⟩
    group
  · rintro ⟨x, hx, h, hh, rfl⟩
    exact ⟨x, hx, h, hh, rfl⟩

theorem mark_test (X : Subgroup D) (hr : R ≤ H) : Test H (R := R) (mark p X H) := by
  classical
  intro g h hh
  unfold mark
  refine if_congr ?_ rfl rfl
  rw [zone_mk hr, zone_mk hr]
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    exact ⟨x, hx, y * h⁻¹, H.mul_mem hy (H.inv_mem hh),
      by rw [← mul_assoc, he, mul_inv_cancel_right]⟩
  · rintro ⟨x, hx, y, hy, he⟩
    exact ⟨x, hx, y * h, H.mul_mem hy hh, by rw [← mul_assoc, he]⟩

theorem mark_smul {a : D} (ha : a ∈ X) (i : Edge R) :
    mark p X H (a • i) = mark p X H i := by
  classical
  unfold mark
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨x, hx, h, hh, he⟩
    refine ⟨a⁻¹ * x, X.mul_mem (X.inv_mem ha) hx, h, hh, ?_⟩
    rw [mul_assoc]
    exact inv_smul_eq_iff.mpr he
  · rintro ⟨x, hx, h, hh, rfl⟩
    exact ⟨a * x, X.mul_mem ha hx, h, hh, by rw [mul_assoc]; rfl⟩

theorem mark_free (h : Avoids X H R) {a : D} (ha : a ∈ X) (hne : a ≠ 1)
    {i : Edge R} (hf : a • i = i) : mark p X H i = 0 := by
  apply mark_zero
  rintro ⟨x, hx, y, hy, rfl⟩
  have he : (↑(x * y) : Edge R) = ↑(a * (x * y)) := hf.symm
  have e := h (X.mul_mem (X.mul_mem (X.inv_mem hx) ha) hx) hy
    (QuotientGroup.eq.mp he) (by group)
  exact hne (by calc
    a = x * (x⁻¹ * a * x) * x⁻¹ := by group
    _ = 1 := by rw [e]; group)

theorem avoids_of_disjoint (hd : Disjoint X Y) (hr : R ≤ Y) : Avoids X Y R := by
  rintro a k b ha hk hb rfl
  exact Subgroup.disjoint_def.mp hd ha (Y.mul_mem (Y.mul_mem hk (hr hb)) (Y.inv_mem hk))

/-- The cut separates two orbits of vertices. -/
def cut (p : ℕ) (X H Y : Subgroup D) (i : Edge R) : ZMod p := mark p X H i - mark p X Y i

theorem cut_smul {a : D} (ha : a ∈ X) (i : Edge R) :
    cut p X H Y (a • i) = cut p X H Y i := by
  rw [cut, cut, mark_smul ha, mark_smul ha]

theorem cut_free (h : Avoids X H R) (hd : Disjoint X Y) (hr : R ≤ Y)
    {a : D} (ha : a ∈ X) (hne : a ≠ 1) {i : Edge R} (hf : a • i = i) :
    cut p X H Y i = 0 := by
  rw [cut, mark_free h ha hne hf, mark_free (avoids_of_disjoint hd hr) ha hne hf, sub_self]

/-- Lift X by allowing weight only off the cut. -/
def side (p : ℕ) (R X H Y : Subgroup D) : Subgroup (Cover p R) where
  carrier := {w | w.right ∈ X ∧ ∀ i, cut p X H Y i ≠ 0 → wt w i = 0}
  one_mem' := ⟨X.one_mem, fun _ _ => rfl⟩
  mul_mem' {v w} hv hw := by
    refine ⟨X.mul_mem hv.1 hw.1, ?_⟩
    intro i hi
    rw [wt_mul, hv.2 i hi, hw.2 _ (by rw [cut_smul (X.inv_mem hv.1)]; exact hi), add_zero]
  inv_mem' {v} hv := by
    refine ⟨X.inv_mem hv.1, ?_⟩
    intro i hi
    rw [wt_inv, hv.2 _ (by rw [cut_smul hv.1]; exact hi), neg_zero]

theorem side_p (R H Y : Subgroup D) (hx : IsPGroup p X) : IsPGroup p (side p R X H Y) :=
  (hx.comap_of_ker_isPGroup _ kernel_p).to_le (fun _ hw => hw.1)

theorem base_side {x : D} (hp : x ∈ X) : base p R x ∈ side p R X H Y :=
  ⟨hp, fun _ _ => rfl⟩

/-- The two edges needed to split h are both off the cut. -/
theorem split_side {x y : D} (hx : x ∈ X) (hy : y ∈ Y) (hh : x * y ∈ H) :
    base p R (x * y) * (tilt p R y)⁻¹ ∈ side p R X H Y := by
  refine ⟨by simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
    base_right, tilt_right, mul_inv_cancel_right], ?_⟩
  intro i hi
  have hz : cut p X H Y (↑(x * y) : Edge R) = 0 := by
    rw [cut, mark_one (show zone X H (↑(x * y) : Edge R) from
        ⟨1, X.one_mem, x * y, hh, by rw [one_mul]⟩),
      mark_one (show zone X Y (↑(x * y) : Edge R) from ⟨x, hx, y, hy, rfl⟩), sub_self]
  have hw : cut p X H Y (↑x : Edge R) = 0 := by
    rw [cut, mark_one (show zone X H (↑x : Edge R) from ⟨x, hx, 1, H.one_mem, by rw [mul_one]⟩),
      mark_one (show zone X Y (↑x : Edge R) from ⟨x, hx, 1, Y.one_mem, by rw [mul_one]⟩), sub_self]
  have hn : i ≠ ↑(x * y) := fun e => hi (e.symm ▸ hz)
  have hn' : i ≠ ↑x := fun e => hi (e.symm ▸ hw)
  rw [wt_mul, wt_base, zero_add, base_right, ← map_inv, wt_tilt, atom_shift, atom_shift]
  change atom p (↑(x * y * 1)) i - atom p (↑(x * y * y⁻¹)) i = 0
  rw [mul_one, mul_inv_cancel_right, atom, atom, ite_eq_right hn, ite_eq_right hn', sub_self]

variable [Fintype (Edge R)] [Fact p.Prime]

/-- A conjugacy forces the endpoint sum at any motionless part of
the cut to vanish. The parameter n distinguishes the two copies. -/
theorem balance {v w u : Cover p R} (e : v * w = w * u)
    (n : ZMod p) (hu : ∀ i, wt u i = n * (atom p (↑(1 : D)) i - atom p (↑u.right) i))
    (hp : ∃ k : ℕ, v.right ^ p ^ k = 1)
    (f : Edge R → ZMod p) (hi : ∀ i, f (v.right • i) = f i)
    (hv : ∀ i, f i ≠ 0 → wt v i = 0)
    (hf : ∀ i, f i ≠ 0 → v.right • i ≠ i) :
    pair (wt w) f + n * f (↑w.right) = 0 := by
  let t (i : Edge R) := wt w i + n * atom p (↑w.right) i
  have he : v.right * w.right = w.right * u.right :=
    congrArg SemidirectProduct.right e
  have ht (i : Edge R) (hfi : f i ≠ 0) : t (v.right • i) = t i := by
    have h := congrArg (fun z => wt z (v.right • i)) e
    change wt (v * w) _ = wt (w * u) _ at h
    rw [wt_mul, wt_mul, inv_smul_smul, hv _ (by rwa [hi]), zero_add, hu,
      atom_shift, atom_shift] at h
    change wt w i = wt w (v.right • i) + n * (atom p (↑(w.right * 1)) (v.right • i) -
      atom p (↑(w.right * u.right)) (v.right • i)) at h
    rw [mul_one, ← he] at h
    have hs : atom p (↑(v.right * w.right)) (v.right • i) =
        atom p (↑w.right) (R := R) i := by
      change atom p (v.right • (↑w.right : Edge R)) (v.right • i) = _
      rw [← atom_shift, inv_smul_smul]
    unfold t
    rw [h, hs, mul_sub, add_assoc, sub_add_cancel]
  have hz : pair t f = 0 := by
    apply cancelOrbits v.right hp
    · intro i
      rw [hi]
      by_cases h : f i = 0
      · rw [h, mul_zero, mul_zero]
      rw [ht i h]
    · intro i h
      exact hf i (right_ne_zero_of_mul h)
  unfold t at hz
  rw [pair_add] at hz
  have hz' : pair (fun i => n * atom p (↑w.right) i) f = n * f (↑w.right) := by
    conv => rhs; rw [← pair_atom (↑w.right) f]
    simp only [pair, Finset.mul_sum, mul_assoc]
  rwa [hz'] at hz

theorem on_cut {v w u : Cover p R} (e : v * w = w * u)
    (n : ZMod p) (hu : ∀ i, wt u i = n * (atom p (↑(1 : D)) i - atom p (↑u.right) i))
    (hv : v ∈ side p R X H Y) (hw : w ∈ bridge p R H Y)
    (hx : IsPGroup p X) (hd : Disjoint X Y) (ha : Avoids X H R)
    (hl : R ≤ H) (hr : R ≤ Y) (hne : v.right ≠ 1) :
    1 - mark p X H (↑w.right : Edge R) + n * cut p X H Y (↑w.right : Edge R) = 0 := by
  obtain ⟨k, hk⟩ := hx ⟨v.right, hv.1⟩
  have hz := balance e n hu ⟨k, congrArg Subtype.val hk⟩ (cut p X H Y)
    (cut_smul hv.1) hv.2
    (fun _ he heq => he (cut_free ha hd hr hv.1 hne heq))
  unfold cut at hz
  rw [pair_diff, left_sum hw (mark_test X hl), mark_start, right_sum hw (mark_test X hr),
    sub_zero] at hz
  exact hz

/-- No element of the second factor has a nontrivial conjugate in the lift of X. -/
theorem no_fusion (hx : IsPGroup p X) (hd : Disjoint X Y) (ha : Avoids X H R)
    (hl : R ≤ H) (hr : R ≤ Y) {v w : Cover p R} {b : D}
    (hv : v ∈ side p R X H Y) (hw : w ∈ bridge p R H Y)
    (hb : b ∈ Y) (e : v * w = w * tilt p R b) : v = 1 := by
  have he : v.right * w.right = w.right * b := congrArg SemidirectProduct.right e
  by_cases hn : v.right = 1
  · have hb1 : b = 1 := mul_left_cancel (a := w.right) (by rw [← he, hn, one_mul, mul_one])
    rw [hb1, map_one, mul_one] at e
    exact mul_right_cancel (e.trans (one_mul w).symm)
  have hz : mark p X Y (↑w.right : Edge R) = 0 := by
    apply mark_zero
    intro hm
    obtain ⟨x, hxx, y, hyy, hxy⟩ := (zone_mk hr w.right).mp hm
    have hh : x⁻¹ * v.right * x = y * b * y⁻¹ := by
      calc
        _ = x⁻¹ * (v.right * w.right) * y⁻¹ := by rw [← hxy]; group
        _ = _ := by rw [he, ← hxy]; group
    have hc := Subgroup.disjoint_def.mp hd
      (X.mul_mem (X.mul_mem (X.inv_mem hxx) hv.1) hxx)
      (hh.symm ▸ Y.mul_mem (Y.mul_mem hyy hb) (Y.inv_mem hyy))
    exact hn (by calc
      _ = x * (x⁻¹ * v.right * x) * x⁻¹ := by group
      _ = 1 := by rw [hc]; group)
  have heq := on_cut e 1 (fun i => by rw [wt_tilt, tilt_right, one_mul])
    hv hw hx hd ha hl hr hn
  rw [cut, hz, sub_zero, one_mul, sub_add_cancel] at heq
  exact (one_ne_zero heq).elim


/-- The first factor acquires no new fusion into the old group. -/
theorem first_trace (hx : IsPGroup p X) (hd : Disjoint X Y) (ha : Avoids X H R)
    (hl : R ≤ H) (hr : R ≤ Y) {v w : Cover p R} {b : D}
    (hv : v ∈ side p R X H Y) (hw : w ∈ bridge p R H Y) (hb : b ∈ H)
    (e : v * w = w * base p R b) (hne : v ≠ 1) :
    ∃ k ∈ H, k * b * k⁻¹ ∈ X ⊓ H := by
  have he : v.right * w.right = w.right * b := congrArg SemidirectProduct.right e
  have hn : v.right ≠ 1 := by
    intro ht
    have hb1 : b = 1 := mul_left_cancel (a := w.right) (by rw [← he, ht, one_mul, mul_one])
    rw [hb1, map_one, mul_one] at e
    exact hne (mul_right_cancel (e.trans (one_mul w).symm))
  have heq := on_cut e 0 (fun i => by rw [wt_base, zero_mul]) hv hw hx hd ha hl hr hn
  have hm : zone X H (↑w.right : Edge R) := by
    by_contra hf
    rw [mark_zero hf, sub_zero, zero_mul, add_zero] at heq
    exact one_ne_zero heq
  obtain ⟨x, hxx, k, hk, hkx⟩ := (zone_mk hl w.right).mp hm
  have hg : k * b * k⁻¹ = x⁻¹ * v.right * x := by
    calc
      _ = x⁻¹ * (w.right * b) * k⁻¹ := by rw [← hkx]; group
      _ = _ := by rw [← he, ← hkx]; group
  exact ⟨k, hk, hg.symm ▸ X.mul_mem (X.mul_mem (X.inv_mem hxx) hv.1) hxx,
    H.mul_mem (H.mul_mem hk hb) (H.inv_mem hk)⟩

/-- At a single vertex the same calculation controls gluing along R. -/
theorem at_vertex {K : Subgroup D} (ha : Avoids K H R) (hl : R ≤ H)
    {w u : Cover p R} {a : D} (hw : w ∈ bridge p R H Y) (haK : a ∈ K) (hn : a ≠ 1)
    (hp : ∃ k : ℕ, a ^ p ^ k = 1) (e : base p R a * w = w * u) (n : ZMod p)
    (hu : ∀ i, wt u i = n * (atom p (↑(1 : D)) i - atom p (↑u.right) i)) :
    1 - mark p K H (↑w.right : Edge R) + n * mark p K H (↑w.right : Edge R) = 0 := by
  have hfree (i : Edge R)
      (hf : mark p K H i ≠ 0) (heq : a • i = i) : False :=
    hf (mark_free ha haK hn heq)
  have hz := balance e n hu hp (mark p K H) (mark_smul haK)
    (fun _ _ => rfl) hfree
  rwa [left_sum hw (mark_test K hl), mark_start] at hz

theorem no_tilt {K : Subgroup D} (ha : Avoids K H R) (hl : R ≤ H)
    {w : Cover p R} {a b : D} (hw : w ∈ bridge p R H Y) (haK : a ∈ K)
    (hp : ∃ k : ℕ, a ^ p ^ k = 1) (e : base p R a * w = w * tilt p R b) : a = 1 := by
  by_contra hn
  have hz := at_vertex ha hl hw haK hn hp e 1
    (fun i => by rw [wt_tilt, tilt_right, one_mul])
  rw [one_mul, sub_add_cancel] at hz
  exact one_ne_zero hz

theorem old_conjugator {K : Subgroup D} (hK : K ≤ H) (ha : Avoids K H R) (hl : R ≤ H)
    {w : Cover p R} {a b : D} (hw : w ∈ bridge p R H Y) (haK : a ∈ K) (hn : a ≠ 1)
    (hp : ∃ k : ℕ, a ^ p ^ k = 1) (e : base p R a * w = w * base p R b) :
    w.right ∈ H := by
  have hz := at_vertex ha hl hw haK hn hp e 0 (fun i => by rw [wt_base, zero_mul])
  by_contra h
  have hne : ¬zone K H (↑w.right : Edge R) := by
    intro hq
    obtain ⟨x, hx, y, hy, he⟩ := (zone_mk hl _).mp hq
    exact h (he ▸ H.mul_mem (hK hx) hy)
  rw [mark_zero hne, sub_zero, zero_mul, add_zero] at hz
  exact one_ne_zero hz

end Shunkov.Charge
