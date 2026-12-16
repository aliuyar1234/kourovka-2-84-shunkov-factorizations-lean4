module
public import Shunkov.Weak
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic

/-!
# A finite extension by coset weights

Use the permutation module on left cosets of R. Two copies of the
ambient group differ by the coboundary of the point R. They agree on R.
The sums over fibres of the maps to H-cosets and Y-cosets record the two
ends of a path. We use only the identities for these sums.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {D : Type} [Group D]

namespace Charge

variable {p : ℕ}

/-- Every nonzero fibre is invariant under the cyclic p-group and
has no fixed point. Thus its cardinality is zero in the field. -/
theorem cancelOrbits [Fact p.Prime] {E : Type} [Fintype E] [MulAction D E] (a : D)
    (hpow : ∃ n : ℕ, a ^ p ^ n = 1) (f : E → ZMod p)
    (hi : ∀ i, f (a • i) = f i)
    (hf : ∀ i, f i ≠ 0 → a • i ≠ i) : ∑ i, f i = 0 := by
  classical
  obtain ⟨k, hk⟩ := hpow
  have hh : IsPGroup p (Subgroup.zpowers a) := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨k, Subtype.ext ?_⟩
    change (a^n)^(p^k) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  have hi' (g : Subgroup.zpowers a) (i : E) : f (g.val • i) = f i := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    rw [← hn]
    have hn' (j : ℕ) (u : E) : f (a^j • u) = f u := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_smul, hi, ih]
    cases n with
    | ofNat n =>
      change f (a ^ (n : ℤ) • i) = _
      rw [zpow_natCast, hn']
    | negSucc n =>
      rw [zpow_negSucc]
      exact (hn' (n+1) ((a^(n+1))⁻¹ • i)).symm.trans (by rw [smul_inv_smul])
  rw [← Fintype.sum_fiberwise f f]
  apply Finset.sum_eq_zero
  intro b _
  have he (i : {i // f i = b}) : f i.val = b := i.property
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero]
  let act : MulAction (Subgroup.zpowers a) {i // f i = b} := {
    smul := fun g i => ⟨g.val • i.val, (hi' g i.val).trans i.property⟩
    one_smul := fun i => Subtype.ext (one_smul D _)
    mul_smul := fun g h i => Subtype.ext (mul_smul g.val h.val i.val) }
  have hd : p ∣ Nat.card {i // f i = b} := by
    by_contra hn
    obtain ⟨u, hu⟩ := hh.nonempty_fixed_point_of_prime_not_dvd_card _ hn
    exact hf u.val ((he u).symm ▸ hb) (congrArg Subtype.val
      (hu (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a)))
  rw [← Nat.card_eq_fintype_card, (CharP.cast_eq_zero_iff _ p _).mpr hd, zero_mul]

variable (R : Subgroup D)

abbrev Edge := D ⧸ R
abbrev Weights (p : ℕ) (R : Subgroup D) := Edge R → Multiplicative (ZMod p)

/-- The left permutation action on the weights. -/
def shift (p : ℕ) (R : Subgroup D) : D →* MulAut (Weights p R) where
  toFun g := MulEquiv.arrowCongr (MulAction.toPerm g) (MulEquiv.refl _)
  map_one' := by
    ext v i
    change v ((1 : D)⁻¹ • i) = v i
    simp
  map_mul' g h := by
    ext v i
    change v ((g * h)⁻¹ • i) = v (h⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev, mul_smul]

abbrev Cover (p : ℕ) (R : Subgroup D) := Weights p R ⋊[shift p R] D

instance finiteCover [NeZero p] [Finite D] : Finite (Cover p R) :=
  Finite.of_injective _ (SemidirectProduct.equivProd (φ := shift p R)).injective

variable {R}

def wt (w : Cover p R) (i : Edge R) : ZMod p := (w.left i).toAdd

theorem ext {v w : Cover p R} (hr : v.right = w.right) (hw : ∀ i, wt v i = wt w i) :
    v = w :=
  SemidirectProduct.ext (funext fun i => Multiplicative.toAdd.injective (hw i)) hr

theorem wt_mul (v w : Cover p R) (i : Edge R) :
    wt (v * w) i = wt v i + wt w (v.right⁻¹ • i) := rfl

theorem wt_one (i : Edge R) : wt (1 : Cover p R) i = 0 := rfl

theorem wt_inv (w : Cover p R) (i : Edge R) : wt w⁻¹ i = -wt w (w.right • i) := by
  change -wt w (w.right⁻¹⁻¹ • i) = _
  rw [inv_inv]

def base (p : ℕ) (R : Subgroup D) : D →* Cover p R := SemidirectProduct.inr

@[simp] theorem base_right (g : D) : (base p R g).right = g := rfl

@[simp] theorem wt_base (g : D) (i : Edge R) : wt (base p R g) i = 0 := rfl

open Classical in
def atom (p : ℕ) (o i : Edge R) : ZMod p := if i = o then 1 else 0

theorem atom_shift (g : D) (o i : Edge R) :
    atom p o (g⁻¹ • i) = atom p (g • o) i := by
  classical
  unfold atom
  exact if_congr inv_smul_eq_iff rfl rfl

/-- The copy obtained by conjugating by the weight at the identity coset. -/
def tilt (p : ℕ) (R : Subgroup D) : D →* Cover p R where
  toFun g := ⟨fun i => Multiplicative.ofAdd
    (atom p (↑(1 : D) : Edge R) i - atom p (↑g : Edge R) i), g⟩
  map_one' := by
    refine ext rfl ?_
    intro i
    exact sub_self _
  map_mul' g h := by
    refine ext rfl ?_
    intro i
    rw [wt_mul]
    change atom p (↑(1 : D)) i - atom p (↑(g * h)) i =
      atom p (↑(1 : D)) i - atom p (↑g) i + (atom p (↑(1 : D)) (g⁻¹ • i) - atom p (↑h) (g⁻¹ • i))
    rw [atom_shift, atom_shift]
    change _ = _ + (atom p (↑(g * 1)) i - atom p (↑(g * h)) i)
    rw [mul_one, sub_add_sub_cancel]

@[simp] theorem tilt_right (g : D) : (tilt p R g).right = g := rfl

theorem wt_tilt (g : D) (i : Edge R) :
    wt (tilt p R g) i = atom p (↑(1 : D)) i - atom p (↑g) i := rfl

theorem tilt_eq_base {r : D} (hr : r ∈ R) : tilt p R r = base p R r := by
  refine ext rfl ?_
  intro i
  have he : (↑r : Edge R) = ↑(1 : D) := by
    simpa using QuotientGroup.mk_mul_of_mem (1 : D) hr
  rw [wt_tilt, he, sub_self, wt_base]

theorem kernel_p : IsPGroup p (SemidirectProduct.rightHom (φ := shift p R)).ker := by
  intro w
  refine ⟨1, Subtype.ext ?_⟩
  have e : w.val.right = 1 := w.property
  have he (n : ℕ) : (w.val ^ n).right = 1 := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ, SemidirectProduct.mul_right, ih, e, one_mul]
  have h (n : ℕ) (i : Edge R) : wt (w.val ^ n) i = (n : ZMod p) * wt w.val i := by
    induction n with
    | zero => rw [pow_zero, wt_one, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, wt_mul, he, inv_one, one_smul, ih, Nat.cast_succ, add_mul, one_mul]
  change w.val ^ p ^ 1 = 1
  rw [pow_one]
  exact ext (he p) (fun i => by rw [h, ZMod.natCast_self, zero_mul, wt_one])

/-- Functions pulled back from the set of left H-cosets. -/
def Test (H : Subgroup D) (f : Edge R → ZMod p) : Prop :=
  ∀ (g : D) ⦃h : D⦄, h ∈ H → f (↑(g * h)) = f (↑g)

theorem Test.shifted {H : Subgroup D} {f : Edge R → ZMod p} (h : Test H f) (g : D) :
    Test H (fun i => f (g • i)) := by
  intro a b hb
  change f (↑(g * (a * b))) = f (↑(g * a))
  rw [← mul_assoc, h _ hb]

theorem Test.at_one {H : Subgroup D} {f : Edge R → ZMod p} (h : Test H f) {g : D}
    (hg : g ∈ H) : f (↑g) = f (↑(1 : D)) := by
  simpa only [one_mul] using h 1 hg

variable [Fintype (Edge R)]

def pair (v f : Edge R → ZMod p) : ZMod p := ∑ i, v i * f i

theorem pair_atom (o : Edge R) (f : Edge R → ZMod p) : pair (atom p o) f = f o := by
  classical
  simp [pair, atom, ite_mul]

theorem pair_add (v w f : Edge R → ZMod p) :
    pair (fun i => v i + w i) f = pair v f + pair w f := by
  simp only [pair, add_mul, Finset.sum_add_distrib]

theorem pair_sub (v w f : Edge R → ZMod p) :
    pair (fun i => v i - w i) f = pair v f - pair w f := by
  simp only [pair, sub_mul, Finset.sum_sub_distrib]

theorem pair_diff (v f g : Edge R → ZMod p) :
    pair v (fun i => f i - g i) = pair v f - pair v g := by
  simp only [pair, mul_sub, Finset.sum_sub_distrib]

theorem pair_mul (v w : Cover p R) (f : Edge R → ZMod p) :
    pair (wt (v * w)) f = pair (wt v) f + pair (wt w) (fun i => f (v.right • i)) := by
  change pair (fun i => wt v i + wt w (v.right⁻¹ • i)) f = _
  rw [pair_add]
  congr 1
  symm
  exact Fintype.sum_equiv (MulAction.toPerm v.right) _ _ (by
    intro i
    change wt w i * f (v.right • i) = wt w (v.right⁻¹ • v.right • i) * f (v.right • i)
    rw [inv_smul_smul])

theorem pair_inv (w : Cover p R) (f : Edge R → ZMod p) :
    pair (wt w⁻¹) f = -pair (wt w) (fun i => f (w.right⁻¹ • i)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← SemidirectProduct.inv_right, ← pair_mul, inv_mul_cancel]
  simp [pair, wt_one]

/-- A boundary condition on the fibres of one endpoint map. -/
def boundary (R H : Subgroup D) [Fintype (Edge R)] (n : ZMod p) : Subgroup (Cover p R) where
  carrier := {w | ∀ f : Edge R → ZMod p, Test H f →
    pair (wt w) f = n * (f (↑(1 : D)) - f (↑w.right))}
  one_mem' := by
    intro f _
    simp [pair, wt_one]
  mul_mem' {v w} hv hw := by
    intro f hf
    rw [pair_mul, hv f hf, hw _ (hf.shifted v.right)]
    change _ + n * (f (↑(v.right * 1)) - f (↑(v.right * w.right))) = _
    rw [mul_one, ← mul_add, sub_add_sub_cancel]
    rfl
  inv_mem' {w} hw := by
    intro f hf
    rw [pair_inv, hw _ (hf.shifted w.right⁻¹)]
    change -(n * (f (↑(w.right⁻¹ * 1)) - f (↑(w.right⁻¹ * w.right)))) = _
    rw [mul_one, inv_mul_cancel, ← mul_neg, neg_sub]
    rfl

/-- The extension obeying both endpoint conditions. -/
def bridge (p : ℕ) (R H Y : Subgroup D) [Fintype (Edge R)] : Subgroup (Cover p R) :=
  boundary R H 1 ⊓ boundary R Y 0

variable {H Y : Subgroup D}

theorem left_sum {w : Cover p R} (hw : w ∈ bridge p R H Y) {f : Edge R → ZMod p} (hf : Test H f) :
    pair (wt w) f = f (↑(1 : D)) - f (↑w.right) := by
  simpa only [one_mul] using hw.1 f hf

theorem right_sum {w : Cover p R} (hw : w ∈ bridge p R H Y) {f : Edge R → ZMod p} (hf : Test Y f) :
    pair (wt w) f = 0 := by
  simpa only [zero_mul] using hw.2 f hf

theorem base_mem {g : D} (hg : g ∈ H) : base p R g ∈ bridge p R H Y := by
  constructor
  · intro f hf
    simp [pair, hf.at_one hg]
  · intro f _
    simp [pair]

theorem tilt_mem {g : D} (hg : g ∈ Y) : tilt p R g ∈ bridge p R H Y := by
  have he (f : Edge R → ZMod p) :
      pair (wt (tilt p R g)) f = f (↑(1 : D)) - f (↑g) := by
    change pair (fun i => atom p (↑(1 : D)) i - atom p (↑g) i) f = _
    rw [pair_sub, pair_atom, pair_atom]
  constructor
  · intro f _
    rw [he, one_mul, tilt_right]
  · intro f hf
    rw [he, hf.at_one hg, sub_self, zero_mul]

end Charge
end Shunkov
