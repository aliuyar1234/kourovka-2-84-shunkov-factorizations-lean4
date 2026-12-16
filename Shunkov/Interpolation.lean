module
public import Shunkov.Blocks
public import Shunkov.Weak

/-!
# Interpolation on the unfinished copy

Give distinct P-orbits distinct spare copies. The Q-orbits of the
translated positions are then free and mutually disjoint, precisely
because the subgroups are separated. For g outside PQ the orbits
for 1 and for g are disjoint from one another as well. This permits
independent prescriptions for the two pairing matrices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {H I k : Type} [Group H] [Field k] {P Q : Subgroup H} {J : Set I}

def Spare (J : Set I) (H : Type) : Prop := ∃ f : H ↪ I, ∀ x, f x ∉ J

def label (P : Subgroup H) (x : H) : H := Quotient.out (↑(x⁻¹) : H ⧸ P)

theorem label_mul (x : H) {p : H} (hp : p ∈ P) : label P (p*x) = label P x := by
  rw [label, mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (P.inv_mem hp)]
  rfl

theorem label_eq {x y : H} (h : label P x = label P y) : x * y⁻¹ ∈ P := by
  have he : (↑(x⁻¹) : H ⧸ P) = ↑(y⁻¹) := by
    rw [← QuotientGroup.out_eq' (↑(x⁻¹) : H ⧸ P)]
    change (↑(label P x) : H ⧸ P) = _
    rw [h]
    exact QuotientGroup.out_eq' _
  simpa only [inv_inv] using QuotientGroup.eq.mp he

def which (g : H) (t : Bool) : H := if t then g else 1

def Miss (P Q : Subgroup H) (g : H) : Prop := ∀ p ∈ P, ∀ q ∈ Q, p*q ≠ g

theorem same_side {g : H} (hg : Miss P Q g) {x y : H} (hx : x*y⁻¹ ∈ P)
    {q r : Q} {t u : Bool}
    (h : (q : H) * ((which g t)⁻¹ * x) = r * ((which g u)⁻¹ * y)) : t = u := by
  have hh (v w : H) (a b : Q) (h₁ : v*w⁻¹ ∈ P)
      (h₂ : (a : H) * (g⁻¹*v) = b * w) : False := by
    refine hg _ h₁ _ (Q.mul_mem (Q.inv_mem b.property) a.property) ?_
    have he : (b : H) * w = (a : H) * (g⁻¹*v) := h₂.symm
    calc
      _ = v * ((b:H) * w)⁻¹ * a := by group
      _ = _ := by rw [he]; group
  cases t <;> cases u
  · rfl
  · simp [which] at h
    exact (hh y x r q (by simpa using P.inv_mem hx) h.symm).elim
  · simp [which] at h
    exact (hh x y q r hx h).elim
  · rfl

def spot (Q : Subgroup H) (g : H) (c : H → I) (y : Q × Bool × H) : H × I :=
  ((y.1 : H) * ((which g y.2.1)⁻¹ * y.2.2), c y.2.2)

theorem positions (hs : Apart P Q) (hj : Spare J H) {g : H} (hg : Miss P Q g) :
    ∃ c : H → I, (∀ x, c x ∉ J) ∧ (∀ p ∈ P, ∀ x, c (p*x) = c x) ∧
      Function.Injective (spot Q g c) := by
  obtain ⟨f, hf⟩ := hj
  refine ⟨fun x => f (label P x), fun x => hf _, fun p hp x => congrArg f (label_mul x hp), ?_⟩
  rintro ⟨q, t, x⟩ ⟨r, u, y⟩ he
  have hx : x * y⁻¹ ∈ P := label_eq (f.injective (congrArg Prod.snd he))
  have he' : (q : H) * ((which g t)⁻¹ * x) = r * ((which g u)⁻¹ * y) :=
    congrArg Prod.fst he
  have htu := same_side hg hx he'
  subst u
  let z := which g t
  change (q : H) * (z⁻¹*x) = r * (z⁻¹*y) at he'
  have hxy : x * y⁻¹ = z * ((q : H)⁻¹ * r) * z⁻¹ := by
    calc
      _ = z * (q : H)⁻¹ * ((q : H) * (z⁻¹ * x)) * y⁻¹ := by group
      _ = _ := by rw [he']; group
  have h₁ := hs hx (Q.mul_mem (Q.inv_mem q.property) r.property) hxy
  have h₂ : x = y := mul_inv_eq_one.mp h₁
  subst y
  exact Prod.ext (Subtype.ext (mul_right_cancel he')) rfl

theorem interpolate {c : H → I} {g : H} (hi : Function.Injective (spot Q g c))
    (C : Bool → Matrix H H k) :
    ∃ R : (H × I) → H → k, (∀ q ∈ Q, ∀ u y, R (copies H I q u) (q*y) = R u y) ∧
      (∀ t x y, R ((which g t)⁻¹*x, c x) y = C t x y) ∧
      (∀ i, (∀ x, c x ≠ i) → ∀ x y, R (x,i) y = 0) := by
  classical
  let f := spot Q g c
  let R := Function.extend f (fun z : Q × Bool × H =>
    fun y => C z.2.1 z.2.2 ((z.1 : H)⁻¹ * y)) (fun _ _ => 0)
  have ha (q : Q) (t : Bool) (x y : H) : R (f (q,t,x)) y = C t x ((q : H)⁻¹ * y) :=
    congrFun (hi.extend_apply _ _ (q,t,x)) y
  have hb (u : H × I) (hu : ¬∃ z, f z = u) (y : H) : R u y = 0 :=
    congrFun (Function.extend_apply' _ _ _ hu) y
  have hmul (q r : Q) (t : Bool) (x : H) : copies H I q (f (r,t,x)) = f (q*r,t,x) :=
    Prod.ext (mul_assoc (q : H) (r : H) ((which g t)⁻¹*x)).symm rfl
  refine ⟨R, ?_, ?_, ?_⟩
  · intro q hq u y
    let a : Q := ⟨q,hq⟩
    by_cases h : ∃ z, f z = u
    · obtain ⟨⟨r,t,x⟩, rfl⟩ := h
      rw [hmul a r t x, ha, ha, Subgroup.coe_mul]
      change C t x (((q:H) * r)⁻¹ * (q*y)) = _
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have hn : ¬∃ z, f z = copies H I q u := by
      rintro ⟨⟨r,t,x⟩, he⟩
      refine h ⟨(a⁻¹*r,t,x), ?_⟩
      apply (copies H I q).injective
      rw [hmul a, mul_inv_cancel_left]
      exact he
    rw [hb _ h, hb _ hn]
  · intro t x y
    simpa [f, spot] using ha 1 t x y
  intro i hi' x y
  apply hb
  rintro ⟨⟨_,_,u⟩, he⟩
  exact hi' u (congrArg Prod.snd he)

end Shunkov
