module
public import Shunkov.Interpolation
public import Shunkov.Pivots

/-!
# Realizing one cut

The left map relocates a column of the distinguished copy to the
position allocated to its orbit. On the right we use the interpolated
values. Other active blocks are untouched.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {H I k : Type} [Group H] [Field k] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I] {P Q : Subgroup H} {J : Set I} {d : I}

theorem prescribe (hs : Apart P Q) (hj : Spare J H) {g : H} (hg : Miss P Q g)
    (C : Bool → Matrix H H k) :
    ∃ a : Pair k (copies H I) P Q, ∀ t,
      block d d (pairing a.left a.right (copies H I (which g t))) = C t ∧
      (∀ i ∈ J, i ≠ d → block i i (pairing a.left a.right (copies H I (which g t))) =
        move k (Equiv.mulLeft (which g t))) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → block i j (pairing a.left a.right (copies H I (which g t))) = 0) := by
  obtain ⟨c, hc, hp, hi⟩ := positions hs hj hg
  obtain ⟨R, he, hv, hz⟩ := interpolate hi C
  let f (z : H × I) : H × I := (z.1, if z.2 = d then c z.1 else z.2)
  let T : Matrix (H × I) (H × I) k := Matrix.of (fun u z => if u = f z then 1 else 0)
  let S : Matrix (H × I) (H × I) k :=
    Matrix.of (fun u z => if z.2 = d then R u z.1 else if u = z then 1 else 0)
  have ht : Respects (copies H I) P T := by
    intro p h u z
    have hh : f (copies H I p z) = copies H I p (f z) := by
      change (p * z.1, if z.2 = d then c (p*z.1) else z.2) = _
      rw [hp p h z.1]
      rfl
    simp only [T, of_apply, hh, Equiv.apply_eq_iff_eq]
  have hw : Respects (copies H I) Q S := by
    intro q h u z
    have h₁ : (copies H I q z).1 = q*z.1 := rfl
    have h₂ : (copies H I q z).2 = z.2 := rfl
    simp only [S, of_apply, h₁, h₂, he q h, Equiv.apply_eq_iff_eq]
  have hpair (t : Bool) (x y : H) (i j : I) :
      block i j (pairing T S (copies H I (which g t))) x y =
      S ((which g t)⁻¹*x, if i = d then c x else i) (y,j) := by
    rw [pairing, Matrix.mul_assoc, block, of_apply, Matrix.mul_apply]
    simp only [transpose_apply, T, of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, move_left]
    rfl
  refine ⟨⟨T, S, ht, hw⟩, fun t => ⟨?_, ?_, ?_⟩⟩
  · ext x y
    simpa only [hpair, S, of_apply, ite_true] using hv t x y
  · intro i _ hid
    ext x y
    rw [hpair, move_def]
    simp only [S, of_apply, ite_eq_right hid, Prod.mk.injEq, and_true,
      Equiv.mulLeft_symm_apply, eq_comm (a := y)]
  intro i hi' j hj' hne
  ext x y
  rw [hpair]
  by_cases hd : j = d
  · subst j
    simp [S, hne, hz i (fun u h => hc u (h.symm ▸ hi'))]
  by_cases hd' : i = d
  · subst i
    have hh : c x ≠ j := fun h => hc x (h.symm ▸ hj')
    simp [S, hd, hh]
  simp [S, hd, hd', hne]

theorem test_block (a : Pair k (copies H I) P Q) (A B : Matrix H H k)
    (g : H) (i j : I) :
    block i j (a.test (stacked I A) (stacked I B) (copies H I g)) =
      Aᵀ * block i j (pairing a.left a.right (copies H I g)) * B := by
  rw [Pair.test, pairing, transpose_mul, stacked_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ a.right, ← Matrix.mul_assoc, block_right, Matrix.mul_assoc,
    block_left, pairing, Matrix.mul_assoc a.leftᵀ]

variable {s : Set (H × I)} {A B : Matrix H H k}

omit [Group H] in
theorem column_control {x : H} (hc : Cut s d J) (hx : (x,d) ∉ s)
    {c : k} (hn : c ≠ 0) {M : Matrix (H × I) (H × I) k}
    (hd : block d d M = c • 1)
    (hu : ∀ i ∈ J, i ≠ d → IsUnit (block i i M))
    (hz : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → block i j M = 0) :
    Clear s M ∧ (∀ z ∈ s, M z (x,d) = 0) ∧ M (x,d) (x,d) = c := by
  refine ⟨clear_blocks hc hn hd hu hz, ?_, ?_⟩
  · rintro ⟨y,i⟩ hy
    change block i d M y x = 0
    by_cases h : i = d
    · subst i
      have hxy : y ≠ x := by rintro rfl; contradiction
      rw [hd, Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero]
    rw [hz i ((hc.2 y i).1 hy) d hc.1 h]
    rfl
  change block d d M x x = _
  rw [hd, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

theorem realize {g : H} (hs : Apart P Q) (hg : Miss P Q g) (hc : Cut s d J) (hj : Spare J H)
    (hA : IsUnit A) (hB : IsUnit B) {p : ℕ} (hp : 0 < p) {α : k} (hα : α^p ≠ α)
    {x : H} (hx : (x,d) ∉ s) :
    ∃ a : Pair k (copies H I) P Q,
      Mixed p s (insert (x,d) s) (a.test (stacked I A) (stacked I B) 1)
        (a.test (stacked I A) (stacked I B) (copies H I g)) := by
  let c (t : Bool) : k := if t then α else 1
  have hn (t : Bool) : c t ≠ 0 := by
    have ne : α ≠ 0 := fun h => hα (by rw [h, zero_pow hp.ne'])
    cases t <;> simp [c,ne]
  obtain ⟨a, ha⟩ := prescribe (d := d) hs hj hg (fun t => c t • (Aᵀ⁻¹ * B⁻¹))
  let M (t : Bool) := a.test (stacked I A) (stacked I B) (copies H I (which g t))
  have hh (t : Bool) : Clear s (M t) ∧ (∀ z ∈ s, M t z (x,d) = 0) ∧ M t (x,d) (x,d) = c t := by
    obtain ⟨hd, hu, hz⟩ := ha t
    refine column_control hc hx (hn t) ?_ ?_ ?_
    · unfold M
      rw [test_block, hd, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ((isUnit_transpose _).mpr hA)),
        Matrix.one_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hB)]
    · intro i hi hne
      unfold M
      rw [test_block, hu i hi hne]
      exact (((isUnit_transpose _).mpr hA).mul (move_unit _)).mul hB
    intro i hi j hj' hne
    unfold M
    rw [test_block, hz i hi j hj' hne, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨h₁, h₁', h₁''⟩ := hh false
  obtain ⟨h₂, h₂', h₂''⟩ := hh true
  have hh' := mixed_isolated hp h₁ h₂ h₁' h₂' h₁'' (by rw [h₂'']; exact hα)
  exact ⟨a, by simpa only [M, which, Bool.false_eq_true, ite_false, ite_true, map_one] using hh'⟩

end Shunkov
