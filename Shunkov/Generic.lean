module
public import Shunkov.Windows
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Simultaneous nonvanishing

All choices will be made over one sufficiently large finite field.
Two witnesses can be combined on the affine line joining them. We only
need a uniform degree estimate on the restrictions to such lines.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Polynomial Matrix

variable {k D ι : Type} [Field k] {m n : ℕ}

structure Lines (k D : Type) [Field k] where
  line : D → D → k → D
  start : ∀ a b, line a b 0 = a
  finish : ∀ a b, line a b 1 = b

structure Viable (L : Lines k D) (n : ℕ) (p : D → Prop) : Prop where
  witness : ∃ a, p a
  along : ∀ a b, ∃ f : k[X], f.natDegree ≤ n ∧ ∀ t, p (L.line a b t) ↔ f.eval t ≠ 0

namespace Viable

variable {L : Lines k D} {p q : D → Prop}

theorem conj [Fintype k] (h : Viable L m p) (h' : Viable L n q)
    (hc : m + n < Fintype.card k) : Viable L (m+n) (fun x => p x ∧ q x) := by
  have pair (a b : D) : ∃ f : k[X], f.natDegree ≤ m + n ∧
      ∀ t, (p (L.line a b t) ∧ q (L.line a b t)) ↔ f.eval t ≠ 0 := by
    obtain ⟨f, hf, he⟩ := h.along a b
    obtain ⟨g, hg, he'⟩ := h'.along a b
    exact ⟨f*g, (natDegree_mul_le.trans (Nat.add_le_add hf hg)), fun t => by
      rw [eval_mul, mul_ne_zero_iff, he, he']⟩
  refine ⟨?_, pair⟩
  obtain ⟨a, ha⟩ := h.witness
  obtain ⟨b, hb⟩ := h'.witness
  obtain ⟨f, hf, he⟩ := h.along a b
  obtain ⟨g, hg, he'⟩ := h'.along a b
  have hf0 : f ≠ 0 := fun h0 => (he 0).mp (by rwa [L.start]) (by rw [h0, eval_zero])
  have hg1 : g ≠ 0 := fun h0 => (he' 1).mp (by rwa [L.finish]) (by rw [h0, eval_zero])
  have hd : (f*g).natDegree < Fintype.card k :=
    lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hf hg)) hc
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card (f*g) (mul_ne_zero hf0 hg1)
    (by simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hd)
  rw [eval_mul, mul_ne_zero_iff] at ht
  exact ⟨_, (he t).mpr ht.1, (he' t).mpr ht.2⟩

theorem all [Fintype k] [Fintype ι] [Nonempty D] {p : ι → D → Prop}
    (h : ∀ i, Viable L n (p i)) (hc : Fintype.card ι * n < Fintype.card k) :
    Viable L (Fintype.card ι * n) (fun x => ∀ i, p i x) := by
  classical
  have hh (s : Finset ι) : Viable L (s.card * n) (fun x => ∀ i ∈ s, p i x) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨Classical.arbitrary D, by simp⟩, fun a b => ⟨1, by simp, by simp⟩⟩
    | @insert i s hi ih =>
      have hd : n + s.card * n < Fintype.card k := by
        have hle := Nat.mul_le_mul_right n (Finset.card_le_univ (insert i s))
        rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm] at hle
        exact lt_of_le_of_lt hle hc
      simpa only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm (s.card * n),
        Finset.forall_mem_insert] using (h i).conj ih hd
  simpa using hh Finset.univ

end Viable

/-- A polynomial of bounded degree representing a scalar function on the line. -/
def Path (n : ℕ) (f : k → k) : Prop :=
  ∃ p : k[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t

namespace Path

variable {f g : k → k}

theorem const (a : k) : Path 0 (fun _ => a) := ⟨C a, by simp, by simp⟩

theorem linear (a b : k) : Path 1 (fun t => (1-t)*a + t*b) := by
  refine ⟨(1-X) * C a + X * C b, (natDegree_add_le _ _).trans (max_le ?_ ?_),
    by intro t; simp; exact mul_comm _ _⟩
  · exact natDegree_mul_le.trans (by
      rw [natDegree_C, Nat.add_zero]
      exact (natDegree_sub_le _ _).trans (by simp))
  exact natDegree_mul_le.trans (by simp)

theorem sub (hf : Path n f) (hg : Path n g) : Path n (fun t => f t - g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, he'⟩ := hg
  exact ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), fun t => by rw [eval_sub, he, he']⟩

theorem mul (hf : Path m f) (hg : Path n g) : Path (m+n) (fun t => f t * g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, he'⟩ := hg
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by rw [eval_mul, he, he']⟩

theorem sum [Fintype ι] {f : k → ι → k} (h : ∀ i, Path n (fun t => f t i)) :
    Path n (fun t => ∑ i, f t i) := by
  choose p hp he using h
  exact ⟨∑ i, p i, natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i), fun t => by
    simp [eval_finsetSum, he]⟩

end Path

def MatrixPath (n : ℕ) (M : k → Matrix ι ι k) : Prop :=
  ∀ i j, Path n (fun t => M t i j)

namespace MatrixPath

variable {A B : k → Matrix ι ι k}

theorem const (a : Matrix ι ι k) : MatrixPath 0 (fun _ => a) :=
  fun i j => Path.const (a i j)

theorem transpose (ha : MatrixPath n A) : MatrixPath n (fun t => (A t)ᵀ) :=
  fun i j => ha j i

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mul (ha : MatrixPath m A) (hb : MatrixPath n B) :
    MatrixPath (m+n) (fun t => A t * B t) := by
  intro i j
  exact Path.sum (f := fun t l => A t i l * B t l j) (fun l => (ha i l).mul (hb l j))

theorem windowed (ha : MatrixPath n A) (s : Set ι) :
    MatrixPath n (fun t => window s (A t)) := by
  have hb : MatrixPath n (fun t => mask s * A t * mask s) := by
    simpa only [zero_add, add_zero] using ((const (mask s)).mul ha).mul (const (mask s))
  intro i j
  obtain ⟨p, hp, he⟩ := hb i j
  refine ⟨p + C (mask sᶜ i j), (natDegree_add_le _ _).trans (max_le hp (by simp)), fun t => ?_⟩
  rw [eval_add, eval_C, he]
  rfl

theorem det (ha : MatrixPath n A) : Path (Fintype.card ι * n) (fun t => (A t).det) := by
  choose p hp he using ha
  let M := Matrix.of p
  refine ⟨M.det, ?_, fun t => ?_⟩
  · rw [det_apply]
    apply natDegree_sum_le_of_forall_le
    intro g _
    have hb : (∏ i, M (g i) i).natDegree ≤ Fintype.card ι * n := by
      apply (natDegree_prod_le _ _).trans
      simpa using Finset.sum_le_card_nsmul Finset.univ
        (fun i => (M (g i) i).natDegree) n (fun i _ => hp (g i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
    · rwa [h, one_smul]
    rwa [h, Units.neg_smul, one_smul, natDegree_neg]
  have h : (evalRingHom t).mapMatrix M = A t := by
    ext i j
    exact he i j t
  change (evalRingHom t) M.det = _
  rw [RingHom.map_det, h]

end MatrixPath

theorem viable_clear [Fintype ι] [DecidableEq ι] {L : Lines k D} {s : Set ι}
    {M : D → Matrix ι ι k} (h : ∃ a, Clear s (M a))
    (ha : ∀ a b, MatrixPath n (fun t => M (L.line a b t))) :
    Viable L (Fintype.card ι * n) (fun a => Clear s (M a)) := by
  refine ⟨h, fun a b => ?_⟩
  obtain ⟨p, hp, he⟩ := ((ha a b).windowed s).det
  exact ⟨p, hp, fun t => by rw [he, Clear, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]⟩

end Shunkov
