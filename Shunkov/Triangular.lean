module
public import Shunkov.Ordering
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bases adapted to finite p-groups

A proper invariant subspace over a finite field of characteristic p has
a nonzero fixed coset. Add one representative at a time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix Module Submodule

variable {H k V ι : Type} [Group H] [Field k]
  [AddCommGroup V] [Module k V] {n l : ℕ}

variable {p : ℕ} [Fact p.Prime]

theorem fixed_coset [Fintype k] [Finite V] [FiniteDimensional k V]
    (hk : p ∣ Fintype.card k) (h : IsPGroup p H) (ρ : H →* (V ≃ₗ[k] V))
    {U : Submodule k V} (hu : finrank k U < finrank k V)
    (hi : ∀ a : H, ∀ v ∈ U, ρ a v ∈ U) :
    ∃ v, v ∉ U ∧ ∀ a : H, ρ a v - v ∈ U := by
  let f (a : H) := U.mapQ U (ρ a).toLinearMap (fun _ hx => hi a _ hx)
  let act : MulAction H (V ⧸ U) := {
    smul := fun a => f a
    one_smul := by
      intro x
      obtain ⟨v, rfl⟩ := U.mkQ_surjective x
      change Submodule.Quotient.mk (ρ 1 v) = Submodule.Quotient.mk v
      rw [map_one]
      rfl
    mul_smul := by
      intro a b x
      obtain ⟨v, rfl⟩ := U.mkQ_surjective x
      change Submodule.Quotient.mk (ρ (a*b) v) = Submodule.Quotient.mk (ρ a (ρ b v))
      rw [map_mul]
      rfl }
  let _ : Finite (V ⧸ U) := Finite.of_surjective _ U.mkQ_surjective
  let _ := Fintype.ofFinite (V ⧸ U)
  have hc : p ∣ Nat.card (V ⧸ U) := by
    have := U.finrank_quotient_add_finrank
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k)]
    exact dvd_pow hk (by omega)
  have hz : (0 : V ⧸ U) ∈ MulAction.fixedPoints H (V ⧸ U) := fun a => map_zero (f a)
  obtain ⟨x, hx, hn⟩ := h.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hc hz
  obtain ⟨v, rfl⟩ := U.mkQ_surjective x
  exact ⟨v, fun hv => hn ((Submodule.Quotient.mk_eq_zero U).mpr hv).symm,
    fun a => (Submodule.Quotient.eq U).mp (hx a)⟩

theorem initial_mono (e : ι ≃ Fin n) : Monotone (initial e) :=
  fun _ _ h _ hx => lt_of_lt_of_le hx h

theorem initial_succ (e : ι ≃ Fin n) (hl : l < n) :
    initial e (l+1) = insert (e.symm ⟨l,hl⟩) (initial e l) := by
  ext i
  simp only [initial, Set.mem_ofPred, Set.mem_insert_iff, Equiv.eq_symm_apply, Fin.ext_iff]
  omega

def flagSpan (k : Type) [Field k] [Module k V] (e : ι ≃ Fin n)
    (b : ι → V) (l : ℕ) : Submodule k V := span k (b '' initial e l)

theorem flagSpan_mono (e : ι ≃ Fin n) (b : ι → V) : Monotone (flagSpan k e b) :=
  fun _ _ h => span_mono (Set.image_mono (initial_mono e h))

theorem adapted_vectors [Fintype k] [Finite V] [FiniteDimensional k V]
    (hk : p ∣ Fintype.card k) (h : IsPGroup p H) (ρ : H →* (V ≃ₗ[k] V))
    (e : ι ≃ Fin n) (hn : n = finrank k V) (hl : l ≤ n) :
    ∃ b : ι → V, finrank k (flagSpan k e b l) = l ∧
      ∀ a i, i ∈ initial e l → ρ a (b i) - b i ∈ flagSpan k e b (e i).val := by
  classical
  induction l with
  | zero =>
    have he : initial e 0 = ∅ := Set.eq_empty_of_forall_notMem fun _ => Nat.not_lt_zero _
    exact ⟨0, by rw [flagSpan, he, Set.image_empty, span_empty, finrank_bot], by simp [he]⟩
  | succ l ih =>
    obtain ⟨b, hb, ha⟩ := ih (by omega)
    have hi (a : H) : flagSpan k e b l ≤ (flagSpan k e b l).comap (ρ a).toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change ρ a (b i) ∈ flagSpan k e b l
      have hh := flagSpan_mono (k := k) e b (le_of_lt (show (e i).val < l from hi)) (ha a i hi)
      exact sub_add_cancel (ρ a (b i)) (b i) ▸ (flagSpan k e b l).add_mem hh (subset_span ⟨i, hi, rfl⟩)
    obtain ⟨v, hv, he⟩ := fixed_coset hk h ρ (U := flagSpan k e b l)
      (by omega) (fun a _ h' => hi a h')
    let j := e.symm ⟨l,hl⟩
    let c := Function.update b j v
    have hj : (e j).val = l := by simp [j]
    have hc : c j = v := Function.update_self _ _ _
    have hb' (i : ι) (hi : i ∈ initial e l) : c i = b i := by
      have ha' : (e i).val < l := hi
      exact Function.update_of_ne (by rintro rfl; omega) _ _
    have hh (t : ℕ) (ht : t ≤ l) : flagSpan k e c t = flagSpan k e b t :=
      congrArg (span k) (Set.image_congr (fun i hi => hb' i (initial_mono e ht hi)))
    refine ⟨c, ?_, ?_⟩
    · have hstep : flagSpan k e c (l+1) = flagSpan k e c l ⊔ k ∙ c j := by
        rw [flagSpan, initial_succ e hl, Set.image_insert_eq, span_insert, sup_comm]
        rfl
      rw [hstep, hh l le_rfl, hc, finrank_sup_span_singleton hv, hb]
    intro a i hi'
    rw [initial_succ e hl, Set.mem_insert_iff] at hi'
    rcases hi' with hji | hi'
    · change i = j at hji
      subst i
      rw [hc, hj, hh l le_rfl]
      exact he a
    rw [hb' i hi', hh _ (le_of_lt (show (e i).val < l from hi'))]
    exact ha a i hi'



def Adapted (ρ : H →* Equiv.Perm ι) (P : Subgroup H) (e : ι ≃ Fin n) (A : Matrix ι ι k) :
    Prop := ∀ p ∈ P, ∀ i, permute k k ρ p (A.col i) - A.col i ∈ flagSpan k e A.col (e i).val

theorem triangular [Fintype ι] [DecidableEq ι] [Fintype k] {P : Subgroup H}
    (hk : p ∣ Fintype.card k) (hp : IsPGroup p P)
    (ρ : H →* Equiv.Perm ι) (e : ι ≃ Fin (Fintype.card ι)) :
    ∃ A : Matrix ι ι k, IsUnit A ∧ Adapted ρ P e A := by
  obtain ⟨b, hb, ha⟩ := adapted_vectors hk hp ((permute k k ρ).comp P.subtype) e
    (Module.finrank_pi k).symm le_rfl
  let A : Matrix ι ι k := Matrix.of (fun i j => b j i)
  have he : A.col = b := rfl
  refine ⟨A, ?_, fun p h i => ?_⟩
  · have hh : flagSpan k e b (Fintype.card ι) = ⊤ :=
      eq_top_of_finrank_eq (hb.trans (Module.finrank_pi k).symm)
    rw [flagSpan, initial_all e le_rfl, Set.image_univ, ← he, ← range_mulVecLin] at hh
    exact mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hh)
  exact ha ⟨p,h⟩ i (e i).isLt

end Shunkov
