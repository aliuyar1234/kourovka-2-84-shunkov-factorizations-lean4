module
public import Shunkov.Amplify
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite linear extension for an arbitrary prime

Choose the dimension first, then a sufficiently large finite field.
If g is already covered the original group suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem moved_scalar (k : Type) [Field k] [Fintype k] (hk : p < Fintype.card k) :
    ∃ a : k, a^p ≠ a := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_natDegree_lt_card (X^p - X : k[X])
    (X_pow_sub_X_ne_zero hp)
    (by simpa only [natDegree_X_pow_sub_X hp, Cardinal.mk_fintype, Nat.cast_lt] using hk)
  exact ⟨a, by simpa [sub_ne_zero] using ha⟩

theorem finite_extension {H : Type} [Group H] [Finite H] {P Q : Subgroup H}
    (hp : IsPGroup p P) (hq : IsPGroup p Q) (hs : Apart P Q) (g : H) :
    Weak p P Q g := by
  classical
  by_cases hg : Covered P Q g
  · have hd : Disjoint P Q :=
      Subgroup.disjoint_def.mpr fun {_} ha hb => hs (g := 1) ha hb (by simp)
    exact ⟨H, inferInstance, inferInstance, MonoidHom.id _, Function.injective_id,
      P, Q, hp, hq, hd, rfl, by simp, hg⟩
  have hmiss : Miss P Q g := fun a ha b hb he => hg ⟨a,ha,b,hb,he⟩
  let _ := Fintype.ofFinite H
  let n := needed H p (Fintype.card H) + p + 1
  let k := GaloisField p n
  let _ := Fintype.ofFinite k
  have he : Fintype.card k = p^n :=
    (Nat.card_eq_fintype_card (α := k)).symm.trans (GaloisField.card p n (Nat.succ_ne_zero _))
  have hk : p ∣ Fintype.card k := by rw [he]; exact dvd_pow_self _ (Nat.succ_ne_zero _)
  have hc : n < Fintype.card k := by rw [he]; exact Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
  have hk' : p < Fintype.card k := lt_trans (by unfold n; omega) hc
  obtain ⟨α,hα⟩ := moved_scalar k hk'
  obtain ⟨U, W, i, j, hj, hU, hW, hh, hd⟩ :=
    good_bases hk hα (lt_trans (by unfold n; omega) hc) hp hq hs hmiss
  obtain ⟨f, hf⟩ := prepare (Fact.out (p := p.Prime)).pos g copies_inj hU hW hh hj hd
  exact amplify hf (Nat.sub_add_cancel hk'.le) ⟨0,Nat.sub_pos_of_lt hk'⟩

end Shunkov
