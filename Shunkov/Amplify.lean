module
public import Shunkov.BlockOrder
public import Shunkov.Shears
public import Shunkov.Weak

/-!
# Amplification and the finite overgroup

One copy is twisted by Frobenius. Inside each block the change of
basis comes from the explicit rank-one factorization. The lower
and upper unitriangular groups now have the required properties.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix

variable {ι H k : Type} [Group H] [Fintype ι] [DecidableEq ι] [Field k] [Fintype k]
  {n p m : ℕ} [Fact p.Prime] [CharP k p] {e : ι ≃ Fin n} {P Q : Subgroup H} {g : H}

theorem extension_of_triangular {f : H →* Matrix ι ι k} (hf : Function.Injective f)
    (hP : ∀ a ∈ P, Lower e (f a)) (hQ : ∀ a ∈ Q, Upper e (f a))
    (ht : ∀ a, Down e (f a) → a ∈ P)
    {A B : Matrix ι ι k} (he : f g = A * B) (ha : Lower e A) (hb : Upper e B) :
    Weak p P Q g := by
  refine ⟨(Matrix ι ι k)ˣ, inferInstance, inferInstance, f.toHomUnits,
    fun _ _ h => hf (congrArg Units.val h), bottomGroup e k, topGroup e k,
    lower_p p _, upper_p p _, opposite_groups _ _, ?_, ?_, ?_⟩
  · ext a
    change Lower e (f a) ↔ _
    exact ⟨fun h => ht a h.1, hP a⟩
  · rintro _ ⟨a, ha', rfl⟩
    exact hQ a ha'
  exact ⟨ha.unit.unit, ha, hb.unit.unit, hb, Units.ext he.symm⟩

theorem amplify {f : H →* Matrix ι ι k} (h : Prepared p e P Q g f)
    (hm : m+p = Fintype.card k) (l : Fin m) : Weak p P Q g := by
  obtain ⟨hf, hp, hq, ht, A, B, he, ha, hb, hd⟩ := h
  let S (i : ι) := Shear.eigen l (A i i)
  let τ (x : Fin m) : k →+* k := if x = l then frobenius k p else RingHom.id k
  have hh (i : ι) := Shear.conjugate l (Fact.out (p := p.Prime)).pos hm (hd i)
  have hs : ∀ i, IsUnit (S i) := fun i => (hh i).1
  have hu (i : ι) : diagonal (fun x => τ x (A i i)) = Shear.spectrum l p (A i i) := by
    unfold Shear.spectrum
    congr 1
    ext x
    by_cases h : x = l <;> simp [τ, h, frobenius_def]
  obtain ⟨L, R, hLR, hl, hr⟩ := pack_split τ hs ha
    (fun i => Shear.low (A i i)) (fun i => Shear.high (A i i))
    (fun i => by rw [hu]; exact (hh i).2)
  let _ : Nonempty (Fin m) := ⟨l⟩
  obtain ⟨r, hinj, hr'⟩ := pack_rep τ hs hf
  refine extension_of_triangular hinj ?_ ?_ ?_ (A := L) (B := R * pack S τ B) ?_
    hl (hr.mul (pack_upper τ hs hb))
  · intro a h'
    rw [hr']
    exact pack_lower τ hs (hp a h')
  · intro a h'
    rw [hr']
    exact pack_upper τ hs (hq a h')
  · intro a h'
    rw [hr'] at h'
    exact ht a (pack_reflect τ hs l h')
  rw [hr', he, pack_mul τ hs, hLR, Matrix.mul_assoc]

end Shunkov
