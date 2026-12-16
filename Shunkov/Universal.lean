module
public import Shunkov.Tower

/-!
# A universal subgroup disjoint from all conjugates of the factors

The third column has the finite extension property. An increasing
exhaustion by finite subgroups gives the embedding of any countable
locally finite group.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

def ExtendsFinite (K : Type) [Group K] : Prop :=
  ∀ (I J : Type) [Group I] [Group J] [Finite I] [Finite J]
    (f : I →* K) (g : I →* J), Function.Injective f → Function.Injective g →
      ∃ j : J →* K, Function.Injective j ∧ ∀ a, j (g a) = f a

namespace Tower

variable {p : ℕ} (C : Tower p)

/-- Lift a finite embedding into the third column to one sufficiently late stage. -/
theorem finite_stage {I : Type} [Group I] [Finite I] (f : I →* C.third.union)
    (hf : Function.Injective f) (n : ℕ) :
    ∃ (m : ℕ) (_ : n ≤ m) (t : I →* (C.node m).G), Function.Injective t ∧
      (∀ a, t a ∈ (C.node m).K) ∧ ∀ a, C.put m (t a) = (f a).val := by
  classical
  have hw (a : I) := C.third.mem.mp (f a).property
  choose i x hx he using hw
  let : Fintype I := Fintype.ofFinite I
  let k := Finset.univ.sup i
  have hk (a : I) : i a ≤ k := Finset.le_sup (f := i) (Finset.mem_univ a)
  let m := max n k
  have hm (a : I) : i a ≤ m := (hk a).trans (le_max_right _ _)
  let v (a : I) := C.arrow (i a) m (hm a) (x a)
  have hv (a : I) : C.put m (v a) = (f a).val := (C.move (hm a) _).trans (he a)
  let t : I →* (C.node m).G := {
    toFun := v
    map_one' := C.put_inj m (by rw [hv, map_one, map_one]; rfl)
    map_mul' := fun a b => C.put_inj m (by rw [hv, map_mul, map_mul, hv, hv]; rfl) }
  refine ⟨m, le_max_left _ _, t, ?_, fun a => C.third.inc (hm a) (hx a), hv⟩
  intro a b hab
  exact hf (Subtype.ext ((hv a).symm.trans ((congrArg (C.put m) hab).trans (hv b))))

theorem extension : ExtendsFinite C.third.union := by
  intro I J _ _ _ _ f g hf hg
  obtain ⟨m, hm, t, ht, hK, he⟩ := C.finite_stage f hf (Nat.card J)
  obtain ⟨j, hj, hjK, heq⟩ := C.room m I J hm t g ht hg hK
  let j' := ((C.put (m+1)).comp j).codRestrict C.third.union
    (fun b => C.third.put_mem (i := m+1) (hjK b))
  refine ⟨j', fun _ _ h => hj (C.put_inj _ (congrArg Subtype.val h)), ?_⟩
  intro a
  apply Subtype.ext
  change C.put (m+1) (j (g a)) = _
  rw [heq, next, he]

end Tower

variable {K H : Type} [Group K] [Group H]

/-- Compatible embeddings on the members of an exhaustion give one embedding. -/
theorem assemble (L : ℕ → Subgroup H) (hL : Monotone L)
    (h : ∀ a, ∃ n, a ∈ L n) (f : ∀ n, L n →* K) (hf : ∀ n, Function.Injective (f n))
    (hs : ∀ n x, f (n+1) (Subgroup.inclusion (hL (Nat.le_succ n)) x) = f n x) :
    ∃ F : H →* K, Function.Injective F := by
  choose i hi using h
  let v (x : H) := f (i x) ⟨x, hi x⟩
  have hv (x : H) (n : ℕ) (hn : i x ≤ n) :
      f n ⟨x, hL hn (hi x)⟩ = v x := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      exact (hs n ⟨x, hL le (hi x)⟩).trans ih
  have ho : v 1 = 1 := (map_one (f (i 1)))
  have hm (x y : H) : v (x * y) = v x * v y := by
    let m := max (max (i x) (i y)) (i (x * y))
    have hx : i x ≤ m := (le_max_left _ _).trans (le_max_left _ _)
    have hy : i y ≤ m := (le_max_right _ _).trans (le_max_left _ _)
    have hz : i (x * y) ≤ m := le_max_right _ _
    rw [← hv _ _ hz, ← hv _ _ hx, ← hv _ _ hy, ← map_mul]
    rfl
  refine ⟨⟨⟨v, ho⟩, hm⟩, ?_⟩
  intro x y he
  change v x = v y at he
  rw [← hv x _ (le_max_left _ (i y)), ← hv y _ (le_max_right (i x) _)] at he
  exact congrArg Subtype.val (hf _ he)

theorem ExtendsFinite.universal (hK : ExtendsFinite K) [Countable H]
    (hH : ∀ L : Subgroup H, L.FG → Finite L) :
    ∃ f : H →* K, Function.Injective f := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat H
  let L (n : ℕ) := Subgroup.closure (e '' Set.Iio n)
  have fin (n : ℕ) : Finite (L n) :=
    hH _ ((Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_Iio n).image e⟩)
  have hL : Monotone L := fun _ _ h =>
    Subgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have hall (x : H) : ∃ n, x ∈ L n := by
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n+1, Subgroup.subset_closure ⟨n, Nat.lt_succ_self n, rfl⟩⟩
  let S (n : ℕ) := {f : L n →* K // Function.Injective f}
  have start : Nonempty (S 0) := by
    have hz : L 0 = ⊥ := by simp [L]
    have hsub : Subsingleton (L 0) := by rw [hz]; infer_instance
    exact ⟨⟨1, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  have grow' (n : ℕ) (s : S n) : ∃ t : S (n+1),
      ∀ a, t.val (Subgroup.inclusion (hL (Nat.le_succ n)) a) = s.val a := by
    obtain ⟨j, hj, heq⟩ := hK (L n) (L (n+1)) s.val
      (Subgroup.inclusion (hL (Nat.le_succ n))) s.property (Subgroup.inclusion_injective _)
    exact ⟨⟨j, hj⟩, heq⟩
  let F : ∀ n, S n := Nat.rec (motive := S) (Classical.choice start)
    (fun n s => (grow' n s).choose)
  exact assemble L hL hall (fun n => (F n).val) (fun n => (F n).property)
    (fun n => (grow' n (F n)).choose_spec)

end Shunkov
