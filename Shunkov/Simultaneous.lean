module
public import Shunkov.Detection

/-!
# Simultaneous tests in the regular module

For a fixed pair of bases, one pair of equivariant maps works for
all successive pivots. The maps may mix the copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {H k : Type} [Group H] [Fintype H] [DecidableEq H] [Field k] [Fintype k]
  {P Q : Subgroup H} {A B : Matrix H H k} {h p : ℕ} {g : H} {α : k}

def needed (H : Type) [Fintype H] (p h : ℕ) : ℕ :=
  let n := Fintype.card (H × Fin (width h))
  let d := n * 2
  cost p d + (d+d) + (n * cost p d + Fintype.card H * 2)

theorem one_position (e : H ≃ Fin h) (hs : Apart P Q) (hg : Miss P Q g)
    (hA : IsUnit A) (hB : IsUnit B) (hp : 0 < p) (hα : α^p ≠ α)
    (hc : needed H p h < Fintype.card k) (z : H × Fin (width h)) :
    let s := prior (order e) z
    ∃ a : Pair k (copies H (Fin (width h))) P Q,
      Mixed p s (insert z s) (a.test (stacked _ A) (stacked _ B) 1)
        (a.test (stacked _ A) (stacked _ B) (copies H _ g)) := by
  obtain ⟨x, d⟩ := z
  let s := prior (order e) (x,d)
  have hz : (x,d) ∉ s := mem_prior.not.mpr (lt_irrefl _)
  rcases room e x d with ⟨J, hd, hj⟩ | ⟨J, hd, hj⟩
  · exact realize hs hg hd hj hA hB hp hα hz
  refine Pair.by_complement (stacked_unit hA) (stacked_unit hB)
    ((Nat.le_add_right _ _).trans_lt hc) ?_
  have he : sᶜ = insert (x,d) (insert (x,d) s)ᶜ := by
    ext y
    by_cases h : y = (x,d) <;> simp [h,hz]
  change ∃ _, Mixed _ _ sᶜ _ _
  rw [dual_stacked hA, dual_stacked hB, he]
  exact realize hs hg hd hj (unit_dual hA) (unit_dual hB) hp hα
    (show (x,d) ∉ (insert (x,d) s)ᶜ by simp)

theorem simultaneous (e : H ≃ Fin h) (hs : Apart P Q) (hg : Miss P Q g)
    (hA : IsUnit A) (hB : IsUnit B) (hp : 0 < p) (hα : α^p ≠ α)
    (hc : needed H p h < Fintype.card k) (i : Fin (width h)) (j : H × Fin (width h)) :
    ∃ a : Pair k (copies H (Fin (width h))) P Q,
      (∀ z, let s := prior (order e) z
            Mixed p s (insert z s) (a.test (stacked _ A) (stacked _ B) 1)
              (a.test (stacked _ A) (stacked _ B) (copies H _ g))) ∧
      (∀ u ∉ P, Detect (a.left * stacked _ A) (copies H _ u) (1,i) j) := by
  let Z := H × Fin (width h)
  let d := Fintype.card Z * 2
  let L := Pair k (copies H (Fin (width h))) P Q
  let r (z : Z) (a : L) :=
    let s := prior (order e) z
    Mixed p s (insert z s) (a.test (stacked _ A) (stacked _ B) 1)
      (a.test (stacked _ A) (stacked _ B) (copies H _ g))
  let q (u : H) (a : L) := u ∉ P → Detect (a.left * stacked _ A) (copies H _ u) (1,i) j
  change cost p d + (d+d) + (Fintype.card Z * cost p d + Fintype.card H * 2) <
    Fintype.card k at hc
  have hr : ∀ z, Viable Pair.lines (cost p d) (r z) :=
    fun z => Pair.mixed (one_position e hs hg hA hB hp hα hc z)
  have hq : ∀ u, Viable Pair.lines 2 (q u) :=
    fun u => detect_viable (stacked_unit hA) i j u
  exact ((Viable.all hr (by omega)).conj (Viable.all hq (by omega)) (by omega)).witness

end Shunkov
