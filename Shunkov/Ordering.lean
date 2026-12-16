module
public import Shunkov.Realize
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A cut always has room on one side

Order by copies first. With 2h+1 copies, one of the two ends of
the order contains at least h unused copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

variable {ι H : Type} {h m n : ℕ}

def initial (r : ι ≃ Fin n) (l : ℕ) : Set ι := {z | (r z).val < l}

theorem initial_all (r : ι ≃ Fin n) {l : ℕ} (h : n ≤ l) : initial r l = Set.univ :=
  Set.eq_univ_of_forall (fun i => lt_of_lt_of_le (r i).isLt h)

def order (e : H ≃ Fin h) : H × Fin m ≃ Fin (m*h) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) e)).trans finProdFinEquiv

theorem order_val (e : H ≃ Fin h) (x : H) (i : Fin m) :
    (order e (x,i)).val = (e x).val + h*i.val := rfl

theorem order_lt (e : H ≃ Fin h) (x y : H) {i j : Fin m} (hij : i < j) :
    (order e (x,i)).val < (order e (y,j)).val := by
  rw [order_val, order_val]
  have hx := (e x).isLt
  have hh := Nat.mul_le_mul_left h (show i.val + 1 ≤ j.val from hij)
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

abbrev width (h : ℕ) := 2*h + 1

def prior (e : ι ≃ Fin n) (i : ι) := initial e (e i).val

theorem mem_prior {e : ι ≃ Fin n} {i j : ι} : j ∈ prior e i ↔ e j < e i := Iff.rfl

theorem through_eq (e : ι ≃ Fin n) (i : ι) : insert i (prior e i) = initial e ((e i).val + 1) := by
  ext j
  rw [Set.mem_insert_iff, mem_prior]
  change j = i ∨ e j < e i ↔ (e j).val < (e i).val + 1
  rw [Nat.lt_succ_iff, ← Fin.le_def, le_iff_eq_or_lt, e.apply_eq_iff_eq]


theorem room (e : H ≃ Fin h) (x : H) (d : Fin (width h)) :
    let s := prior (order e) (x,d)
    (∃ J, Cut s d J ∧ Spare J H) ∨ ∃ J, Cut (insert (x,d) s)ᶜ d J ∧ Spare J H := by
  by_cases hle : d.val ≤ h
  · left
    refine ⟨{i | i ≤ d}, ⟨le_refl d, ?_⟩, ?_⟩
    · intro y i
      constructor
      · intro hi
        exact le_of_not_gt (fun hdi => (order_lt e x y hdi).not_gt hi)
      intro hi hn
      exact order_lt e y x (lt_of_le_of_ne hi hn)
    let f (z : H) : Fin (width h) := ⟨h + 1 + (e z).val, by unfold width; omega⟩
    have hf : Function.Injective f := by
      intro a b he
      exact e.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
    exact ⟨⟨f, hf⟩, fun z => not_le.mpr (show d.val < h + 1 + (e z).val by omega)⟩
  right
  refine ⟨{i | d ≤ i}, ⟨le_refl d, ?_⟩, ?_⟩
  · intro y i
    constructor
    · intro hi
      exact le_of_not_gt (fun hid => hi (Set.mem_insert_of_mem _ (order_lt e y x hid)))
    intro hi hn
    rw [Set.mem_compl_iff, through_eq]
    exact not_lt_of_ge (Nat.succ_le_of_lt (order_lt e x y (lt_of_le_of_ne hi (Ne.symm hn))))
  let f (z : H) : Fin (width h) := ⟨(e z).val, by unfold width; omega⟩
  have hf : Function.Injective f := by
    intro a b he
    exact e.injective (Fin.ext (congrArg (@Fin.val (width h)) he))
  exact ⟨⟨f,hf⟩, fun z => not_le.mpr (show (e z).val < d.val by omega)⟩

end Shunkov
