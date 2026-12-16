module
public import Shunkov.Triangular
public import Shunkov.Simultaneous

/-!
# Transporting adapted bases

The first transfer includes each copy separately. The second applies
an equivariant map, which can mix the copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

open Matrix Module Submodule

variable {H k ι V W : Type} [Group H] [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {n m : ℕ}

theorem forward {e : ι ≃ Fin n} {b : ι → V} {U : Submodule k W}
    (f : V →ₗ[k] W) {l : ℕ} (h : ∀ i ∈ initial e l, f (b i) ∈ U) :
    flagSpan k e b l ≤ U.comap f := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

theorem flagSpan_mem {e : ι ≃ Fin n} {b : ι → V} {l : ℕ} {i : ι} (h : i ∈ initial e l) :
    b i ∈ flagSpan k e b l := subset_span ⟨i, h, rfl⟩

variable {ρ : H →* Equiv.Perm ι} {P Q : Subgroup H}

def slot (k : Type) [Field k] (i : Fin m) : (H → k) →ₗ[k] H × Fin m → k where
  toFun v u := if u.2 = i then v u.1 else 0
  map_add' v w := by ext ⟨x,j⟩; by_cases h : j = i <;> simp [h]
  map_smul' c v := by ext ⟨x,j⟩; by_cases h : j = i <;> simp [h]

def translations (H : Type) [Group H] : H →* Equiv.Perm H where
  toFun g := Equiv.mulLeft g
  map_one' := Equiv.Perm.ext (fun x => one_mul x)
  map_mul' a b := Equiv.Perm.ext (fun x => mul_assoc a b x)

omit [Group H] in
theorem slot_col (A : Matrix H H k) (x : H) (i : Fin m) :
    slot k i (A.col x) = (stacked (Fin m) A).col (x,i) := rfl

theorem slot_action (v : H → k) (i : Fin m) (p : H) :
    slot k i (permute k k (translations H) p v) =
      permute k k (copies H (Fin m)) p (slot k i v) := rfl

theorem Adapted.stack {e : H ≃ Fin n} {A : Matrix H H k}
    (ha : Adapted (translations H) P e A) :
    Adapted (copies H (Fin m)) P (order e) (stacked _ A) := by
  rintro p hp ⟨x,i⟩
  let U := flagSpan k (order e) (stacked (Fin m) A).col (order e (x,i)).val
  have hh : flagSpan k e A.col (e x).val ≤ U.comap (slot k i) := by
    apply forward
    intro y hy
    rw [slot_col]
    exact flagSpan_mem (show (y,i) ∈ initial (order e) (order e (x,i)).val from
      Nat.add_lt_add_right (show (e y).val < (e x).val from hy) _)
  have he := hh (ha p hp x)
  rw [Submodule.mem_comap, map_sub, slot_action, slot_col] at he
  exact he

variable [Fintype ι] [DecidableEq ι] {e : ι ≃ Fin n} {A T : Matrix ι ι k}

omit [DecidableEq ι] in
theorem apply_col (A T : Matrix ι ι k) (i : ι) :
    T.mulVecLin (A.col i) = (T*A).col i := rfl

theorem Adapted.apply {A T : Matrix ι ι k} (ha : Adapted ρ P e A) (ht : Respects ρ P T) :
    Adapted ρ P e (T*A) := by
  intro p hp i
  have hmap : flagSpan k e A.col (e i).val ≤
      (flagSpan k e (T*A).col (e i).val).comap T.mulVecLin := by
    apply forward
    intro j hj
    rw [apply_col]
    exact flagSpan_mem hj
  have he := hmap (ha p hp i)
  rw [Submodule.mem_comap, map_sub, apply_col, mulVecLin_apply, ← move_action k ρ,
    mulVec_mulVec, ← respects_iff.mp ht p hp, ← mulVec_mulVec, move_action k ρ,
    show T *ᵥ A.col i = (T*A).col i from rfl] at he
  exact he

variable [Fintype H] [DecidableEq H] [Fintype k]

theorem good_bases {p : ℕ} [Fact p.Prime] {g : H} {α : k}
    (hk : p ∣ Fintype.card k) (hα : α^p ≠ α)
    (hc : needed H p (Fintype.card H) < Fintype.card k)
    (hp : IsPGroup p P) (hq : IsPGroup p Q) (hs : Apart P Q) (hg : Miss P Q g) :
    let h := Fintype.card H
    let I := Fin (width h)
    let e := order (m := width h) (Fintype.equivFin H)
    ∃ (U W : Matrix (H × I) (H × I) k) (i j : H × I),
      (e j).val = 0 ∧ Adapted (copies H I) P e U ∧ Adapted (copies H I) Q e W ∧
      (∀ z, let s := prior e z
            Mixed p s (insert z s) (pairing U W 1) (pairing U W (copies H I g))) ∧
      (∀ g ∉ P, Detect U (copies H I g) i j) := by
  let h := Fintype.card H
  let e := Fintype.equivFin H
  obtain ⟨A, hA, ha⟩ := triangular hk hp (translations H) e
  obtain ⟨B, hB, hb⟩ := triangular hk hq (translations H) e
  have hh : 0 < width h * h := Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
  let j := (order (m := width h) e).symm ⟨0,hh⟩
  let i : Fin (width h) := ⟨0,Nat.succ_pos _⟩
  obtain ⟨a, h₁, h₂⟩ := simultaneous e hs hg hA hB (Fact.out (p := p.Prime)).pos hα hc i j
  exact ⟨a.left * stacked _ A, a.right * stacked _ B, (1,i), j, by simp [j,e,h],
    ha.stack.apply a.fst, hb.stack.apply a.snd, h₁, h₂⟩

end Shunkov
