module
public import Shunkov.Patterns
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.Finiteness

/-!
# The increasing union

Every old element is covered at the next stage. Separation can be
checked at a single stage containing a proposed conjugator and both
elements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Shunkov

structure Tower (p : ℕ) where
  node : ℕ → Stage p
  link : ∀ i, Step (node i) (node (i + 1))
  total : ∀ i g, Covered (node (i + 1)).A (node (i + 1)).B ((link i).f g)
  room : ∀ i, Room i (link i)
  exhaust : ∀ S : Stage p, ∃ i, Nonempty (Step S (node i))

namespace Tower

variable {p : ℕ}

theorem exists_from [Fact p.Prime] (weak : ∀ (T : Stage p) (g : T.G), Weak p T.A T.B g)
    (S : Stage p) : Nonempty (Tower p) := by
  obtain ⟨V, hV⟩ := S.enumerate
  let step (n : ℕ) (s : Stage p) := growWith weak n (V n) s
  let N : ℕ → Stage p := Nat.rec S (fun i s => (step i s).choose)
  exact ⟨{
    node := N
    link := fun i => (step i (N i)).choose_spec.choose
    total := fun i => (step i (N i)).choose_spec.choose_spec.1
    room := fun i => (step i (N i)).choose_spec.choose_spec.2.1
    exhaust := by
      intro X
      obtain ⟨i, ⟨e⟩⟩ := hV X
      obtain ⟨d⟩ := (step i (N i)).choose_spec.choose_spec.2.2
      exact ⟨i+1, ⟨e.thenStep d⟩⟩ }⟩

variable (C : Tower p)

/-- The composite from stage i to stage j. -/
def path (i j : ℕ) (h : i ≤ j) : Step (C.node i) (C.node j) :=
  Nat.leRecOn (motive := fun k => Step (C.node i) (C.node k)) h
    (fun {k} t => t.thenStep (C.link k)) (Step.refl _)

def arrow (i j : ℕ) (h : i ≤ j) : (C.node i).G →* (C.node j).G :=
  (C.path i j h).f

theorem arrow_self (i : ℕ) (x : (C.node i).G) : C.arrow i i le_rfl x = x := by
  rw [arrow, path, Nat.leRecOn_self]
  rfl

theorem arrow_succ (i j : ℕ) (h : i ≤ j) (x : (C.node i).G) :
    C.arrow i (j + 1) (Nat.le.step h) x = (C.link j).f (C.arrow i j h x) := by
  rw [arrow, path, Nat.leRecOn_succ h]
  rfl

theorem arrow_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : (C.node i).G) :
    C.arrow j k h' (C.arrow i j h x) = C.arrow i k (h.trans h') x := by
  induction k, h' using Nat.le_induction with
  | base => rw [arrow_self]
  | succ k h' ih => rw [arrow_succ _ _ _ h', arrow_succ _ _ _ (h.trans h'), ih]

instance system : DirectedSystem (fun i => (C.node i).G) (C.arrow · · ·) where
  map_self _ x := C.arrow_self _ x
  map_map _ _ _ h k x := C.arrow_trans h k x

abbrev Limit := DirectLimit (fun i => (C.node i).G) C.arrow

def put (i : ℕ) : (C.node i).G →* C.Limit where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def (G := fun j => (C.node j).G) (f := C.arrow) i x y).symm

theorem put_inj (i : ℕ) : Function.Injective (C.put i) :=
  DirectLimit.mk_injective C.arrow (fun a b h => (C.path a b h).inj) i

theorem move {i j : ℕ} (h : i ≤ j) (x : (C.node i).G) :
    C.put j (C.arrow i j h x) = C.put i x :=
  DirectLimit.mk_apply (F := fun n => (C.node n).G) (f := C.arrow) i j x h

theorem next (i : ℕ) (x : (C.node i).G) :
    C.put (i + 1) ((C.link i).f x) = C.put i x := by
  simpa only [C.arrow_succ i i le_rfl, C.arrow_self] using C.move (Nat.le_succ i) x

theorem exists_put (z : C.Limit) : ∃ i x, C.put i x = z := by
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk C.arrow z
  exact ⟨i, x, rfl⟩

theorem countable : Countable C.Limit := by
  unfold Limit DirectLimit
  infer_instance

theorem local_finite (L : Subgroup C.Limit) (hL : L.FG) : Finite L := by
  classical
  have aux (s : Finset C.Limit) : ∃ i, ∀ z ∈ s, z ∈ (C.put i).range := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert z s _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, x, rfl⟩ := C.exists_put z
      refine ⟨max i j, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨_, C.move (le_max_right _ _) x⟩
      obtain ⟨w, rfl⟩ := hi y h
      exact ⟨_, C.move (le_max_left _ _) w⟩
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff L).mp hL
  obtain ⟨i, hi⟩ := aux hs.toFinset
  have le : Subgroup.closure s ≤ (C.put i).range := by
    rw [Subgroup.closure_le]
    exact fun z hz => hi z (hs.mem_toFinset.mpr hz)
  have hr : Finite (C.put i).range :=
    Finite.of_surjective _ (C.put i).rangeRestrict_surjective
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

structure Column where
  obj : ∀ i, Subgroup (C.node i).G
  inc : ∀ ⦃i j⦄ (h : i ≤ j) ⦃a⦄, a ∈ obj i → C.arrow i j h a ∈ obj j
  reflect : ∀ ⦃i j⦄ (h : i ≤ j) ⦃a⦄, C.arrow i j h a ∈ obj j → a ∈ obj i

def first : C.Column where
  obj i := (C.node i).A
  inc _ _ h _ ha := (C.path _ _ h).left ha
  reflect _ _ h _ ha := (C.path _ _ h).reflectA ha

def second : C.Column where
  obj i := (C.node i).B
  inc _ _ h _ ha := (C.path _ _ h).right ha
  reflect _ _ h _ ha := (C.path _ _ h).reflectB ha

def third : C.Column where
  obj i := (C.node i).K
  inc _ _ h _ ha := (C.path _ _ h).keep ha
  reflect _ _ h _ ha := (C.path _ _ h).reflectK ha

namespace Column

variable {C}

def union (P : C.Column) : Subgroup C.Limit :=
  ⨆ i, (P.obj i).map (C.put i)

theorem mem (P : C.Column) {g : C.Limit} :
    g ∈ P.union ↔ ∃ i x, x ∈ P.obj i ∧ C.put i x = g := by
  have hm : Monotone (fun i => (P.obj i).map (C.put i)) := by
    rintro i j h g ⟨a, ha, rfl⟩
    exact ⟨_, P.inc h ha, C.move h a⟩
  rw [union, Subgroup.mem_iSup_of_directed hm.directed_le]
  simp only [Subgroup.mem_map]

theorem put_mem (P : C.Column) {i : ℕ} {a : (C.node i).G} (ha : a ∈ P.obj i) :
    C.put i a ∈ P.union := P.mem.mpr ⟨i, a, ha, rfl⟩

theorem pgroup (P : C.Column) (hp : ∀ i, IsPGroup p (P.obj i)) : IsPGroup p P.union := by
  intro g
  obtain ⟨i, x, hx, hg⟩ := P.mem.mp g.property
  obtain ⟨k, hk⟩ := Charge.pow_in (hp i) hx
  refine ⟨k, Subtype.ext ?_⟩
  change g.val ^ p ^ k = 1
  rw [← hg, ← map_pow, hk, map_one]

theorem apart (P Q : C.Column) (hs : ∀ i, Apart (P.obj i) (Q.obj i)) :
    Apart P.union Q.union := by
  intro g a b ha hb he
  obtain ⟨i, x, hx, rfl⟩ := P.mem.mp ha
  obtain ⟨j, y, hy, rfl⟩ := Q.mem.mp hb
  obtain ⟨k, z, rfl⟩ := C.exists_put g
  let m := max (max i j) k
  have him : i ≤ m := (le_max_left i j).trans (le_max_left _ _)
  have hjm : j ≤ m := (le_max_right i j).trans (le_max_left _ _)
  have hkm : k ≤ m := le_max_right _ _
  rw [← C.move him x, ← C.move hjm y, ← C.move hkm z, ← map_inv,
    ← map_mul, ← map_mul] at he
  have h := hs m (P.inc him hx) (Q.inc hjm hy) (C.put_inj m he)
  rw [← C.move him x, h, map_one]

theorem put_iff (P : C.Column) {i : ℕ} {a : (C.node i).G} :
    C.put i a ∈ P.union ↔ a ∈ P.obj i := by
  refine ⟨?_, P.put_mem⟩
  intro ha
  obtain ⟨j, b, hb, he⟩ := P.mem.mp ha
  rw [← C.move (le_max_right i j) b, ← C.move (le_max_left i j) a] at he
  exact P.reflect (le_max_left i j) (C.put_inj _ he ▸ P.inc (le_max_right i j) hb)

end Column

theorem realizes (S : Stage p) :
    ∃ f : S.G →* C.Limit, Function.Injective f ∧ C.first.union.comap f = S.A ∧
      C.second.union.comap f = S.B ∧ C.third.union.comap f = S.K := by
  obtain ⟨i, ⟨e⟩⟩ := C.exhaust S
  refine ⟨(C.put i).comp e.f, (C.put_inj i).comp e.inj, ?_, ?_, ?_⟩
  · ext a
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, C.first.put_iff]
    exact ⟨fun h => e.reflectA h, fun h => e.left h⟩
  · ext a
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, C.second.put_iff]
    exact ⟨fun h => e.reflectB h, fun h => e.right h⟩
  · ext a
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, C.third.put_iff]
    exact ⟨fun h => e.reflectK h, fun h => e.keep h⟩

theorem factor (g : C.Limit) : Covered C.first.union C.second.union g := by
  obtain ⟨i, a, rfl⟩ := C.exists_put g
  obtain ⟨x, hx, y, hy, he⟩ := C.total i a
  exact ⟨_, C.first.put_mem (i := i+1) hx, _, C.second.put_mem (i := i+1) hy,
    by rw [← map_mul, he, next]⟩

end Tower
end Shunkov
