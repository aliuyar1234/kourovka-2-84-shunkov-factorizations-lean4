# Verification of Kourovka 2.84

16 December 2026 · [Independent interface](Interface.lean) · [Theorems](Shunkov.lean) · [Runner](verify.py) · [Statement tests](check_interface.py)

The results below come from the Linux verification run of 16 December 2026. All 35 Lean files and the pinned Lake and toolchain files here are byte-for-byte copies of the verified inputs. The two Python scripts have been adapted for this standalone layout. The recorded build and replay counts refer to the original run.

## Results

| Check | Result |
|---|---|
| Lean | Stable `4.37.0` Linux x86-64 release at `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Mathlib | [28abb374316851c5ad0d846fde4dd78a8d818faf](https://github.com/leanprover-community/mathlib4/tree/28abb374316851c5ad0d846fde4dd78a8d818faf), nine pinned repositories including Mathlib |
| Clean build | 4,380 Lake jobs, 2,174 compiled modules including the 34 proof modules, no warnings or errors |
| Lean sources | 4,518 lines across 35 files including the separately checked interface. Both `warningAsError = true` and `autoImplicit = false` were in force. Zero hits for the 21 source patterns in the original audit. The standalone runner also rejects `dbg_trace`. |
| Declaration audit | All 785 project declarations, including 111 private names. The same inventory was recovered with explicit `import all` of every project module. |
| Export | All 785 declarations present. The export includes their transitive dependencies. No unsafe or partial declaration records. |
| `leanchecker-paranoid --from-export` | `Lean default kernel accepts the solution` |
| Nanoda | `Checked 27700 declarations with no errors` with an error on any unlisted axiom |
| Lean4Lean | `checked 26399 declarations` |
| `leanchecker --fresh -v Shunkov` | Successful replay of the root and its import environment into an empty kernel environment |
| `leanchecker -v Shunkov` | Separate replay of each of the 34 modules against its imports |
| Statement controls | Four independent types accepted and all 35 mutations rejected with the expected type mismatches |

The clean run started with a Git archive of the proof revision. The nine dependencies were fetched as detached source checkouts from local Git object stores, checking their revisions, origin URLs and clean status against [lake-manifest.json](lake-manifest.json). There were no pre-existing `.olean`, `.ilean`, `.ir`, `.o`, `.so` or `.a` files in the project or its dependencies. The Lean distribution supplied the compiler and its standard library. Mathlib’s build cache was disabled.

The development tree reused an existing checkout of the nine pinned dependencies and reported 4,373 Lake jobs. The clean tree had its own dependency directory. In both trees all nine revisions and clean working directories were verified again after compilation. The comparison used the outputs of the clean build. For each module, the `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir` and `.ir.sig` files were byte-identical across builds. This covers 204 project files and 12,840 dependency files. A separate export from the development tree was byte-identical to the clean export.

## What was checked

The first four examples in [Interface.lean](Interface.lean) give the expected types directly. Each accepts the named proof term with no intermediary theorem. The fifth example derives the unique pair of factors of each element and a finite nonsoluble subgroup from `counterexample`. It uses the range of the given injection from `Equiv.Perm (Fin 5)`.

| Theorem in `Shunkov` | Mathematical assertion | Distinct constants in the exported type |
|---|---|---:|
| `kourovka_2_84` | The negation of the original implication, quantifying over finitely generated subgroups | 24 |
| `counterexample` | A countably infinite locally finite counterexample for every prime with an embedding of $S_5$ | 46 |
| `finite_cover_iff` | Necessary and sufficient conditions for a product in a finite overgroup to cover the given group with both traces prescribed | 42 |
| `universal_factorization` | Simultaneous triple realization, finite extension property and countable universality in one example per prime | 48 |

The counts come from walking the expression graph of each exported type, following binders as well as applications. None contains a project constant. In particular, the product is pointwise set multiplication, `Disjoint` is subgroup disjointness, `Subgroup.comap` takes inverse images and `Group.IsSolvable` is Mathlib’s predicate. All four signatures quantify over small groups in `Type`, which suffices for a counterexample.

The equivalence in [`finite_cover_iff`](Shunkov.lean#L27) asks only for disjoint covering subgroups. The strengthened separation conclusion in the [paper](PAPER.pdf) follows internally from `extend_all`, which returns a stage with separation. In `universal_factorization` the existential quantifiers for the ambient group and all three subgroups precede the universal quantifiers over the finite embedding problems. The argument in Section 3 of the paper gives a shorter route to the original negative answer. Lean obtains the answer from the tower used for Section 4.

### Axioms and export

The runner reads the imported module inventories, checks their set against the source modules and applies `Lean.collectAxioms` to each declaration. It separately runs `#print axioms` for the four named results. All four use exactly `propext`, `Classical.choice` and `Quot.sound`. The full distribution is as follows.

| Axiom set | Declarations |
|---|---:|
| None | 33 |
| `propext` | 113 |
| `Quot.sound` | 6 |
| `propext` and `Quot.sound` | 19 |
| All three | 614 |
| **Total** | **785** |

Sorting the tab-separated module, name and axiom lines in byte order with a final newline gives SHA-256 `6c1c62708f8ef160b52a3ffcd5dd38a0f899178609af6efa40e7659fa57ed954`. The runner exports the four results in the order above followed by all other names in sorted order. The resulting file has **158,303,301 bytes** and SHA-256 `8e35765347de1ee5b32bebd2e8fd24db8b082286f3d1dbf466934a2e7f610b24`.

The replay tools count different units. The export contains 19,181 theorem, 6,597 definition, 615 inductive, 4 quotient, 3 axiom and 2 opaque records. The inductive records contain 615 types, 681 constructors and 617 recursors. The checkers read the same export. The three axiom records were exactly the three permitted axioms.

Additional tests of the original runner required rejection of a nonexistent target, an unlisted axiom, an unsafe flag, a partial definition, and each forbidden source token in a temporary interface file. The source checks run before the build. The inventory and axiom collection run as diagnostics outside the proof sources.

### Isolated statement tests

[check_interface.py](check_interface.py) extracts the expected types from the interface. In a temporary directory it compiles all four propositions and all 35 changes with the project removed from `LEAN_PATH`, importing only `Mathlib.GroupTheory.Nilpotent`, `Mathlib.GroupTheory.PGroup` and `Mathlib.GroupTheory.Finiteness`. A second file imports the compiled propositions and the proof library together. The four original matches must succeed.

The negative file uses the very same proof terms at the changed types. The script requires a type mismatch on each specified line and no other error. The changes exercise the polarity, product operation, both factors, prime, finiteness, injectivity, conjugacy quantifiers, traces, equivalences, extension equations and the target subgroup for universality. These are tests of type identity. Some of the modified propositions may themselves be true.

### External formulations

No merged or proposed dedicated statement was found in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/issues/209). The [external collection](https://github.com/tadamcz/autoformalization-results/blob/2f3747e0233049f1695dbd725e42e1b19a6ec3ff/data/alts/kourovka-2.84.json) contains eight attempts to state the question with placeholders. Its chosen c03 expands local properties over finitely generated subgroups. The c02 alternative uses closures of finite subsets. For c06 we take the small universe instance. The following independent checks set the answer to false in both expanded formulations. They use `Subgroup.fg_iff` to pass between the formulations.

```lean
import Shunkov
set_option autoImplicit false
open scoped Pointwise

example : False ↔
    ∀ (G : Type) [Group G] (A B : Subgroup G),
      (∀ L : Subgroup G, L.FG → Finite L) →
      (∀ L : Subgroup A, L.FG → Group.IsNilpotent L) →
      (∀ L : Subgroup B, L.FG → Group.IsNilpotent L) →
      (A : Set G) * (B : Set G) = Set.univ →
      ∀ L : Subgroup G, L.FG → Group.IsSolvable L :=
  ⟨False.elim, Shunkov.kourovka_2_84⟩

example : False ↔
    ∀ (G : Type) [Group G] (A B : Subgroup G),
      (∀ s : Set G, s.Finite → Finite (Subgroup.closure s)) →
      (∀ s : Set A, s.Finite → Group.IsNilpotent (Subgroup.closure s)) →
      (∀ s : Set B, s.Finite → Group.IsNilpotent (Subgroup.closure s)) →
      (A : Set G) * (B : Set G) = Set.univ →
      ∀ s : Set G, s.Finite → Group.IsSolvable (Subgroup.closure s) := by
  refine ⟨False.elim, fun h => Shunkov.kourovka_2_84 ?_⟩
  intro G _ A B hf ha hb hp L hL
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff L).mp hL
  exact h G A B
    (fun u hu => hf _ ((Subgroup.fg_iff _).mpr ⟨u, rfl, hu⟩))
    (fun u hu => ha _ ((Subgroup.fg_iff _).mpr ⟨u, rfl, hu⟩))
    (fun u hu => hb _ ((Subgroup.fg_iff _).mpr ⟨u, rfl, hu⟩)) hp s hs
```

Both examples compiled in both trees with the same strict settings. In an additional temporary module, the five examples from the interface and the two above were given names. All seven reported exactly the three permitted axioms, and `leanchecker` replayed the module successfully.

## Reproduction

Use Python 3.10 or later (tested with 3.12.14) and place the `bin` directory of the [Lean 4.37.0 Linux release](https://github.com/leanprover/lean4/releases/tag/v4.37.0) on the path. The archive `lean-4.37.0-linux.tar.zst` had SHA-256 `7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43`. The installed copies of `lean`, `lake`, `leanexport`, `leanchecker-paranoid`, `nanoda_bin`, `lean4lean` and `leanchecker` were each compared with a fresh extraction from that archive.

To build the proof and check the independent interface from the repository root, run

```sh
lake build && lake env lean -DwarningAsError=true Interface.lean
```

For the full audit, use the commands below. To start from source without cached build products, run this block in a fresh checkout before running any other Lake command. The first run needs Git and access to the dependency repositories. The `--fresh` option requests a fresh kernel replay, independent of the Lake build cache.

```sh
set -eu
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=3
python3 verify.py --fresh --lean4lean
python3 check_interface.py
lake env leanchecker -v Shunkov
```

The [runner](verify.py) builds the library and checks the interface with warnings treated as errors and automatic implicit parameters disabled. The [statement tests](check_interface.py) enter the project’s Lake environment automatically. The last command replays the individual modules against their imports.

## Manuscript

Compile the [LaTeX source](PAPER.tex) from the repository root with `tectonic PAPER.tex`. The [paper](PAPER.pdf) has 11 letter-size pages. The mathematical proof relies on Lean and Mathlib alone. The formal checks cover the Lean statements. Historical priority and the [literature assessment](SOURCES.md) remain matters for independent review.
