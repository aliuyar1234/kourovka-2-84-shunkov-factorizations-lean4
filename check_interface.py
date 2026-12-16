"""Elaborate the four expected types without the proof project, then test the match.

Run python3 check_interface.py from the repository root after lake build.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
NAMES = ("kourovka_2_84", "counterexample", "finite_cover_iff", "universal_factorization")
IMPORTS = """import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Finiteness

set_option autoImplicit false
open scoped Pointwise

"""
CHANGES = (
    (0, "¬∀ (G", "∀ (G"),
    (0, "L.FG → Finite L", "L.FG → Infinite L"),
    (0, "Subgroup A", "Subgroup B"),
    (0, "Subgroup B", "Subgroup A"),
    (0, "Subgroup A, L.FG → Group.IsNilpotent L", "Subgroup A, L.FG → Group.IsSolvable L"),
    (0, "(A : Set G) * (B : Set G)", "(A : Set G) ∪ (B : Set G)"),
    (0, "L.FG → Group.IsSolvable L", "L.FG → Group.IsNilpotent L"),
    (1, "∀ (p : ℕ) [Fact p.Prime]", "∀ (p : ℕ)"),
    (1, "Infinite G", "Finite G"),
    (1, "IsPGroup p B", "IsPGroup 2 B"),
    (1, "Disjoint A B", "A = B"),
    (1, "Fin 5", "Fin 4"),
    (1, "Function.Injective i", "Function.Surjective i"),
    (1, "¬∀ L", "∀ L"),
    (2, "(_ : Finite D)", "(_ : Infinite D)"),
    (2, "IsPGroup p Y", "IsPGroup p X"),
    (2, "X.comap i = P", "X.comap i ≤ P"),
    (2, "Y.comap i = Q", "Y.comap i = P"),
    (2, "∀ h, i h", "∃ h, i h"),
    (2, "↔", "→"),
    (2, "∀ h, Disjoint P", "∃ h, Disjoint P"),
    (2, "Q.map", "P.map"),
    (3, "∃ (G", "∀ (G"),
    (3, "Disjoint A (K.map", "Disjoint B (K.map"),
    (3, "Disjoint B (K.map", "Disjoint A (K.map"),
    (3, "Function.Injective u", "Function.Surjective u"),
    (3, "Function.Injective v", "Function.Surjective v"),
    (3, "Function.Injective w", "Function.Surjective w"),
    (3, "∀ d, w (v d)", "∃ d, w (v d)"),
    (3, "[Countable T]", "[Finite T]"),
    (3, "∃ i : T →* K", "∃ i : T →* G"),
    (3, "K.comap i = R", "K.comap i = Q"),
    (3, "↔", "→"),
    (3, "Disjoint Q (R.map", "Disjoint P (R.map"),
    (3, "Disjoint P (R.map", "Disjoint Q (R.map"),
)


def make_checks(interface):
    blocks = interface.split("example :", len(NAMES) + 1)[1:1 + len(NAMES)]
    originals = []
    for block, name in zip(blocks, NAMES, strict=True):
        statement, marker, _ = block.partition(" :=\n  @Shunkov." + name)
        if not marker or "Shunkov" in statement or ":=" in statement:
            raise ValueError(f"Unable to isolate the expected signature for {name}")
        originals.append(statement)
    expected = IMPORTS
    bridge = "import Expected\nimport Shunkov\n\n"
    controls = bridge
    for i, body in enumerate(originals):
        expected += f"def Claim{i} : Prop :={body}\n\n"
        bridge += f"example : Claim{i} := @Shunkov.{NAMES[i]}\n"
    for j, (i, old, new) in enumerate(CHANGES):
        if originals[i].count(old) != 1:
            raise ValueError(f"Missing or ambiguous test fragment {old}")
        body = originals[i].replace(old, new)
        expected += f"def Change{j} : Prop :={body}\n\n"
        controls += f"example : Change{j} := @Shunkov.{NAMES[i]}\n"
    return expected, bridge, controls


def check():
    root = ROOT
    if not (root / "Shunkov.lean").is_file() or "LEAN_PATH" not in os.environ:
        raise SystemExit("Missing Shunkov project or Lake environment")
    original_path = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    deps = (root / ".lake/packages").resolve()
    # Restrict the first compilation to pinned dependencies and the Lean sysroot.
    dependency_paths = [p for p in original_path if deps in p.parents]
    if not dependency_paths:
        raise SystemExit("Cannot find dependency paths")
    sources = make_checks((root / "Interface.lean").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, body in zip(("Expected", "Bridge", "Controls"), sources, strict=True):
            (work / f"{name}.lean").write_text(body, encoding="utf-8")

        def lean(paths, *args, **kwargs):
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
            return subprocess.run(
                ["lean", "-DwarningAsError=true", "-DautoImplicit=false", *args],
                env=env, cwd=work, **kwargs
            )

        lean(dependency_paths, "-o", "Expected.olean", "Expected.lean", check=True)
        print(f"Elaborated {len(NAMES)} signatures and {len(CHANGES)} variants with Mathlib alone",
              flush=True)
        combined = [work, *original_path]
        lean(combined, "Bridge.lean", check=True)
        print(f"All {len(NAMES)} proof terms accepted at the independent types", flush=True)
        result = lean(combined, "Controls.lean", capture_output=True, text=True)
        log = result.stdout + result.stderr
        errors = re.findall(r"Controls\.lean:(\d+):\d+: error[^:]*: Type mismatch", log)
        expected_lines = [str(i + 4) for i in range(len(CHANGES))]
        if result.returncode != 1 or errors != expected_lines or log.count(": error") != len(CHANGES):
            raise SystemExit("The negative controls did not fail as expected\n" + log)
        print(f"All {len(CHANGES)} changed signatures rejected with type mismatches")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lake-env"]:
        check()
    else:
        # Use the pinned project environment even if the caller has a LEAN_PATH.
        os.chdir(ROOT)
        os.execvp("lake", ["lake", "env", sys.executable, "-B", "check_interface.py", "--lake-env"])
