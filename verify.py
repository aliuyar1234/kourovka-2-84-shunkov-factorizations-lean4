#!/usr/bin/env python3
"""Build Shunkov, audit every project declaration and replay the proofs of Kourovka 2.84."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FLAGS = ["-DwarningAsError=true", "-DautoImplicit=false"]
SHUNKOV = [
    "Shunkov.kourovka_2_84",
    "Shunkov.counterexample",
    "Shunkov.finite_cover_iff",
    "Shunkov.universal_factorization",
]


def lake(*cmd, **kwargs):
    print("+ lake", *map(str, cmd), flush=True)
    return subprocess.run(["lake", *cmd], check=True, cwd=ROOT, **kwargs)


def scan_sources():
    banned = re.compile(
        r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|trustCompiler|"
        r"ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|partial|"
        r"debug|dbg_trace|implementedBy|run_elab|opaque|elab|macro|mkSorry)\b|#eval"
    )
    sources = [ROOT / "Shunkov.lean", ROOT / "Interface.lean", *sorted((ROOT / "Shunkov").rglob("*.lean"))]
    for path in sources:
        if match := banned.search(path.read_text(encoding="utf-8")):
            raise SystemExit(f"{path} contains {match.group(0)}")
    print(f"Scanned {len(sources)} Lean files", flush=True)
    return sources


def project_declarations(sources, work):
    """Include even the private auxiliary declarations of every project module."""
    inventory = Path(work) / "Inventory.lean"
    inventory.write_text(r"""import Shunkov
import Lean
open Lean
set_option autoImplicit false
#eval show CoreM Unit from do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Shunkov).isPrefixOf mod then
      for n in data.constNames do
        let deps ← collectAxioms n
        IO.println s!"{mod}\t{n}\t{deps}"
""", encoding="utf-8")
    output = lake("env", "lean", *FLAGS, inventory, capture_output=True, text=True).stdout
    modules = set()
    names = set()
    for line in output.splitlines():
        mod, name, report = line.split("\t")
        match = re.fullmatch(r"#\[(.*)\]", report)
        if not match or name in names:
            raise SystemExit(f"Unexpected declaration record {line}")
        axioms = {s.strip() for s in match[1].split(",") if s.strip()}
        if not axioms <= set(AXIOMS):
            raise SystemExit(f"Unapproved axioms in {line}")
        print(line)
        modules.add(mod)
        names.add(name)
    expected = {".".join(p.relative_to(ROOT).with_suffix("").parts)
                for p in sources if p != ROOT / "Interface.lean"}
    if modules != expected or not set(SHUNKOV) <= names:
        raise SystemExit(f"Inventory mismatch: {modules ^ expected}, {set(SHUNKOV) - names}")
    print(f"Audited {len(names)} declarations in {len(modules)} modules", flush=True)
    return SHUNKOV + sorted(names - set(SHUNKOV))


def check_project_export(exported, targets):
    """Require the declaration inventory and the three allowed axioms in the export."""
    names = [""]
    missing = set(targets)
    axioms = set()
    with exported.open("rb") as stream:
        for line in stream:
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                if data["in"] != len(names):
                    raise SystemExit("Unexpected name index")
                part = data.get("str") or data["num"]
                parent = names[part["pre"]]
                leaf = part["str"] if "str" in part else str(part["i"])
                names.append(f"{parent}.{leaf}" if parent else leaf)
            elif line.startswith((b'{"def":', b'{"thm":', b'{"opaque":', b'{"axiom":',
                                  b'{"inductive":')):
                kind, data = next(iter(json.loads(line).items()))
                decls = ([d for k in ("types", "ctors", "recs") for d in data[k]]
                         if kind == "inductive" else [data])
                for decl in decls:
                    name = names[decl["name"]]
                    if decl.get("safety", "safe") != "safe" or decl.get("isUnsafe"):
                        raise SystemExit(f"Unsafe or partial export record for {name}")
                    if kind == "axiom":
                        axioms.add(name)
                    missing.discard(name)
    if missing or axioms != set(AXIOMS):
        raise SystemExit(f"Export mismatch: missing {missing}, axioms {axioms}")
    print(f"All {len(targets)} declarations present, axioms {sorted(axioms)}", flush=True)


def verify(args):
    sources = scan_sources()
    version = lake("env", "lean", "--version", capture_output=True, text=True).stdout.strip()
    print(version)
    expected = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {expected}," not in version:
        raise SystemExit("Incorrect toolchain")
    lake("build", "Shunkov")
    lake("env", "lean", *FLAGS, "Interface.lean")
    with tempfile.TemporaryDirectory() as work:
        export_targets = project_declarations(sources, work)
        audit = Path(work) / "Audit.lean"
        audit.write_text("import Shunkov\n" + "".join(f"#print axioms {n}\n" for n in SHUNKOV))
        output = lake("env", "lean", *FLAGS, audit, capture_output=True, text=True).stdout
        print(output, end="")
        for name in SHUNKOV:
            if f"'{name}' does not depend on any axioms" in output:
                continue
            match = re.search(rf"'{re.escape(name)}' depends on axioms: \[(.*?)\]", output, re.S)
            if not match or not {a.strip() for a in match[1].split(",")} <= set(AXIOMS):
                raise SystemExit(f"Unexpected axiom report for {name}")
        exported = Path(work) / "results.ndjson"
        with exported.open("wb") as stream:
            lake("env", "leanexport", "Shunkov", "--", *export_targets, stdout=stream)
        check_project_export(exported, export_targets)
        with exported.open("rb") as stream:
            checksum = hashlib.sha256()
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                checksum.update(block)
        print(f"{len(export_targets)} targets, {exported.stat().st_size} bytes, "
              f"SHA-256 {checksum.hexdigest()}", flush=True)
        lake("env", "leanchecker-paranoid", "--from-export", exported)
        config = Path(work) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(exported),
            "num_threads": 3,
            "stack_size_bytes": 134217728,
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "pp_declars": [SHUNKOV[0]],
            "print_success_message": True,
        }))
        lake("env", "nanoda_bin", config)
        if args.lean4lean:
            lake("env", "lean4lean", "--import", exported)
    if args.fresh:
        lake("env", "leanchecker", "--fresh", "-v", "Shunkov")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="also replay modules from scratch")
    parser.add_argument("--lean4lean", action="store_true", help="also use the Lean-in-Lean checker")
    verify(parser.parse_args())


if __name__ == "__main__":
    main()
