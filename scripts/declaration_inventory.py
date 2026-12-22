"""Compares the declarations of the library in three places, by name:

  the compiled Lean environment, AxiomAudit.lean, and the names annotated in the paper.

Usage: python3 scripts/declaration_inventory.py [--env FILE] [--write]

The environment is read from FILE, the output of `lake env lean scripts/EnvironmentInventory.lean`;
without --env that command is run.  With --write, AxiomAudit.lean is generated from the environment,
the sources being used only to group the names by module and to order them.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "SparseMatrixBloom"
MODULES = re.findall(rf"^import {LIB}\.(\w+)", (ROOT / f"{LIB}.lean").read_text(), re.M)


def environment():
    if "--env" in sys.argv:
        text = Path(sys.argv[sys.argv.index("--env") + 1]).read_text()
    else:
        text = subprocess.run(["lake", "env", "lean", "scripts/EnvironmentInventory.lean"], cwd=ROOT,
                              capture_output=True, text=True, check=True).stdout
    return re.findall(r"^env (\S+)", text, re.M)


def write_audit(env):
    rest = set(env)
    out = [f"import {LIB}\n"]
    for mod in MODULES:
        src = (ROOT / LIB / f"{mod}.lean").read_text()
        here = []
        for n in rest:
            short = re.escape(n[len(LIB) + 1:])
            hit = re.search(rf"^[^\n]*\b(?:theorem|lemma|def|structure|abbrev|instance|class|inductive)\s+{short}(?![\w.'])",
                            src, re.M)
            if hit:
                here.append((hit.start(), n))
        names = [n for _, n in sorted(here)]
        rest -= set(names)
        out.append(f"\n-- {mod} ({len(names)} declarations)\n")
        out += [f"#print axioms {n}\n" for n in names]
    if rest:
        sys.exit(f"not located in the sources: {sorted(rest)}")
    (ROOT / "AxiomAudit.lean").write_text("".join(out))


def main():
    env = environment()
    if "--write" in sys.argv:
        write_audit(env)
    audit = re.findall(r"^#print axioms (\S+)", (ROOT / "AxiomAudit.lean").read_text(), re.M)
    paper = "\n".join(p.read_text() for p in (ROOT / "paper").glob("*.tex"))
    cited = {f"{LIB}.{n}" for n in re.findall(r"\\lean\{([^}#]+)\}", paper)}
    print("environment:", len(env), "audit:", len(audit), "paper:", len(cited))
    print("environment, not audit:", sorted(set(env) - set(audit)))
    print("audit, not environment:", sorted(set(audit) - set(env)))
    print("environment, not paper:", sorted(set(env) - cited))
    print("paper, not environment:", sorted(cited - set(env)))
    ok = set(env) == set(audit) == cited and len(env) == len(set(env)) == len(audit)
    print("equal:", ok)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
