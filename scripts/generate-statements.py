#!/usr/bin/env python3
"""Generate Challenge.lean, Solution.lean, Froese/Defs.lean and the theorem list of
comparator.json.

The single source is scripts/Statements.lean.in. Directives on their own line:

  --@ challenge   following lines go to Challenge.lean only
  --@ solution    following lines go to Solution.lean only
  --@ defs        following lines go to Challenge.lean and to Froese/Defs.lean
  --@ proof       following lines are the proof (Solution); Challenge gets `  sorry`
  --@ pending     the theorem that follows has no proof yet: it goes to Challenge.lean only
                  (with `  sorry`) and is left out of Solution.lean and of comparator.json
  --@ end         back to lines shared by Challenge.lean and Solution.lean

Theorem names are the `theorem` declarations of the template, in namespace Froese.
With --check, the script only verifies that the generated files are up to date.
With --final, pending theorems are an error.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / "scripts/Statements.lean.in"
NAMESPACE = "Froese"

DEFS_HEADER = """module

public import Mathlib

/-!
# Definitions used in the statements

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
It contains exactly the definitions of `Challenge.lean`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Complex

namespace Froese
"""

DEFS_FOOTER = """
end Froese
"""


def generate():
    challenge, solution, defs, names, pending = [], [], [], [], []
    mode = "both"
    for line in TEMPLATE.read_text().splitlines():
        directive = line.strip()
        if directive.startswith("--@"):
            word = directive[3:].strip()
            if word not in {"challenge", "solution", "defs", "proof", "pending", "end"}:
                raise SystemExit(f"Unknown directive: {line}")
            if word == "proof":
                challenge.append("  sorry")
            if word == "end" and mode == "pending":
                challenge.append("  sorry")
            mode = "both" if word == "end" else word
            continue
        match = re.match(r"theorem (\S+)", line)
        if match:
            (pending if mode == "pending" else names).append(f"{NAMESPACE}.{match.group(1)}")
        if mode in {"both", "challenge", "defs", "pending"}:
            challenge.append(line)
        if mode in {"both", "solution", "proof"}:
            solution.append(line)
        if mode == "defs":
            defs.append(line)
    if mode != "both":
        raise SystemExit("Unterminated directive block")
    defs_text = DEFS_HEADER + "\n".join(defs) + "\n" + DEFS_FOOTER
    return "\n".join(challenge) + "\n", "\n".join(solution) + "\n", defs_text, names, pending


def main():
    check = "--check" in sys.argv[1:]
    final = "--final" in sys.argv[1:]
    challenge, solution, defs, names, pending = generate()
    config_path = ROOT / "comparator.json"
    config = json.loads(config_path.read_text())
    config["theorem_names"] = names
    outputs = {
        ROOT / "Challenge.lean": challenge,
        ROOT / "Solution.lean": solution,
        ROOT / "Froese/Defs.lean": defs,
        config_path: json.dumps(config, indent=2, ensure_ascii=False) + "\n",
    }
    stale = [p.name for p, text in outputs.items() if not p.is_file() or p.read_text() != text]
    if pending:
        print(f"PENDING ({len(pending)}): {', '.join(pending)}", file=sys.stderr)
        if final:
            raise SystemExit("Pending theorems remain")
    if check:
        if stale:
            raise SystemExit(f"Out of date, run scripts/generate-statements.py: {', '.join(stale)}")
        return
    for path, text in outputs.items():
        path.write_text(text)
    print(f"Generated {len(names)} theorems: {', '.join(names)}")


if __name__ == "__main__":
    main()
