#!/usr/bin/env python3
"""One entry point for every check that must stay green.

Runs, in order:

  * the anchor check over every Markdown document in this folder;
  * the handoff invariants (`check_invariants.py`);
  * the document lints (`check_docs.py`);
  * the ledger check in `ns-audit/tools/ledger_check.py`.

Prints `== <name> ok` above each check's own output and returns 0 only if all
four pass, so a green run is one command and a red one says which check failed.

Usage: python3 check_all.py
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

CHECKS = [
    (
        "anchors",
        [sys.executable, str(HERE / "check_anchors.py")]
        + [p.name for p in sorted(HERE.glob("*.md"))],
        HERE,
    ),
    ("invariants", [sys.executable, str(HERE / "check_invariants.py")], HERE),
    ("document lints", [sys.executable, str(HERE / "check_docs.py")], HERE),
    (
        "ledger",
        [sys.executable, str(ROOT / "ns-audit" / "tools" / "ledger_check.py")],
        ROOT / "ns-audit",
    ),
]


def main() -> int:
    failed: list[str] = []
    for name, command, cwd in CHECKS:
        proc = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
        if proc.returncode == 0:
            print(f"== {name} ok")
        else:
            failed.append(name)
            print(f"== {name} FAILED (exit {proc.returncode})")
        output = (proc.stdout + proc.stderr).strip()
        for line in output.splitlines():
            print("   " + line)

    if failed:
        print("\nFAILED: " + ", ".join(failed))
        return 1
    print("\nall checks ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
