#!/usr/bin/env python3
"""Verify `path.lean:NNN` anchors in a proof-map document.

Every anchor is written as a full `file.lean:line` pair, so it can be checked
without guessing which section a bare `:NNN` belongs to. The checker prints the
cited line and fails on a missing file, an out-of-range line, or a blank line
(a blank line is how a drifted anchor usually looks).

Usage: python3 check_anchors.py [DOC.md ...]
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "ns-audit", "NavierStokesAndEuler", "NavierStokes")
PAPER = os.path.join(ROOT, "ns-audit", ".setup", "paper", "ns.txt")

ANCHOR = re.compile(r"`([A-Za-z0-9_./-]+\.(?:lean|txt)):(\d+)`")


def resolve(name: str) -> str:
    if name.endswith(".txt"):
        return PAPER
    # Documents cite modules in three ways: bare (`PressureRecovery.lean`),
    # R3-relative (`R3/PressureRecovery.lean`), or repo-relative
    # (`NavierStokes/R3/PressureRecovery.lean`). Try each root.
    candidates = [
        os.path.join(LEAN, name),
        os.path.join(LEAN, "R3", name),
        os.path.join(LEAN, "..", name),
        os.path.join(ROOT, "ns-audit", "NavierStokesAndEuler", name),
    ]
    for path in candidates:
        if os.path.exists(path):
            return os.path.normpath(path)
    raise FileNotFoundError(name)


def main(docs):
    failed = 0
    total = 0
    for doc in docs:
        text = open(doc, encoding="utf-8").read()
        anchors = sorted(set(ANCHOR.findall(text)))
        print(f"== {doc}: {len(anchors)} anchors")
        for name, line in anchors:
            total += 1
            try:
                path = resolve(name)
            except FileNotFoundError:
                print(f"  MISSING FILE  {name}:{line}")
                failed += 1
                continue
            lines = open(path, encoding="utf-8").read().split("\n")
            n = int(line)
            if n < 1 or n > len(lines):
                print(f"  OUT OF RANGE  {name}:{line} (file has {len(lines)})")
                failed += 1
                continue
            cited = lines[n - 1].strip()
            if not cited:
                print(f"  BLANK LINE    {name}:{line}")
                failed += 1
                continue
            print(f"  {name}:{line}  {cited[:88]}")
    print(f"\n{total} anchors, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    args = sys.argv[1:] or ["SECTION7_ROWS.md", "SECTION10_ROWS.md"]
    sys.exit(main(args))
