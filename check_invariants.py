#!/usr/bin/env python3
"""Check the standing invariants in the project handoff, section 7.

Three documents make three different promises, and the handoff's one-line
summary used to blur them. This script keeps them separate:

  * `APPENDIX_FRONT_DOOR.md` indexes all 22 appendix rows and carries both pins
    (`f9e8bc5`, `92cbc06d`).
  * `UNIQUENESS_PROOF_MAP_SHORT.md` is the two-page front door: it carries the
    upstream pin and the "No mathematical defect is claimed" sentence, and no
    audit pin, because it lives inside the audit repository.
  * `ns-proof/README.md` states the no-defect rule for this folder.

It also checks the checked-out pins when the clones are present. Use `--root`
to point at a copy of the tree (for the negative test) and `--no-git` to skip
the clone checks.

Usage: python3 check_invariants.py [--root DIR] [--no-git]
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

EXPECTED_ROWS = (
    {f"A.{i}" for i in range(1, 11)}
    | {f"B.{i}" for i in range(1, 9)}
    | {"B.10"}
    | {f"C.{i}" for i in range(1, 4)}
)
ROW = re.compile(r"^\|\s*([ABC]\.\d+)\s")
NO_DEFECT = re.compile(r"no\s+(?:mathematical\s+)?defect\s+(?:is\s+)?claimed", re.I)


def read(path: Path, problems: list[str]) -> str:
    if not path.exists():
        problems.append(f"{path}: missing")
        return ""
    return path.read_text(encoding="utf-8")


def appendix_rows(text: str) -> list[str]:
    return [m.group(1) for line in text.splitlines() if (m := ROW.match(line))]


def head_of(path: Path) -> str | None:
    proc = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "--short=12", "HEAD"],
        capture_output=True,
        text=True,
    )
    return proc.stdout.strip() if proc.returncode == 0 else None


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--no-git", action="store_true")
    args = parser.parse_args()
    root = args.root.resolve()

    problems: list[str] = []
    appendix = read(root / "ns-proof" / "APPENDIX_FRONT_DOOR.md", problems)
    unique = read(root / "ns-audit" / "UNIQUENESS_PROOF_MAP_SHORT.md", problems)
    readme = read(root / "ns-proof" / "README.md", problems)

    ids = appendix_rows(appendix)
    duplicates = sorted({i for i in ids if ids.count(i) > 1})
    if duplicates:
        problems.append("appendix: duplicate rows: " + ", ".join(duplicates))
    missing = sorted(EXPECTED_ROWS - set(ids))
    extra = sorted(set(ids) - EXPECTED_ROWS)
    if missing:
        problems.append("appendix: missing rows: " + ", ".join(missing))
    if extra:
        problems.append("appendix: unexpected rows: " + ", ".join(extra))

    for name, text, pins in (
        ("appendix", appendix, ("f9e8bc5", "92cbc06d")),
        ("front door", unique, ("f9e8bc5",)),
    ):
        for pin in pins:
            if pin not in text:
                problems.append(f"{name}: pin {pin} missing")

    for name, text in (
        ("appendix", appendix),
        ("front door", unique),
        ("ns-proof/README", readme),
    ):
        if not NO_DEFECT.search(text):
            problems.append(f"{name}: no 'no defect claimed' wording")

    git_lines: list[str] = []
    if not args.no_git:
        for name, path, pin in (
            ("upstream", root / "ns-audit" / "NavierStokesAndEuler", "f9e8bc5"),
            ("public clone", root / "ns-audit" / ".tmp-public", "92cbc06d"),
        ):
            if not path.exists():
                git_lines.append(f"{name}: skipped (absent)")
                continue
            head = head_of(path)
            if head is None:
                problems.append(f"{name}: not a git checkout at {path}")
            elif not head.startswith(pin):
                problems.append(f"{name}: HEAD {head}, expected {pin}...")
            else:
                git_lines.append(f"{name}: {head}")

    if problems:
        print("invariants check failed:")
        for problem in problems:
            print("  -", problem)
        return 1

    counts = {
        "A": sum(i.startswith("A.") for i in ids),
        "B": sum(i.startswith("B.") for i in ids),
        "C": sum(i.startswith("C.") for i in ids),
    }
    print(
        f"invariants ok: {len(ids)} appendix rows "
        f"(A {counts['A']}, B {counts['B']}, C {counts['C']})"
    )
    print("  pins: f9e8bc5 in appendix + front door; 92cbc06d in appendix")
    print("  no-defect wording: appendix, front door, ns-proof/README")
    for line in git_lines:
        print("  git:", line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
