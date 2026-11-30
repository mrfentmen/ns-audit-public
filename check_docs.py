#!/usr/bin/env python3
"""The document lints the row maps need: hashes, wording, E numbers, names, parity, inventory.

Six checks, each with a planted-failure test:

  1. Public-hash lint. Every 7-12 character hex token in a `ns-proof` document
     (except `BACKLOG.md`, a working note) must be a commit in the public clone
     `ns-audit/.tmp-public`, or the pinned upstream hash, or a named non-commit
     with a reason. The pre-`8d30358` wording and the private audit HEAD must
     both fail.
  2. Euler wording. The claim that the formal Euler lifespan class is the
     larger one must not come back (it was true in no direction: neither
     inclusion is proved), and no document may assert a mathematical error.
     Denials ("no defect is claimed") are not matches.
  3. E-number integrity. Every `E<n>` cited in `ns-audit/README.md` or
     `ns-audit/MANUSCRIPT.tex` has a heading in `AUDIT_LOG.md`, and no number
     has two headings.
  4. Named placements. The six exact placements are resolved by declaration
     name at the pinned line, not by line number alone.
  5. Appendix parity. Row ids and placed/partial labels agree between
     `APPENDIX_FRONT_DOOR.md` and `APPENDIX_ROWS.md`.
  6. Structure inventory. `StageEstimates` has exactly the twenty-four fields
     documented in `THEOREM_ASSEMBLY.md` §12.1, in that order, and none of them
     is an existential.

Usage: python3 check_docs.py [--proof-dir DIR] [--audit-dir DIR]
                             [--lean-root DIR] [--extra DOC.md ...]

`--extra` scans an additional document in the hash and wording lints; it is
how the negative tests plant a phrase without editing the tree.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

# A working note, not a published document: it quotes the private hash as the
# example the lint must reject, and the pre-fix Euler wording as the phrase the
# lint must reject.
SCAN_EXCLUDE = {"BACKLOG.md"}

UPSTREAM_PIN = "f9e8bc5"
HASH = re.compile(r"(?<![0-9A-Za-z])[0-9a-f]{7,12}(?![0-9A-Za-z])")
HASH_ALLOW = {
    "1152000": "printed fraction denominator 305719/1152000 in APPENDIX_ROWS.md",
}

EULER_FORBIDDEN = [
    (
        r"belongs? to the (?:bigger|larger) (?:pool|class)",
        "pre-8d30358 'bigger pool' claim",
    ),
    (
        r"is the one for the (?:bigger|larger) (?:pool|class)",
        "pre-8d30358 'larger class' claim",
    ),
    (
        r"the formal (?:Euler )?(?:class|pool) is "
        r"(?:larger|smaller|bigger|weaker|stronger)",
        "comparison of the formal Euler class with the paper's",
    ),
    (
        r"(?:larger|smaller|bigger|weaker|stronger) (?:pool|class) of "
        r"(?:rivers|solutions) than the paper",
        "comparison of the formal Euler class with the paper's",
    ),
]
ERROR_CLAIM_FORBIDDEN = [
    (r"\bthe paper is false\b", "asserts the paper is false"),
    (r"\bfinds? (?!no )a mathematical error\b", "asserts a mathematical error"),
    (
        r"\b(?:establishes|established|shows|proves) (?!no )a mathematical error\b",
        "asserts a mathematical error",
    ),
]

# A range banner is a tight span (`## E11–E45`), with no spaces around the
# dash. A heading that merely begins by naming another entry (`### E55 — E54's
# second open item`) is an entry, not a banner.
E_RANGE = re.compile(r"^#{2,4}\s*E\d+[–—-]E\d+", re.M)
E_HEADING = re.compile(r"^#{2,4}\s*E(\d+)(?![.\d])", re.M)
E_CITATION = re.compile(r"\bE(\d+)\b")

PLACEMENTS = [
    ("PowerMomentMatrix.lean", 261, "bumpMomentMatrix_det_ne_zero"),
    ("ClosedIntervalMomentRepair.lean", 151, "exists_smooth_same_branch"),
    ("FlatPrimitivePaper.lean", 76, "exists_factor_on_rectangle"),
    ("TrueConeLoopPaper.lean", 21, "exists_local_family_with_margin"),
    ("LocalPaperTheorem.lean", 179, "local_theorem"),
    ("TrueConeLoopPaper.lean", 60, "uniform_boundary_collar"),
]

APPENDIX_ROW = re.compile(r"^([ABC]\.\d+)\b")
LABEL = re.compile(r"\b(placed|partial)\b")

# The order is the structure's order, which is also the order of the table in
# `THEOREM_ASSEMBLY.md` §12.1. A field added, removed or moved must update both.
STAGE_FIELDS = [
    "potential_smooth",
    "direct_smooth",
    "pressure_smooth",
    "gain",
    "gain_zero",
    "gain_pos",
    "gain_mono",
    "gain_top",
    "potentialLoss",
    "directLoss",
    "pressureLoss",
    "potentialConstant",
    "directConstant",
    "pressureConstant",
    "potentialLog",
    "directLog",
    "pressureLog",
    "potential_bound",
    "direct_bound",
    "pressure_bound",
    "backgroundLoss",
    "residualLoss",
    "finite_background",
    "finite_residual",
]
FIELD = re.compile(r"^  ([A-Za-z_][A-Za-z0-9_']*) :", re.M)


def git(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], capture_output=True, text=True)


def commit_exists(repo: Path, token: str) -> bool:
    return git("-C", str(repo), "cat-file", "-e", f"{token}^{{commit}}").returncode == 0


def head_of(repo: Path) -> str | None:
    proc = git("-C", str(repo), "rev-parse", "--short=12", "HEAD")
    return proc.stdout.strip() if proc.returncode == 0 else None


def scan_docs(proof_dir: Path, extra: list[Path]) -> list[Path]:
    docs = [p for p in sorted(proof_dir.glob("*.md")) if p.name not in SCAN_EXCLUDE]
    return docs + [p for p in extra if p.exists()]


def check_hashes(docs: list[Path], audit_dir: Path, problems: list[str]) -> str:
    public = audit_dir / ".tmp-public"
    upstream = audit_dir / "NavierStokesAndEuler"
    have_public = (public / ".git").exists()
    upstream_head = head_of(upstream) if (upstream / ".git").exists() else None
    if not have_public:
        return "hash lint skipped (no public clone)"

    seen: dict[str, list[str]] = {}
    for doc in docs:
        for token in HASH.findall(doc.read_text(encoding="utf-8")):
            seen.setdefault(token, []).append(doc.name)

    allowed = 0
    for token, where in sorted(seen.items()):
        files = ", ".join(sorted(set(where)))
        if token in HASH_ALLOW:
            allowed += 1
        elif token == UPSTREAM_PIN:
            if upstream_head is None or not upstream_head.startswith(UPSTREAM_PIN):
                problems.append(
                    f"hash lint: upstream pin {UPSTREAM_PIN} cited in {files} "
                    f"but the clone HEAD is {upstream_head}"
                )
        elif not commit_exists(public, token):
            problems.append(
                f"hash lint: {token} in {files} is not a commit in the public "
                "clone and is not the upstream pin"
            )
    return f"hash lint ok: {len(seen)} tokens in {len(docs)} documents ({allowed} allowlisted)"


def check_wording(docs: list[Path], problems: list[str]) -> str:
    for doc in docs:
        text = doc.read_text(encoding="utf-8")
        for pattern, reason in EULER_FORBIDDEN:
            if re.search(pattern, text, re.I):
                problems.append(f"wording: {doc.name}: {reason} ({pattern})")
        for pattern, reason in ERROR_CLAIM_FORBIDDEN:
            if re.search(pattern, text, re.I):
                problems.append(f"wording: {doc.name}: {reason} ({pattern})")
    return f"wording ok: {len(docs)} documents, {len(EULER_FORBIDDEN) + len(ERROR_CLAIM_FORBIDDEN)} forbidden patterns"


def check_e_numbers(audit_dir: Path, problems: list[str]) -> str:
    log = audit_dir / "AUDIT_LOG.md"
    if not log.exists():
        problems.append("E numbers: AUDIT_LOG.md missing")
        return "E numbers failed"
    text = E_RANGE.sub("", log.read_text(encoding="utf-8"))
    numbers = [int(n) for n in E_HEADING.findall(text)]
    duplicates = sorted({n for n in numbers if numbers.count(n) > 1})
    if duplicates:
        problems.append(
            "E numbers: duplicate headings for "
            + ", ".join(f"E{n}" for n in duplicates)
        )
    known = set(numbers)
    cited: dict[int, list[str]] = {}
    for name in ("README.md", "MANUSCRIPT.tex"):
        path = audit_dir / name
        if not path.exists():
            problems.append(f"E numbers: {name} missing")
            continue
        for n in E_CITATION.findall(path.read_text(encoding="utf-8")):
            cited.setdefault(int(n), []).append(name)
    missing = {n: files for n, files in cited.items() if n not in known}
    for n, files in sorted(missing.items()):
        problems.append(
            f"E numbers: E{n} cited in {', '.join(sorted(set(files)))} has no heading"
        )
    return (
        f"E numbers ok: {len(known)} headings, 0 duplicates, "
        f"{len(cited)} citations resolve"
    )


def check_placements(lean_root: Path, problems: list[str]) -> str:
    for name, line, declaration in PLACEMENTS:
        path = lean_root / name
        if not path.exists():
            problems.append(f"placements: {name} missing")
            continue
        lines = path.read_text(encoding="utf-8").split("\n")
        if line < 1 or line > len(lines):
            problems.append(f"placements: {name}:{line} out of range")
            continue
        text = lines[line - 1]
        if declaration not in text:
            problems.append(
                f"placements: {name}:{line} does not name {declaration}: {text.strip()[:80]}"
            )
        elif not re.search(r"\b(theorem|lemma|def|abbrev|structure)\b", text):
            problems.append(
                f"placements: {name}:{line} has {declaration} but no declaration keyword"
            )
    return f"placements ok: {len(PLACEMENTS)}/{len(PLACEMENTS)} named declarations"


def appendix_labels(path: Path, problems: list[str]) -> dict[str, str]:
    labels: dict[str, str] = {}
    if not path.exists():
        problems.append(f"appendix parity: {path.name} missing")
        return labels
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("|"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not cells:
            continue
        match = APPENDIX_ROW.match(cells[0])
        if not match:
            continue
        row = match.group(1)
        found = LABEL.findall(cells[-1])
        if len(set(found)) != 1:
            problems.append(
                f"appendix parity: {path.name} row {row} has no single "
                f"placed/partial label: {cells[-1][:60]!r}"
            )
            continue
        labels[row] = found[0]
    return labels


def check_inventory(lean_root: Path, problems: list[str]) -> str:
    path = lean_root / "MixedCandidateAssembly.lean"
    if not path.exists():
        problems.append("inventory: MixedCandidateAssembly.lean missing")
        return "inventory failed"
    text = path.read_text(encoding="utf-8")
    start = text.find("structure StageEstimates")
    if start < 0:
        problems.append("inventory: structure StageEstimates not found")
        return "inventory failed"
    end = text.find("\ntheorem ", start)
    body = text[start : end if end > 0 else len(text)]
    found = FIELD.findall(body)
    if found != STAGE_FIELDS:
        missing = [name for name in STAGE_FIELDS if name not in found]
        extra = [name for name in found if name not in STAGE_FIELDS]
        if missing:
            problems.append("inventory: missing fields " + ", ".join(missing))
        if extra:
            problems.append("inventory: unexpected fields " + ", ".join(extra))
        if not missing and not extra:
            problems.append("inventory: field order differs from §12.1")
    if "∃" in body:
        problems.append("inventory: the record contains an existential field")
    return f"inventory ok: {len(found)} StageEstimates fields, no existential"


def check_appendix(proof_dir: Path, problems: list[str]) -> str:
    front = appendix_labels(proof_dir / "APPENDIX_FRONT_DOOR.md", problems)
    rows = appendix_labels(proof_dir / "APPENDIX_ROWS.md", problems)
    if front != rows:
        for row in sorted(set(front) | set(rows)):
            if front.get(row) != rows.get(row):
                problems.append(
                    f"appendix parity: {row} is {front.get(row)!r} in the front "
                    f"door and {rows.get(row)!r} in the detail"
                )
    placed = sum(1 for v in front.values() if v == "placed")
    return f"appendix parity ok: {len(front)} rows, {placed} placed, labels agree"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--proof-dir", type=Path, default=HERE)
    parser.add_argument("--audit-dir", type=Path, default=ROOT / "ns-audit")
    parser.add_argument(
        "--lean-root",
        type=Path,
        default=ROOT / "ns-audit" / "NavierStokesAndEuler" / "NavierStokes",
    )
    parser.add_argument("--extra", type=Path, action="append", default=[])
    args = parser.parse_args()

    proof_dir = args.proof_dir.resolve()
    audit_dir = args.audit_dir.resolve()
    docs = scan_docs(proof_dir, args.extra)

    problems: list[str] = []
    lines = [
        check_hashes(docs, audit_dir, problems),
        check_wording(docs, problems),
        check_e_numbers(audit_dir, problems),
        check_placements(args.lean_root.resolve(), problems),
        check_appendix(proof_dir, problems),
        check_inventory(args.lean_root.resolve(), problems),
    ]

    if problems:
        print("document lints failed:")
        for problem in problems:
            print("  -", problem)
        return 1
    for line in lines:
        print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
