# ns-proof — proof-term work

A sibling to `ns-audit/`, not a replacement for it. `ns-audit` is frozen at public
`92cbc06d` because three readers hold links into it. Nothing here edits it.

## What this folder is for

`ns-audit` answered two questions:

1. Does a declaration exist whose **statement** is the paper's? (`CROSSWALK.md`, 74 results)
2. Does the paper's **inference** from one statement to the next have a consumer? (`PROOF_STEPS.md`, 16 steps)

Both are statement-level. Neither opens a proof term. `PRESSURE_RECOVERY_MAP.md`
names every declaration in the chain behind `gradient_recovery` and says plainly
that it did not replay the proof. That was the largest unexpanded step in the
uniqueness argument, and both outside reviews stopped at exactly that point.

This folder opens it.

## The three labels, and nothing else

Every claim here carries one:

| Label | Means |
|---|---|
| `read` | I read the declaration's statement and the proof term under it. |
| `derived` | I reconstructed the argument from the statements and said so; the proof term was not followed. |
| `unverified` | Named because a consumer needs it. I did not read it. |

"No defect claimed" survives from `ns-audit` unless a step actually fails. A
reconstruction that does not match the code is a mistake in **this folder**, not a
finding about upstream, and gets labelled as such.

## Pinned

- Upstream: `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
- Audit reading: `ns-audit-public@92cbc06d`
- Nothing here was compiled. Line anchors are into the pinned commit.

## Version control

Local repository, branch `main`. Commits track the documents and the four checkers.

Published 30 November 2026 as branch `ns-proof` of `mrfentmen/ns-audit-public`, a branch with
its own history rather than a merge into the audit's. The repository's default branch is left
at `92cbc06d`, so every reviewer link into the frozen audit still resolves to the text those
readers hold. This branch adds nothing to that audit's history and changes none of its files.

## Contents

| File | What it is |
|---|---|
| `APPENDIX_FRONT_DOOR.md` | One page for the appendices: the argument in a paragraph, all twenty-two rows with their declaration and paper line, the six descriptors the declaration-level pass shrank, and the five-minute check. The entry point; `APPENDIX_ROWS.md` is the detail behind it. |
| `PRESSURE_RECOVERY_EXPANDED.md` | `gradient_recovery` at proof-term level: eleven stages, each with its declaration, its hypotheses, and what it actually does. |
| `PRESSURE_FLUX_BRIDGE.md` | The consumer side: how the recovered pairing becomes the cutoff flux, how the flux is bounded, and how the closure consumes the bound. Read through the closure itself — commutator kernel, interpolation exponents, every constant (each explicit or monotone in the data norms), and the three sign questions, one of which corrected an earlier claim here. |
| `SECTION7_ROWS.md` | The three rows that stay `partial` for one reason: the development names the fields, not the maps. Reads the clause `AUDIT_LOG.md` E158 left unchecked — §7's pressure coefficient — and finds it declared, proved to give (7.5), and used as every wave block's pressure; then says exactly what remains unmatched in each row and whether any consumer needs the missing map. |
| `SECTION10_ROWS.md` | §10's six rows at proof-term level: the candidate constructed clause by clause, the cutoff extension, the energy chain with the paper's own constants, the comparison, and the periodisation. Finds Lemma 10.2's missing support statement confined to `CandidateFromLimits` and not consumed by Lemma 10.3 or by Theorem 1.1. |
| `SECTION9_ROWS.md` | §9's eight rows: the three class memberships of Proposition 9.1, Lemma 9.2's missing half-loss, Proposition 9.3's copy-level versus global cancellation, the stage ledger's definitions, Lemma 9.7's concrete inexpressibility node, the printed loss compared symbol by symbol with the three code losses, and the summed field. |
| `SECTION8_ROWS.md` | §8's eight rows, split into what is proved and what is received: the mean residual derived from averaging, the primitive's exact divergence identities, the pressure residual as an identity about `graphDr`, both flux moments about the actual residual, `c_ρ` never differentiated alone, and the five-row solve. Records the one non-paper loss in §8: the inverse costs `m+5`, not `m+4`. |
| `SECTION6_ROWS.md` | §6's four rows: the slot system as an inhabited structure with the radius as a field, the corrected bridge from a nonzero product rather than a closed support, the missing `CommonTorusDescent` predicate, the 2250-label count against the paper's `C·S_ref³`, and the six-clause algebra. |
| `SECTION5_ROWS.md` | §5's two rows: Lemma 5.1's solve as a structure with the cone-margin interval chosen elsewhere, and Proposition 5.3's printed exponent as a definition with `K_m = m + 2 + 2h`. |
| `THEOREM_ASSEMBLY.md` | The top of the dependency term: `theorem_1_1` is four lines, builds its candidate once at `ν = 1`, and reaches every `ν` by the spatial dilation whose competitor-normalisation also proves the no-global clause. Records that the periodic candidate carries no energy field, so the energy bound is re-proved at the whole-space level, and that `theorem_1_1` discards the initial-rest clause the periodic corollary consumes. Part II opens the interior: the two construction arguments, the twenty-four-field inventory with each producer, and the four-layer choice census. §§16–17 then open the finite-stage witness and the endpoint branch; §18 names the three carrier scales; §19 traces the three raw bounds to their producers; §20 reconciles Theorem 1.1 clause by clause and all sixteen steps; §21 reads the two current bounds' per-mode bodies and names the four helper bounds that remain `derived`. |
| `BACKLOG.md` | Twenty-six queued items for both folders, each with a done-condition: the checkers that close the known gaps, the interior of `actualStageEstimates`, the per-mode bodies under the two current bounds, and the appendix rows still open. Twenty-five are closed; the one left is the PDF sidecar guard, blocked on a TeX/pandoc build. |
| `check_invariants.py` | The handoff §7 invariants as a script: the appendix's twenty-two row ids, both pins there, the upstream pin and no-defect sentence in the two-page front door, the no-defect rule here, and the checked-out clone pins. `--root` for a negative test, `--no-git` to skip the clones. |
| `check_all.py` | The single entry point: the anchor check, the invariants, the document lints and the ledger check, each printed as one `ok` line, with 0 only if all four pass. |
| `check_docs.py` | The six checks, each with a planted-failure test: public hashes, Euler wording, E-number integrity, the six named placements, appendix index/detail parity, and the twenty-four-field `StageEstimates` inventory (order-sensitive, no existential). `--proof-dir` / `--audit-dir` / `--lean-root` / `--extra` build the negative fixtures. |
| `APPENDIX_ROWS.md` | Appendices A–C's twenty-two rows, grouped by what is missing: unstated normalisations, complex-analyticity, bundles of inequalities proved one by one, and absent support or endpoint statements. §5 re-opens the four rows that were `unverified` and corrects which module each names; §6 opens thirteen more — A.1, A.9 and C.1 become `read`, and B.5, B.6, B.7, B.8, B.3, B.1, C.3 have their fragments corrected; §7 opens the last five, where A.2 is complete and B.4's quantifier order is proved. All twenty-two are open: five `placed`, seventeen `partial` with the missing bundle named; §8 places A.6. |

## Why this order

`gradient_recovery` first, because it is the one step a PDE reader cannot check
from the front door and the one a Lean reader said they stopped at. Everything
else in `NEXT.md`'s deferred list is either waiting on a human or is prose polish.

`THEOREM_ASSEMBLY.md` last, because it is the only file that reads downward from
the theorem rather than upward from a paper section. It closes the one item the
section maps could not: the paper has no section after §10, so the only thing
left unopened was the top of the term. Part II (§§11–21) opens the interior one
level — the `StageEstimates` record, the three chosen constant families, the
endpoint branch, the raw-bound producers, the clause/step reconciliation, and the
per-mode bodies under the two current bounds — and leaves only the four helper
bounds beneath them named.

`SECTION7_ROWS.md` next, because it is the one place where a row's *recorded
reason* changes: Proposition 7.2 was partial on two unmatched clauses and is now
partial on one, of the same species as Lemma 9.7.
