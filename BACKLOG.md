# Work backlog — ns-audit / ns-proof

Created 30 November 2026. Twenty-six items, ordered by dependency rather than
importance. Each item has a done-condition that a check or a document can
verify, so "done" does not mean "felt finished". Twenty-five are closed as of the
fifth pass; one remains.

**Rules that bind every item.** No item may move a ledger count or edit a
document frozen for readers at `92cbc06d`; where it would, it is marked
**blocked** and stays queued. No item may add a claim that upstream proves
something false. `read` still means statement and proof term followed; `derived`
still means reconstructed from statements; `unverified` still means named only.

**Status.** `[done]` means the done-condition was checked in this pass. `[next]`
means it is the next tranche. `[blocked]` names what it waits on.

## Numeration and checks

1. **[done] `check_invariants.py`.** The handoff §7 invariants as one script:
   the appendix's twenty-two row ids, both pins in the appendix, the upstream
   pin and no-defect sentence in the two-page front door, the no-defect rule in
   `README.md`, and the two checked-out clone pins. Done when the script passes
   on the real tree and fails on a copy with one appendix row renamed.
2. **[done] `ns-proof` under version control.** Local repository, branch `main`,
   no remote. Done when `git status --short` is clean and the first commit
   contains every document plus both checkers.
3. **[done] Theorem 1.1 interior seam.** `THEOREM_ASSEMBLY.md` §§11–15: the two
   construction arguments, `StageEstimates`' twenty-four fields, the three
   chosen constant families, and the derived endpoint branch. Done when every
   new anchor resolves and §15 names what stays `unverified`.
4. **[done] This backlog.** Twenty-five items at creation, with done-conditions,
   mirrored in the session tracker; item 26 was added in the fifth pass. Done
   when both lists name the same items.
5. **[done] One check entry point.** `check_all.py` runs the ledger check, the
   anchor check, the invariants check and the document lints with one exit
   status. Done when one command from a clean tree prints four ok lines and
   returns 0 only if all four pass.
6. **[done] Narrative-count guard.** `ledger_check.py` now matches the three
   canonical count sentences and compares every captured number with the
   sentinel. A planted "Thirty-two are placed" fails with
   `MANUSCRIPT.tex: narrative says 'Thirty-two' for placed, ledger has 40`;
   the real tree passes. The guard also found a real drift: MANUSCRIPT's
   limits sentence said 37 unread (32 unplaced, 6 partial-unread); it is now
   corrected to 33 unread (32 partial-unread, 1 partial-inexpressible).
7. **PDF guard beyond the front door.** The sidecar-hash and commit-order check
   covers `UNIQUENESS_PROOF_MAP_SHORT.pdf` only. Add sidecars for `CAVEMAN.pdf`,
   `LAYMAN.pdf` and `MANUSCRIPT.pdf`. Blocked on: the typeset workflow mapping
   each PDF to its source. Done when a stale PDF fails the check.
8. **[done] `cited=0` in the sentinel.** The regex now requires
   `placed=N cited=0 weaker=...` and all seven documents carry it. A README
   with the field removed fails as "no ledger sentinel"; the tree passes.
   `CROSSWALK.md` and `NEXT.md` are committed at HEAD plus the sentinel only,
   so their deliberate uncommitted errata are untouched.
9. **[done] Public-hash lint.** Every 7–12 hex token in a `ns-proof` document
   (the working note `BACKLOG.md` excluded) must resolve in `.tmp-public`, be
   the pinned upstream hash, or be allowlisted with a reason (`1152000` is a
   printed fraction denominator). Done when a planted private commit
   (`7828240`) fails and the current tree passes — both checked.
10. **[done] Forbidden Euler wording lint.** Fail if a document says the formal
    Euler lifespan class is larger, smaller or bigger than the paper's, or
    asserts a mathematical error; denials do not match. Done when
    `belongs to the bigger pool` and `is the one for the larger class` both fail
    and the tree passes — both checked.
11. **[done] E-number integrity.** Every `E<n>` cited in `README.md` /
    `MANUSCRIPT.tex` exists in `AUDIT_LOG.md`, and no number has two entry
    headings once tight range banners (`## E11–E45`, no spaces) are excluded.
    E55's own title names E54 after an em dash and is an entry, not a banner.
    Done when a planted `E999` fails and the tree passes — both checked.
12. **[done] Named spot-check of the six exact placements.** Check declarations
    by name, not just line: `bumpMomentMatrix_det_ne_zero` (:261),
    `exists_smooth_same_branch` (:151), `exists_factor_on_rectangle` (:76),
    `exists_local_family_with_margin` (:21), `local_theorem` (:179), and Lemma
    4.11's `uniform_boundary_collar` (:60). Done when all six resolve at the pin
    and a removed name fails — both checked.
13. **[done] Appendix index/detail parity.** Row ids and labels in
    `APPENDIX_FRONT_DOOR.md` must match `APPENDIX_ROWS.md` (22 rows, 4 placed).
    Done when a label changed in one file only fails — checked.

## The interior of the construction

14. **[done] `StageEstimates` field inventory.** `THEOREM_ASSEMBLY.md` §12.1 lists
    all twenty-four fields with declaration line, kind (12 values, 7
    properties, 3 bounds, 2 rates) and producer line; none is an existential.
    `check_docs.py` compares the list, and its order, against
    `MixedCandidateAssembly.lean`. Done when the count is mechanical — checked.
15. **[done] `actualStageEstimates` to each raw bound.** §19 traces
    `actualStageEstimates` (`:684`) through `stageEstimates_of_component_bounds`
    (`:402`) and `represented_raw_bounds` (`:350`) to the three conjuncts and
    assigns them at `:416`–`:418`. The A/P inputs are `current_potential_bound`
    (`:627`) and `current_pressure_bound` (`:647`); the direct bound needs none.
    Each bound's loss is identified as `K_m`-shaped, with the printed `ℓ_m` one
    level up in `actual_increment_bound`. Done when each is traced — checked.
16. **[done] `Classical.choose` census.** §13.1 lists the four nesting layers:
    `choose_mode_constants` (`:467`), the two local mode bounds (`:489`, `:512`),
    the two current bounds (`:627`, `:647`), and `represented_raw_bounds`
    (`:350`) projected at `:391`–`:394`. The only constraints stated of the
    three families are nonnegativity and their bounds;
    `actualStageEstimates_ledger` (`:727`) records six `rfl` equalities and none
    is about a constant. Done when finding 1 has a term-level table — checked.
17. **[done] Exponent and dimension audit.** `SECTION9_ROWS.md` §6.1 compares
    the three losses with `ℓ_m = 2A + (m+1)(1+3h/2)`: `physicalLoss` is
    identical; `potentialLoss` and `pressureLoss` are `K_m`-shaped `max` losses
    with no printed symbol; `paperLoss` is the cumulative object. Done when each
    difference is stated — checked.
18. **[done] Finite-stage witness body.** §16 reads
    `exists_candidate_witness_of_finite_stages` (`GermCandidateAssembly.lean:164`):
    the schedule is `E.exists_schedule` (`MixedCandidateAssembly.lean:67`), the
    doubling is its `:72`, and the two vanishing-jet clauses are `:75` and `:76`.
    The body builds the three endpoint families and the blowup; no extra
    hypothesis is added. Done when the choice, the doubling and both vanishing
    clauses are anchored — checked.
19. **[done] Endpoint branch body.** §17 enumerates the hypotheses of
    `actual_germ_stage_endpoints_of_estimates` (`GermEndpointInputs.lean:436`):
    the fixed run, the five field sequences, `E`, and exactly three `EqOn`
    initial-stage equalities. The body derives every extension from
    `PhysicalJets.of_rawStage` on the record's three bounds (`:463`, `:466`,
    `:469`); no endpoint-existence hypothesis remains. Done when the list is
    read from the term — checked.
20. **[done] Carrier data.** §18 anchors `geometricThreshold`
    (`ActualCarrierGeometry.lean:26`), `firstBand`
    (`ActualCandidateConstruction.lean:142`) and `qbig` (`:155`), states each
    role, and records `residualBand` (`:165`) and the `2 * Q(residualBand) =
    qbig` identity. `runData` (`ActualCandidateAssembly.lean:476`) and
    `meanCycleInput` (`:483`) are read at the record level. Done when each has
    a definition anchor and a role — checked.

## The appendix rows still open

21. **[done] A.4 / A.6 heat exterior.** A.4's order clause is recorded absent:
    no declaration enumerates (A.6); `exists_axis_stage` uses floors and
    `eventually_matching_geometry` only says the amplitude may be chosen later.
    A.6 moves to `placed`: `RadialHeatProfile` proves `profile_contDiffOn`,
    `radial_heat_equation` (`:624`), `radialProfile_derivative_neg` (`:660`)
    and `scaled_forward_radial_heat_equation` (`:714`), and
    `physicalProfile_contDiffOn` covers all η. Done when each clause is
    anchored or recorded absent — both, in §8.
22. **[done] B.10 nominal profile.** Three clauses: the (B.40) order is absent
    as a declaration; `matchRadius` (`NominalProfile.lean:144`) is defined and
    has no consumer, so the exact `log(X/X_R) = −5` match is not a theorem; and
    `continuation_first_at_Xi` (`NominalConeAssembly.lean:173`) proves `p₁ > 2`
    at `Xi` only, not along (B.34). All three recorded absent in §8; the row
    stays `partial`.
23. **[done] C.2 modulated exterior.** The `O(N⁻¹)` rate is absent:
    `exists_modulated_profile` (`ModulatedProfileAssembly.lean:1126`) has no
    frequency parameter or `≤ C/N` clause, and `SmallControl`
    (`MatchingDebtBounds.lean:510`) takes `N` as the derivative order of
    `SmallLogControl` (`TransitionRamp.lean:1275`), not the paper's phase. The
    rate is neither before nor after the patch; §8 records it absent.
24. **[done] Lemma 9.7 inexpressibility.** §5 gives the node: the proof term of
    `current_pressure_bound`, whose (9.16) inversion of the second-order `Q²A`
    consumes input orders that are not its output order. No declaration states
    the count; `pressure_bound` indexes one order. Done when the gap is
    checkable from the note — checked.
25. **[done] Statement and inference reconciliation.** §20 maps the twelve
    `CandidateProperties` fields, records the three interval/convention
    differences, follows the rest clause into `PeriodicPaperTheorem.lean:158`,
    and tables all sixteen steps with one declaration each and its
    `PROOF_STEPS` verdict. Records three citation slips in the frozen file
    without editing it. Done when no clause and no step is unanchored — checked.
26. **[done] The two current bounds' per-mode bodies.** `THEOREM_ASSEMBLY.md` §21
    reads `current_potential_mode_bound` (`ActualCurrentParticularBounds.lean:873`)
    and `current_pressure_mode_bound` (`:939`): the statement, the constant's
    quantifier order, the nominal-annulus split, the zero-germ branch, the
    `currentLoss` exponent, and the consumer chain through the harmonic sum
    (`GluedStageEstimates.lean:489` / `:512`), `glued_bound_of_local` (`:454`) and
    `weaken_bound` (`ActualPhysicalStageBounds.lean:130`). The two native bounds and
    the two chart-copy bounds they apply stay `derived`. Done when each body is
    followed to its exponent identity — checked. Item 7 (PDF sidecars) remains
    blocked.
