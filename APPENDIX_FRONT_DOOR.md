# Appendices A–C: twenty-two rows, each at a line

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt`, Appendices A–C
**Detail.** `APPENDIX_ROWS.md` — §§5–7 are the declaration-level passes this page indexes.
**Status.** All twenty-two rows opened at `f9e8bc5`. Five `placed`, seventeen `partial` with the
missing bundle named. Nothing compiled. No defect claimed.

**The argument in one paragraph.** The appendices build the objects the main proof consumes: an
invertible moment matrix at separated exponents (A.1) and a unique smooth branch that repairs
near-zero moments (A.2); the heat exterior's endpoint jets (A.4, A.6) and the flat primitive with
its printed `1/2` (A.9); the axis series with its differential equation (B.1), its scaled solution
(B.2), its model bounds (B.3), its exit (B.5) and its common analytic rectangle (B.6); and the
stress cone, first as a compact loop family (C.1), then restored after a radial patch (C.2), then
tested (C.3). Every one of those now has a declaration at a cited line. Five rows are the paper's
statement outright. The other seventeen are the display's *bundle* — a conjunction of clauses the
tree proves one by one, or a normalisation it never states — and each row below names which.

**To check a row in five minutes.** Open the anchor and read the declaration's statement. Read the
paper line. If the label says `partial`, search the module for the missing object; if it is absent,
that is a missing statement, not a false one. Two rows need outside reading and say so: A.8
(support of a limit tensor) and C.2 (an `O(N⁻¹)` rate).

## Appendix A — profiles, moments, heat exterior

| Row | Declaration | Label |
|---|---|---|
| A.1 `ns.txt:6413` | `PowerMomentMatrix.lean:261` `bumpMomentMatrix_det_ne_zero`; `SmoothPowerMomentMatrix.lean:178` `matrix_inverse_contDiffOn`; exponential versions at `ExponentialMomentMatrix.lean:72`, `SmoothExponentialMomentMatrix.lean:80` | `placed` — read |
| A.2 `ns.txt:6459` | `ClosedIntervalMomentRepair.lean:151` `exists_smooth_same_branch`; linear case `:210` | `placed` — read |
| A.3 `ns.txt:6491` | `FiveProfileMoments.lean:202` `momentMatrix_det_ne_zero`, `:221` `matrixEquiv_apply` | `partial` — printed normalisers, `U₀ = 0` |
| A.4 `ns.txt:6622` | `AppendixHeatResults.lean:66` `endpoint_derivatives`, `:89` `uniform_positive_derivative_bound`, `:143` `small_argument_remainder` | `partial` — order (A.6), profile, stage boundaries, patches |
| A.5 `ns.txt:6752` | `PressureDatum.lean:401` `manuscript_prefix_bound`, `pressure_le_of_ideal_prefix`, `ideal_prefix_mass` | `partial` — analyticity, evenness, `Π₀` independence, `Π′₀` sign |
| A.6 `ns.txt:6975` | `RadialHeatProfile.lean:624` `radial_heat_equation`, `RadialHeatProfile.lean:635` `forward_radial_heat_equation`, `RadialHeatProfile.lean:660` `radialProfile_derivative_neg`; `HeatProfileExtension.lean:242` `physicalProfile_contDiffOn` | `placed` — read |
| A.7 `ns.txt:7019` | `TerminalEdgeFactor.lean:1256` `profileStress_factorization`, `:1467` `profile_uniform_cone`, `:1659` `profile_true_cone` | `partial` — three-bump compensation through `y = 1/2` |
| A.8 `ns.txt:7102` | `TerminalEdgeFactor.lean:1651` `profileP`, `:1654` `profileJ` | `partial` — limit-tensor support, exact moment hypotheses |
| A.9 `ns.txt:7179` | `FlatPrimitivePaper.lean:76` `exists_factor_on_rectangle` | `placed` — read |
| A.10 `ns.txt:7206` | `TerminalEdgePaper.lean:16` `profileStress_lower_bound` | `partial` — upper bound, `T_z/T_θ → 0`, cone margin |

## Appendix B — the axis series and the exit

| Row | Declaration | Label |
|---|---|---|
| B.1 `ns.txt:7341` | `AxisSeries.lean:163` `bessel_ode`, `bessel_contiguous`, `second_deriv_bessel` | `partial` — the `B_ρ` algebra, mixed bound (B.6) |
| B.2 `ns.txt:7428` | `NaturalAxisBridge.lean:716` `exists_scaled_profiles`; `AxisJointAnalytic.lean:101` `profile_analyticOnNhd` | `partial` — `C₀(Λ)` threshold, (B.12)/(B.13) |
| B.3 `ns.txt:7522` | `AxisModelBounds.lean:45` `profile_bounds`, `:55` `model_bounds`; `S_q` clause in `NaturalExitBounds` `Estimates.source_lower` | `partial` — `p₁`, `n_s`, (B.19) |
| B.4 `ns.txt:7612` | `ReferenceEndpointRate.lean:156` `exists_linear_Ck_constants`, `:226` `exists_endpointLog_bound`, `:275` `exists_entrance_envelope` | `partial` — (B.23) as three inequalities |
| B.5 `ns.txt:7671` | `NaturalExitBounds.lean:155` `exists_exit` into `Estimates` | `partial` — `T₀ = e_aB₀` identity, `a = .8`, `D_XU = 0` |
| B.6 `ns.txt:7753` | `NaturalAxisJointAnalytic.lean:126` `exists_common_joint_analytic_profiles` | `partial` — cone/factorization, reserve rectangle |
| B.7 `ns.txt:7784` | `NaturalExitBounds.lean:230` `ideal_prefix_exit`, `Estimates.regular_lag_bounds` | `partial` — `C^join_k(Λ)(t₁+κ₀+ω_fin)` |
| B.8 `ns.txt:7837` | `ParameterizedMomentRepair.lean:16` `exists_smooth_uniform_branch`, `:45` `same_branch_finite_jet_bound` | `partial` — five-moment agreement with (A.7) |
| B.10 `ns.txt:7941` | `NominalProfile.lean:128` `exists_axis_stage`, `:2481` `Witness`; `NominalConeAssembly.lean:1517` `exists_nominal_cone` | `partial` — (B.40) order, `log(X/X_R) = −5` |

## Appendix C — the true cone

| Row | Declaration | Label |
|---|---|---|
| C.1 `ns.txt:7989` | `TrueConeLoopPaper.lean:21` `exists_local_family_with_margin`, `uniform_boundary_collar` | `placed` — read |
| C.2 `ns.txt:8102` | `ModulatedExterior.lean:28` `integral_equal_after` through `:115`; `ModulatedProfileAssembly.lean:1126` `exists_modulated_profile` | `partial` — `O(N⁻¹)` rate before the patch |
| C.3 `ns.txt:8233` | `SeedConePaper.lean:37` `admissible_iff`, `compact_large_lag`; `TrueConeLoopPaper` | `partial` — Theorem 4.6 for the final profiles, (C.19), edge directions |

## What the pass changed

Six rows had their missing bundle shrink without their label moving: **B.6** (the analytic clause
is one declaration), **B.8** (the branch is proved, the moments are not), **B.5** (a seven-field
`Estimates`), **B.7** (the prefix is constructed, not assumed), **B.3** (`c₀` derived from the
cubic endpoint, `S_q` located), **C.3** (the seed test is the paper's own, with a compact
threshold). `APPENDIX_ROWS.md` §6 and §7 give each a paragraph. A.3, A.7, A.8, B.1 and B.4 kept
their labels and gained sharper fragments; A.7's cone is proved for the *actual* terminal stress
and B.4's quantifier order is the paper's. A.6 is the one label that moved: §8 of the detail
places it, because `RadialHeatProfile` proves the heat equation, the monotonicity and the
closed-interval smoothness that the earlier pass had recorded as missing.

## What this page does not claim

- No recompilation and, outside the four `read` rows, no proof-term replay.
- An absent bundle is a missing statement, not a false one. The seventeen `partial` rows each
  state a display the tree never assembles as one object; the audit's standing finding is that a
  defect *would* hide here, not that one has been found.
- No ledger change. `ns-audit` stays at `92cbc06d`; the only later addition there is an errata note
  on B.6 in `CROSSWALK.md`, which changes no row and no count.
