# Appendices A–C: the twenty-two rows, grouped by what is missing

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt` Appendices A, B, C
**Audit.** `ns-audit-public@92cbc06d` (E91, E92, E170)
**Status.** `read` for A.1, A.2, A.6, A.9 and C.1; `derived` for the rest of §§1–4. Sections 5–8
re-open all twenty-two rows at declaration level. Nothing compiled. No defect claimed.

E170 closed the queue by reading all thirty-two remaining rows at statement level: six placed
exactly, twenty-six `partial-unread`, each with its declared fragment and its missing bundle named.
The appendix rows are twenty-two of those. Sections 1–4 do not re-read them; they record the
classification with the labels this folder uses and group the missing bundles by kind. Section 5
is a second pass over the four rows that had been left `unverified` here — the only rows in this
file where the label meant that even the declaration had not been opened. Sections 6 and 7 open
the other eighteen.

**Read the labels literally.** Outside §§5–7, `derived` here means: E170's statement-level reading is the source,
and I have checked that the named declaration exists and is the right kind of object. It does not
mean the bundle was matched, and it does not mean the proof was followed.

---

## 1. Appendix A — profiles, moments, and the axis

| Row | Paper | Declared fragment | Missing bundle | Label |
|---|---|---|---|---|
| A.1 | `ns.txt:6413` | `PowerMomentMatrix.lean:261` `bumpMomentMatrix_det_ne_zero`; `ExponentialMomentMatrix.lean:72` `expBumpMomentMatrix_det_ne_zero`; `SmoothPowerMomentMatrix.lean:178` and `SmoothExponentialMomentMatrix.lean:80` `matrix_inverse_contDiffOn` | none — distinct exponents, separated bumps, nonzero determinant, smooth inverse with fixed parameter jets | placed — `read` (§6) |
| A.2 | `ns.txt:6459` | `ClosedIntervalMomentRepair.lean:151` `exists_smooth_same_branch`, `ClosedIntervalMomentRepair.lean:210` `linear_solution` | none — `D.Small 0` is `8‖·‖²·‖·‖·‖·‖ ≤ 1`; one smooth branch, uniqueness in the `2β₀d₀` ball, iteration from zero, `2β_kd_k` at every `k` | placed — `read` (§7) |
| A.3 | `ns.txt:6491` | `FiveProfileMoments.lean:202` `momentMatrix_det_ne_zero`, `FiveProfileMoments.lean:221` `matrixEquiv_apply` | the printed normalizers `(ρ, ρ^{3/2}, ρ^{3/2}, ρ, 1)` and the `U₀ = 0` statement that three `E`-corrections prescribe `(I,S,Cₚ)` while preserving `M,J`, as one theorem | partial — matrix half read (§7) |
| A.4 | `ns.txt:6622` | `AppendixHeatResults.lean:66` `endpoint_derivatives`; `AppendixHeatResults.lean:143` `small_argument_remainder` — the heat endpoint jets only | the finite choices in the order (A.6), the §A.2 profile, its stage boundaries and patches | partial (§5) |
| A.5 | `ns.txt:6752` | `PressureDatum.lean:401` `manuscript_prefix_bound`, `pressure_le_of_ideal_prefix`, `pressure_neg_of_ideal_prefix`, `ideal_prefix_mass`, `deriv_pressure_neg`, `deriv_pressure_zero` | analyticity on a complex neighbourhood, evenness, `Π₀` independence of `X_R`, and the `Π′₀` sign as one statement | partial — bound derived (§6) |
| A.6 | `ns.txt:6975` | `RadialHeatProfile.lean:121` `profile_pos`; `RadialHeatProfile.lean:226` `profile_contDiffOn`; `RadialHeatProfile.lean:234` `profile_derivative_bound`; `RadialHeatProfile.lean:624` `radial_heat_equation`; `RadialHeatProfile.lean:635` `forward_radial_heat_equation`; `RadialHeatProfile.lean:660` `radialProfile_derivative_neg`; `RadialHeatProfile.lean:695` `radialProfile_source_formula`; `RadialHeatProfile.lean:714` `scaled_forward_radial_heat_equation`; `RadialHeatProfile.lean:727` `scaled_radialProfile_derivative_neg`; `HeatProfileExtension.lean:242` `physicalProfile_contDiffOn`; `HeatProfileExtension.lean:249` `physicalProfile_eq_profile` | none — H positivity and endpoint smoothness, uniform derivative bounds, the forward heat equation with the constant, `K_r < 0`, and the `(X, η)` profile on all η; the `Epow · H` product is the two factors multiplied, not a separate declaration | placed — `read` (§8) |
| A.7 | `ns.txt:7019` | `TerminalEdgeFactor.lean:1256` `profileStress_factorization`, `TerminalEdgeFactor.lean:1467` `profile_uniform_cone`, `TerminalEdgeFactor.lean:1659` `profile_true_cone`; `FlatPrimitivePaper` | the three-bump compensation preserving `M, J, S(∞), Cₚ(∞)` and the renormalized angular moment, with the cone maintained through `y = 1/2` | partial — factorization and cone read (§7) |
| A.8 | `ns.txt:7102` | `TerminalEdgeFactor.lean:1651` `profileP`, `TerminalEdgeFactor.lean:1654` `profileJ`, `physicalStress_jets` | the support statement for the limit tensors and the exact moment hypotheses as one declaration | partial — primitives located (§7) |
| A.9 | `ns.txt:7179` | `FlatPrimitivePaper.lean:76` `exists_factor_on_rectangle` | none — the explicit `1/2`, `e^{−c/δ²}`, `δ^{3−j}`, endpoint value `b(0,η)/c`, smoothness, and every fixed mixed jet bound on the compact rectangle | placed — `read` (§6) |
| A.10 | `ns.txt:7206` | `TerminalEdgePaper.lean:16` `profileStress_lower_bound` | the upper bound `|∂_I T₀| ≤ C_I e^{−4/δ²} δ^{−N_I}`, the ratio `T₀,z/T₀,θ → 0`, and the cone margin as one bundle | partial — lower bound proved (§6) |

**What Appendix A actually establishes.** Three things, in the tree's own division: the moment
matrix is invertible for separated bumps at distinct exponents (A.1), the near-zero repair has a
unique smooth branch with explicit radii (A.2), and the flat primitive factors with the paper's
exponential smallness (A.9). The partials are the profile *bundles* — the construction itself (A.4),
normalisation (A.3), complex-analyticity and sign (A.5), the heat kernel's ODE and monotonicity
(A.6), the three-bump compensation (A.7), the limit-tensor support (A.8), and the stress upper
bound plus ratio (A.10).

## 2. Appendix B — the axis series and the exit

| Row | Paper | Declared fragment | Missing bundle | Label |
|---|---|---|---|---|
| B.1 | `ns.txt:7341` | `AxisSeries.lean:163` `bessel_ode`, `bessel_contiguous`, `second_deriv_bessel`; `AxisInverseFactors` | the full `B_ρ` algebra (multiplication, averaging, `Y`, `I`, `∂_ηI`) and the mixed bound (B.6) as one statement | partial — ODE read (§6) |
| B.2 | `ns.txt:7428` | `NaturalAxisBridge.lean:716` `exists_scaled_profiles`; `AxisJointAnalytic.lean:101` `profile_analyticOnNhd` | the paper's `C₀(Λ)` threshold and (B.12)/(B.13) as one statement | partial, fragment corrected (§5) |
| B.3 | `ns.txt:7522` | `AxisModelBounds.lean:45` `profile_bounds`, `model_bounds`; `NaturalExitBounds` `Estimates.source_lower` for the `S_q` clause | the `p₁`, `n_s` bounds and the endpoint inequality (B.19) as one bundle | partial — `c₀` and `S_q` located (§6) |
| B.4 | `ns.txt:7612` | `ReferenceEndpointRate.lean:69` `exists_reference_axialStock_bound`, `ReferenceEndpointRate.lean:156` `exists_linear_Ck_constants`, `ReferenceEndpointRate.lean:226` `exists_endpointLog_bound`, `ReferenceEndpointRate.lean:275` `exists_entrance_envelope` | (B.23) as three inequalities in one statement — the tree bundles the two `join:scale-envelope` conclusions | partial — quantifier order proved (§7) |
| B.5 | `ns.txt:7671` | `NaturalExitBounds.lean:155` `exists_exit` into the `Estimates` structure | the factorization `T₀ = e_aB₀` with `B₀(0,η) ≠ 0` as a displayed identity, and the endpoint values `a = .8`, `D_XU = 0` | partial — quantitative core proved (§6) |
| B.6 | `ns.txt:7753` | `NaturalAxisJointAnalytic.lean:126` `exists_common_joint_analytic_profiles` | the cone/factorization on `X₀ < X ≤ X₀e^{t_c}` and the reserve rectangle as one statement | partial — analytic half is one declaration (§6) |
| B.7 | `ns.txt:7784` | `NaturalExitBounds.lean:230` `ideal_prefix_exit`, `Estimates.regular_lag_bounds` | the `C^join_k(Λ)(t₁+κ₀+ω_fin)` transition-width term of (B.32) | partial — `C`-independent part proved (§6) |
| B.8 | `ns.txt:7837` | `ParameterizedMomentRepair.lean:16` `exists_smooth_uniform_branch`, `same_branch_finite_jet_bound`; `ClosedIntervalMomentRepair.lean:151` | exact agreement of all five radial moments with (A.7), the pressure datum, and the subsequent `Q_s, N_s` values, as one theorem | partial — branch proved (§6) |
| B.10 | `ns.txt:7941` | `NominalProfile.lean:128` `exists_axis_stage`; `NominalConeAssembly.lean:1517` `exists_nominal_cone` | the B.10 composite, the (B.40) order, and the exact `log(X/X_R) = −5` match | partial, composition of partials (§5) |

**What Appendix B actually establishes.** The axis series is summed and inverted with explicit
Bessel/profile estimates (B.1), the model constants are bounded (B.3), the exit exists (B.5), the
joint analytic profiles are common on a rectangle (B.6), and the ideal prefix has explicit lag
bounds (B.7). The partials are again bundles: the `B_ρ` algebra as one statement, the uniform
reference-width inequalities (B.4), the endpoint-value package (B.5), and the five-moment agreement
plus pressure datum (B.8).

## 3. Appendix C — the true cone and the flat primitive

| Row | Paper | Declared fragment | Missing bundle | Label |
|---|---|---|---|---|
| C.1 | `ns.txt:7989` | `TrueConeLoopPaper.lean:21` `exists_local_family_with_margin`; `uniform_boundary_collar` | none — one period-one family with prescribed mean, every loop in the admissible cone with a common positive margin, and the boundary collar | placed — `read` (§6) |
| C.2 | `ns.txt:8102` | `ModulatedExterior.lean:28` `integral_equal_after` through `ModulatedExterior.lean:115` `modified_pressure_after`; `ModulatedProfileAssembly.lean:1126` `exists_modulated_profile` | moment errors `O(N⁻¹)` before the patch, as one statement | partial, restoration half read (§5) |
| C.3 | `ns.txt:8233` | `SeedConePaper.lean:37` `admissible_iff`, `compact_large_lag`, `compact_large_lag_with_admissibility`; `TrueConeLoopPaper` | all four conclusions of Theorem 4.6 for the final profiles, including the weighted `ζ` bounds (C.19) and the edge directions | partial — seed half stronger (§6) |

**What Appendix C establishes.** The loop family is a real one-parameter family with a uniform cone
margin, and its collar agrees with the input (C.1). The seed cone's admissibility is an equivalence
(`SeedConePaper.admissible_iff`), and the final profiles inherit Theorem 4.6 except for the
weighted `ζ` bounds and the edge directions, which are the C.3 bundle. C.2's restoration half is
read in §5; its `O(N⁻¹)` rate is the missing statement.

---

## 4. The grouping, which is the point

E170's twenty-six partials are not twenty-six different failures. They fall into four kinds, and
the kind determines what a later reader should do:

1. **A normalisation or count is not a theorem.** A.3's normalizers, C.3's weighted bounds, 6.3's
   cubic label count. The object exists; the paper's displayed constant is not a declaration.
2. **Complex-analyticity is not stated as one clause.** A.5 (analyticity, evenness, `Π₀`
   independence, `Π′₀` sign). B.6 was the other row of this kind until §6: its joint analyticity
   on a common open rectangle is one declaration, uniform in `Λ` and `C`, and only the cone and
   factorization beside it stay a bundle.
3. **A bundle of inequalities is proved one by one.** A.7, A.10, B.3, B.4, B.7, B.8 (A.6 moved to `placed` in §8). Each
   inequality is a declaration; the conjunction the paper states is not.
4. **A support or endpoint statement is absent.** A.8's limit-tensor support, B.5's endpoint package,
   B.1's mixed bound.

None is an arithmetic error, and none is a consumer left without a bound it needs: the audit's
standing finding is that the partials are where a defect *would* hide, not that one has been found.
The distinction the whole audit keeps is unchanged — code fact, formalization limit, mathematical
error.

## 5. Second pass: the four rows that were marked `unverified`

These four were the only labels in this folder that meant "named, not opened". Each was opened at
`f9e8bc5`. Three turned out to name the wrong module for their substantive content; one named a
module that proves only a sub-part. None of the corrections is a defect claim.

| Row | Declaration(s) now read | What they prove | What stays a bundle | Revised label |
|---|---|---|---|---|
| A.4 | `AppendixHeatResults.lean:66` `endpoint_derivatives`; `AppendixHeatResults.lean:89` `uniform_positive_derivative_bound`; `AppendixHeatResults.lean:143` `small_argument_remainder` | the actual one-sided endpoint jets are `(-1)^n rising(h,n) rising(1+h,n)`; every positive-order jet is `O(h)` with an `h`-independent constant; the first-order Taylor estimate has an explicit quadratic remainder | the order (A.6) choices, the §A.2 construction of `U,E`, stage-boundary independence, the four unaltered patches, and the cone | partial — heat-endpoint fragment proved |
| B.2 | `NaturalAxisBridge.lean:716` `exists_scaled_profiles`; `AxisJointAnalytic.lean:101` `profile_analyticOnNhd` | a scaled solution with mixed-jet error `O(1/Λ)` for every `Λ ≥ Λ₀` and every radially constant amplitude in a fixed norm ball; joint real analyticity of the evaluated profile on the natural strip | the paper's `C₀(Λ)` amplitude threshold and the exact (B.12)/(B.13) form as one statement, including the unscaled `C_{r,s}Λ^{r-1}` conversion | partial — fragment corrected |
| B.10 | `NominalProfile.lean:128` `exists_axis_stage`; `NominalConeAssembly.lean:1517` `exists_nominal_cone`; `NominalProfile.lean:2481` `Witness` | an axis stage for every small `j` and every scale/normalization floor; a nominal witness carrying the joined profile, heat tail and separation, with the true cone on its active annulus | the B.10 composite itself: the (B.40) order, `p₁ > 2` preservation, and the exact `log(X/X_R) = −5` match as one statement | partial — composition of three partials |
| C.2 | `ModulatedExterior.lean:28` `integral_equal_after`; `ModulatedExterior.lean:49` `squared_swirl_anchor_of_rows`; `ModulatedExterior.lean:61` `pressure_equal_after`; `ModulatedExterior.lean:99` `modified_fields_after`; `ModulatedExterior.lean:105` `modified_mass_after`; `ModulatedExterior.lean:115` `modified_pressure_after`; `ModulatedProfileAssembly.lean:1126` `exists_modulated_profile` | exact restoration beyond the correction patch: `f,U` unchanged, mass and pressure carried by the actual integrals once the fifth row fixes the squared-swirl primitive; a concrete modulated profile with the true cone | the `O(N⁻¹)` profile-value error before the patch, as one statement; Lean's smallness there is an amplitude-driven vanishing debt (`MatchingDebtBounds.lean:510` `SmallControl`), not the paper's `1/N` rate | partial — restoration half read |

**A.4.** Proposition A.4 is the §A.2 construction, and the declarations `CROSSWALK.md`
names for it are all in `AppendixHeatResults`. Read, that module proves the heat-profile
endpoint jets and the half-line Taylor bound — `endpoint_derivatives` identifies the actual
iterated one-sided derivative, not a formal series — and nothing about the profile's stage
boundaries or patches. At proof-term level the row is therefore a partial whose declared
fragment is the heat sub-part. The nearest construction is the
`NominalProfile`/`BaseExterior` pipeline, which builds a profile with its own stage and patches
rather than the paper's (A.6) numbering.

**B.2.** `CROSSWALK.md` mapped this row to `AxisProfile`, and that module says what it does
not do: it "do not establish convergence of a formal power series, the nonlinear remainder
estimates, the contraction argument, or the full profile's cone margin." The read confirms it:
`AxisProfile.lean:38` `radialOperator_inverse` inverts the formal radial operator
coefficientwise, and `AxisProfile.lean:67` `profileCoeff_scaled_equation` proves the leading
angular series solves the scaled equation coefficient by coefficient. That is Proposition
5.1's algebra. The analytic content is in the two declarations the table now names; what keeps
the row partial is the quantifier: Lean's amplitude bound is uniform over a fixed norm ball
`‖a‖ ≤ M`, while the paper allows a threshold `C₀(Λ)` that can grow with `Λ`.

**B.10.** The paper's proof is one sentence — combine B.5 and B.8, preserve `p₁ > 2` along
(B.34), and apply B.6 — so B.10 cannot be more placed than its parts, and B.5, B.6 and B.8 are
all partial here. `AxisSeries.lean:163` `bessel_ode` and
`PowerMomentMatrix.lean:143` `powerEvaluationMatrix_det_ne_zero` are real theorems, but they
supply the Bessel equation and the moment matrix, not the continuation. The continuation is
`NominalProfile`'s stage and witness. The row is left partial because the composite statement
— with the (B.40) order and the exact matching radius — is nowhere one declaration.

**C.2.** The named modules in `CROSSWALK.md` (`MatchingConeBounds`, `ActivationCone`) prove
the shape-transition ramp and collar bounds: the same cone species, not the radial modulation.
The restoration half is `ModulatedExterior`. `integral_equal_after` is the mechanism — an
anchor equality plus tail equality gives the full integral equality — and it is used three
times: for mass, for pressure, and, through `squared_swirl_anchor_of_rows`, for the fifth row
that fixes the squared-swirl primitive once the pressure constant is fixed. `modified_fields_after`
says the fields are exactly the nominal ones beyond the patch, which is C.2's "unchanged"
clause. What the tree does not restate is the paper's `O(N⁻¹)` rate before the patch; the
development's modulation is exact on the patch and its smallness elsewhere is a vanishing
debt in the amplitude, not a `1/N` estimate. That is a missing statement, not a false one.

**Ledger note.** None of this changes `ns-audit`'s ledger. Its `placed` is statement-level and,
for A.4, B.2, B.10 and C.2, was made on a module-family basis (`CROSSWALK.md`'s "object,
declarations checked"). `partial` here means "not one declaration at proof-term level". The two
labels answer different questions, and in all four rows the missing item is a composition or a
rate, not a false step.

## 6. Opening the other thirteen

Section 5 moved four rows off `unverified`. This section opens most of what remained, in the
order the tables list them. Three rows are now `read` at proof-term level; the other ten confirm
their classification but change the fragment or the missing bundle. Five rows (A.2, A.3, A.7,
A.8, B.4) are left for §7.

### Two Appendix A rows that are whole theorems

**A.1 is the paper's rank argument, with weaker hypotheses than the paper uses.**
`PowerMomentMatrix.lean:261` `bumpMomentMatrix_det_ne_zero` takes injective exponents, `0 < l j`,
separated intervals `u i < l j`, continuity, nonnegativity, a point of nonvanishing, and support in
`Icc (l j) (u j)`; smoothness is not a hypothesis, and the docstring says so. The proof rewrites the
matrix as `intervalMomentMatrix` under the measure with density `β j` and applies the interval
theorem, so the paper's three sentences are one declaration, not a composition.
`ExponentialMomentMatrix.lean:72` is the same statement for `e^{a t}` weights in log coordinates,
and drops the positivity of the lower limits. The smooth-inverse half the paper also states is
`SmoothPowerMomentMatrix.lean:178` and `SmoothExponentialMomentMatrix.lean:80`: `ContDiffOn ∞`
of `p ↦ (D.matrix p)⁻¹` on an open parameter set, with `compact_inverse_jets_bound` giving every
fixed jet a uniform bound on a compact parameter set — the fixed-parameter jets the paper asks
for. A.1 is `placed` and now `read`.

**A.9 is the identity with the constant in the statement.**
`FlatPrimitivePaper.lean:76` `exists_factor_on_rectangle` returns `B` with `ContDiff ℝ ∞ B`,
`B (p, 0) = b (p, 0) / c` on the compact `K`, the exact displayed identity
`∫₀^δ (e^{-c/u²}/u^j) b(p,u) = (1/2) e^{-c/δ²} δ^{3-j} B(p,δ)` for `δ ∈ (0, δ₀]`, and for every
`n` a constant `C ≥ 0` bounding `‖iteratedFDeriv n B (p,δ)‖` on `K × [0,δ₀]`. The `1/2` is in the
conclusion rather than assembled in the proof, and the coefficient data is required only on a
neighbourhood of the compact rectangle (`smooth_extension_on_compact` extends it). A.9 is
`placed` and now `read`.

### Appendix B: three fragments that are stronger than recorded

**B.6's analytic clause is one declaration.**
`NaturalAxisJointAnalytic.lean:126` `exists_common_joint_analytic_profiles` produces `δ`, `σ`, the
cutoff condition, the input bundle `d`, `Λ₀ > 0`, and **one** open `Ω` with
`Icc 0 (41/10) ×ˢ Icc (-1) 1 ⊆ Ω`, such that for every `Λ ≥ Λ₀` and every `C` above the
normalization threshold there is a profile with `phi`, `u`, `average`, `pressure` analytic on `Ω`
and `f`, `U`, `Ubar`, `Pi` analytic on `domain Λ`, all in a single conjunction. That is the
paper's common-neighbourhood assertion, uniform in the scale and the normalization, in one
theorem. §4's grouping listed B.6 beside A.5 as a regularity clause that is never stated as one
clause; for B.6 that is no longer true. What remains is the cone and factorization on
`X₀ < X ≤ X₀e^{t_c}` and the reserve rectangle, which are B.5's and B.2's partials.

**B.8's branch is proved; the moments are not.**
`ParameterizedMomentRepair.lean:16` `exists_smooth_uniform_branch` is the parameterized repair
itself: for an arbitrary closed parameter set `S`, one `c : P → E` that is `ContDiffOn ∞` on `S`,
solves `B p (c p) + A p (c p) (c p) = d p` at every `p ∈ S`, obeys the printed `2ν‖d p‖` bound,
and is unique among functions in the `2νδ` ball — all under the scalar condition
`8ν²qδ ≤ 1`. `same_branch_finite_jet_bound` then transfers the exact finite-jet estimate to a
slice chosen in the common ball. So the row's missing bundle is not the branch: it is the exact
agreement of all five radial moments with (A.7) and the pressure datum, as one statement.

**B.5's quantitative core is a seven-field structure.**
`NaturalExitBounds.lean:155` `exists_exit` returns `E : EntranceProfile d Λ C` and
`Estimates d E B` with: `1/8 < φ`; `19/20 · L · Λ · χ + 5/2 < Sq`; `lowerConstant ≤ p₁/X`;
`0 < p₁ ≤ B 0`; the `ns` error `O(1/Λ)` with the printed jet bound; `2 + 1/4 < coneSize`; and
`parameter_jets` bounded by `B m` for `ΛX ∈ [0, 41/10]`, with `B` chosen before `Λ` and `C`. The
lower slope, the `p₁ > 2` margin and the `C`-independent parameter jets are therefore proved, not
narrated. Missing: the factorization `T₀ = e_aB₀` with `B₀(0,η) ≠ 0` as a displayed identity, and
the endpoint values `a = .8`, `D_XU = 0`.

The three remaining Appendix B rows keep their labels for narrower reasons than the table first
gave:

- **B.7.** `ideal_prefix_exit` *constructs* `d` and the cutoff from the ideal-prefix pressure
datum, so the prefix is not an extra hypothesis, and `regular_lag_bounds` restates the exit in the
paper's regular-integral coordinates: `lowerConstant ≤ XQ/L`, `0 < XQ/L ≤ B 0`, and
`|N/L - Z/L| ≤ jetBound · profileErrorConstant / Λ`. What is absent is the
`C^join_k(Λ)(t₁+κ₀+ω_fin)` transition-width term of (B.32).
- **B.3.** `AxisModelBounds.lean:45` `profile_bounds` proves
`305719/1152000 ≤ profile χ Y ≤ 1` for `0 ≤ χ ≤ 1`, `0 ≤ Y ≤ 41/10`, and `model_bounds` adds the
printed `53/200 < 305719/1152000`; the lower bound is derived from the cubic truncation's endpoint
value, not assumed. The `S_q` clause is `Estimates.source_lower` in `NaturalExitBounds`, with
`19/20 = .95`. What is missing is the `p₁`, `n_s` pair and (B.19).
- **B.1.** `AxisSeries.lean:163` `bessel_ode` is the differential equation for the actual infinite
sum, `t·b'' + (k+1)b' + b = 0`, with `bessel_contiguous` and `second_deriv_bessel` supplying the
ingredients; this is stronger than "formal profile estimates". What is missing is the `B_ρ`
algebra as one statement.

### Appendix C: one `read`, one seed half that is stronger

**C.1 is `read`.** `TrueConeLoopPaper.lean:21` `exists_local_family_with_margin` gives `ε > 0`,
open `U ⊇ K`, open `N ⊇ B` with `N ⊆ U`, `A` and `C` smooth on `U × univ`, period one in `φ`,
period `a x`, first moment `a x · m x`, `InTrueCone` at every angle with a single `HasConeMargin ε`
over the compact `K`, and agreement with the data on `K ∩ N`; `uniform_boundary_collar` turns the
openness of `N` into one `δ` that works for every `x ∈ K`, `y ∈ B` and every angle. The proof
extends the four coefficient functions off the compact set — which is the paper's hypothesis that
the data are given only near the rectangle — applies the compact family theorem and restricts.

**C.3's seed half is stronger than the table says.** `SeedConePaper.lean:37` `admissible_iff` is
the paper's two-inequality test in the paper's own coordinates, under `0 < a` and
`2 < shearMagnitude`: the admissible cone is equivalent to
`S < Π` and `(S-2)Π_⊥² < 2(Π-S)²`. `compact_large_lag` gives `∃P > 0` common to every point of a
compact `K`, with the docstring recording that the conclusion has no lower bound on the shear
magnitude and that the theorem covers an empty set;
`compact_large_lag_with_admissibility` adds the strict-shear branch. What keeps C.3 partial is not
this: it is Theorem 4.6 for the *final* profiles, the weighted `ζ` bounds (C.19) and the edge
directions.

### Two rows confirmed, one narrowed

- **A.5.** `PressureDatum.lean:401` `manuscript_prefix_bound` gives
`pressure g a η ≤ -(5/2)P²((1+η²)⁻¹)²` from `a ≡ 1` on a measurable set and `5P² ≤ ∫ g`, and
`ideal_prefix_mass` proves `∫_{Iic 0} P²e^{y/5} = 5P²` — the mass constant is derived, not
assumed. The row stays partial for the same reason as before: analyticity on a complex
neighbourhood, evenness, `Π₀` independence of `X_R`, and the `Π′₀` sign are still not one
statement.
- **A.6.** The three named declarations are the heat endpoint jets
(`endpoint_derivatives`), the whole half-line bound by the endpoint magnitude
(`derivative_bound_rising`), the `O(h)` uniformity with the constant independent of `z`
(`uniform_positive_derivative_bound`), and the first-order Taylor estimate with the explicit
`h(1+h)²(2+h)z²` remainder (`small_argument_remainder`). The heat equation, `K_r < 0` and
closed-interval smoothness are the missing bundle, unchanged.
- **A.10.** `TerminalEdgePaper.lean:16` `profileStress_lower_bound` gives `ε, c > 0` with
`c · edge 4 x / x³ ≤ ‖profileStress C d y0 (η,x)‖` for every `η ∈ Icc (-1) 1` and `x ∈ (0,ε)`,
the constants depending only on the fixed profile data. The upper bound and the
`T₀,z/T₀,θ → 0` ratio are the missing bundle, unchanged.

### What this pass did not do

A.2, A.3, A.7, A.8 and B.4 are left to §7. Nothing was compiled, no proof term outside the
three `read` rows was followed end to end, and no row's classification moved from `partial` to
`placed`.

## 7. The last five

This closes Appendix B.4 and the four Appendix A rows §6 left. One of them (A.2) turns out to
need nothing further.

**A.2 is complete and now `read`.** `ClosedIntervalMomentRepair.lean:151`
`exists_smooth_same_branch` states every clause of the paper's proposition in one theorem: a
`ContDiffOn ∞` branch `c`; the printed `2 · inverseNorm 0 · debtNorm 0` bound; the equation
`B x (c x) + A x (c x) (c x) = d x` at every `x ∈ I`; for every `k` with `D.Small k`, the bound
`2 · inverseNorm k · debtNorm k` on the *same* branch; and uniqueness among continuous functions
that satisfy the equation inside the printed C⁰ ball. The last conjunct is the Picard iteration:
`Tendsto (fun n => (correctionIteration (D.matrix 0) …)^[n] 0) atTop (𝓝 c)`, from zero,
which is the paper's "iterate from zero". `ClosedIntervalMomentRepair.lean:210` `linear_solution`
gives the linear case with no smallness hypothesis at all. The row's "none" is right.

**A.3's matrix half is a matched pair.** `FiveProfileMoments.lean:202` `momentMatrix_det_ne_zero`
gives `(momentMatrix P a).det ≠ 0` for a patch `P` and injective exponent vector `a`, via the
localized interval matrix with the patch's own separation. `FiveProfileMoments.lean:221`
`matrixEquiv_apply` then identifies the matrix action:
`matrixEquiv P a ha c i = ∫ x, x ^ (a i) * correction P c x`. Invertibility plus that identity is
the mechanism by which three correction coefficients prescribe three moments — the corollary's
actual content. What the tree does not state is the paper's normalization: the printed
`(ρ, ρ^{3/2}, ρ^{3/2}, ρ, 1)` weights and `U₀ = 0`, as one theorem.

**A.7's cone half is proved for the actual stress, not a limit.** `TerminalEdgeFactor.lean:1256`
`profileStress_factorization` factors the terminal stress into its angular part and the flat
primitive scale; `TerminalEdgeFactor.lean:1467` `profile_uniform_cone` gives one collar on which
the cone holds with a uniform margin; and `TerminalEdgeFactor.lean:1659` `profile_true_cone`
applies `ConeAlgebra.true_cone_iff` to that stress with `P - v = T_θ/F` and `J = T_z/F`, the
docstring saying explicitly "rather than taking a large-amplitude limit". So the cone half of
A.7 is a real theorem about the constructed profile. The missing bundle is the three-bump
compensation that preserves `M, J, S(∞), Cₚ(∞)` and the renormalized angular moment, with the
cone maintained through `y = 1/2`; nothing in the module names a compensation or a bump sum.

**A.8's primitives exist; their support does not.** `TerminalEdgeFactor.lean:1651` `profileP` and
`TerminalEdgeFactor.lean:1654` `profileJ` are the two quantities the cone test consumes, defined
as `speed + T_θ/F` and `T_z/F`. `physicalStress_jets` bounds jets of the physical stress on a
parameter set, and `physicalStress_of_nonpos` restricts it to the collar — neither states the
support of a *limit* tensor. The missing bundle is therefore confirmed as stated: support for
the limit tensors and the exact moment hypotheses, as one declaration.

**B.4's quantifier order is exactly the paper's.** `ReferenceEndpointRate.lean:69`
`exists_reference_axialStock_bound` chooses one `B` before every admissible amplitude and
reference width, and bounds every `n ≤ N`, every `t` up to the final time, every `η ∈ J`.
`ReferenceEndpointRate.lean:156` `exists_linear_Ck_constants` then places `Cnat` before `Λ` and
`Cjoin` before amplitude and the transition widths, giving
`|jet| ≤ Cnat/Λ + Cjoin(T+κ+w₁+w₂)`; `ReferenceEndpointRate.lean:226` `exists_endpointLog_bound`
does the same for the normalized logarithmic envelope; and `ReferenceEndpointRate.lean:275`
`exists_entrance_envelope` returns both conclusions for one actual stock-driven continuation in
that order. This is the paper's `join:scale-envelope` quantifier order, proved. What stays
unmatched is (B.23) itself: the paper states three inequalities, the tree bundles the pair.

### Where the appendix pass ends

All twenty-two rows are now opened. Four are `placed` — A.1, A.2, A.9, C.1 — and eighteen are
`partial` with the missing bundle named. Nothing moved from `partial` to `placed` in §§6–7: in
every row the missing item is a composition, a normalization, an unstated rate, or a support
clause — not a false step. No ledger edit; `ns-audit` stays at `92cbc06d` apart from one
errata note on B.6 in its `CROSSWALK.md`, which changes no row and no count. The one-page index
for a reader is `APPENDIX_FRONT_DOOR.md`.

## Limits

- **Nothing compiled.**
- **The tables in §§1–4 still carry E170's source.** Sections 5–7 reopen rows at declaration
  level: they read statements and, where cited, proof bodies, but they do not replay the
  construction bundles. The `(§5)`, `(§6)` and `(§7)` marks on a row say which section last
  touched it.
- **All twenty-two rows are opened as of §7.** Four are `placed` (A.1, A.2, A.9, C.1) and four
  are `read` at proof-term level (the same four); the other eighteen are `partial` with the
  missing bundle named, and several of those had their fragment read without reaching `read`.
  No row is `unverified` and none is a defect claim.
- No ledger edit. `ns-audit` stays frozen at `92cbc06d`.

## 8. The last three rows, settled at proof-term level

Added 30 November 2026. Items 21–23 of `BACKLOG.md`. No ledger count in `ns-audit` moves. This
section changes one label in this folder's own index — A.6 from `partial` to `placed` — and
records the missing clauses of A.4, B.10 and C.2 as absent statements, not false ones.

**A.4 — the order clause is absent; the heat fragment is placed.** Proposition A.4's heat
sub-part is `AppendixHeatResults` (§5), and the §A.2 construction it also asserts is the
`NominalProfile`/`Controls` pipeline under its own stage and patch names. The paper's (A.6)
order is not a declaration. `exists_axis_stage` (`NominalProfile.lean:128`) chooses a scale and
normalization by `max` against floors, and `eventually_matching_geometry`
(`NominalProfile.lean:159`) says the amplitude may be chosen later without reselecting outgoing
parameters. Neither enumerates the paper's sequence. The row stays `partial`; its missing order
clause is recorded absent, not unmatched.

**A.6 — placed.** The clauses the front door recorded as missing are all theorems in
`RadialHeatProfile`, which `CROSSWALK.md` did not name for this row:

| Paper clause | Declaration |
|---|---|
| H positive and smooth up to Z = 0 | `profile_pos` (`RadialHeatProfile.lean:121`), `profile_contDiffOn` (`RadialHeatProfile.lean:226`) |
| every fixed derivative bounded | `profile_derivative_bound` (`RadialHeatProfile.lean:234`) |
| K = c∞ s^{−A} H(2τ/s), independent of z | `radialProfile_source_formula` (`RadialHeatProfile.lean:695`); the definition has no z argument |
| ∂tK = (∂rr + r⁻¹∂r − r⁻²)K | `forward_radial_heat_equation` (`RadialHeatProfile.lean:635`); with the constant, `scaled_forward_radial_heat_equation` (`RadialHeatProfile.lean:714`) |
| K_r < 0 | `radialProfile_derivative_neg` (`RadialHeatProfile.lean:660`); `scaled_radialProfile_derivative_neg` (`RadialHeatProfile.lean:727`) |
| profile E(X)H(2d/X) smooth to η = ±1 | `physicalProfile_eq_profile` (`HeatProfileExtension.lean:249`), `physicalProfile_contDiffOn` (`HeatProfileExtension.lean:242`), which is smooth on all η |

The one item not a separate declaration is the product `Epow · H`: `physicalProfile` is the H
factor, the power is the `s^{−A}` displayed by `radialProfile_source_formula`, and the product is
`ContDiffOn.mul`. That is a two-factor composition, not a missing estimate. The label moves, and
this folder's count moves from four placed / eighteen partial to five / seventeen.
`CROSSWALK.md`'s A.6 row stays `partial-unread`, because its criterion is a single declaration
stating the paper's bundle and no such declaration exists; this row's `placed` means every clause
has a declaration. The two labels answer different questions, as §5's ledger note says for A.4,
B.2, B.10 and C.2.

**B.10 — three clauses, none placed as stated.** (i) The (B.40) order: no declaration enumerates
it. The tree's floors are `exists_axis_stage` (`NominalProfile.lean:128`), and the no-reselection
fact is `eventually_matching_geometry` (`NominalProfile.lean:159`); the paper's sequence
Md → … → final widths is not a structure. (ii) The exact `log(X/X_R) = −5` match: the constant
is defined — `matchFraction = exp(−5)` (`NominalProfile.lean:143`), `matchRadius =
matchingRadius · matchFraction` (`NominalProfile.lean:144`) — but a recursive search of the tree
finds no occurrence of `matchRadius` other than its definition. The split uses `matchFraction`
(`NominalProfile.lean:407`, `NominalProfile.lean:409`), not the radius, so the exact match is not
a theorem. (iii) `p₁ > 2`: `continuation_first_at_Xi` (`NominalConeAssembly.lean:173`) proves it
at `X = Xi` for a continuation witness; the paper's "along the profile (B.34)" is not stated as a
range theorem. All three are missing statements, not false ones; the row stays `partial`.

**C.2 — the rate is absent, and its N is not a frequency.** `exists_modulated_profile`
(`ModulatedProfileAssembly.lean:1126`) has no modulation-frequency parameter and no `≤ C/N`
clause. Its smallness is `SmallControl` (`MatchingDebtBounds.lean:510`), and that structure's `N`
is the derivative-order bound of `SmallLogControl` (`TransitionRamp.lean:1275`), not the paper's
`N log X` phase. The exact-restoration half is `modified_fields_after`
(`ModulatedExterior.lean:99`), `modified_mass_after` (`ModulatedExterior.lean:105`) and
`modified_pressure_after` (`ModulatedExterior.lean:115`). So the `O(N⁻¹)` rate is neither before
nor after the radial patch: it is not stated. The row stays `partial — restoration half read`;
the missing bundle is the rate, recorded absent.
