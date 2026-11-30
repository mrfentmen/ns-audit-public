# The Theorem 1.1 assembly at proof-term level

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt:29` (Theorem 1.1); contents list `.setup/paper/ns.txt:9`
**Audit.** `ns-audit-public@92cbc06d` (E167)
**Status.** `read` for the assembly chain in §§1–5, the interior seam in §§11–12.1, 14, 16–20,
and the per-mode bodies in §21; `derived` for the clause table in §4, the producers' closure in
§§13–13.1, and the helper bounds beneath §21. Nothing compiled. No defect claimed.

§10 ends at the whole-space force. The per-section maps stop there, the appendices are in
`APPENDIX_ROWS.md`, and the pressure chain is in the two pressure files. The one thing no map
opens is the top of the dependency term: `theorem_1_1` itself. This file opens it.

The assembly is the only place where an extra hypothesis could hide, because it is the only
place that could take the §4–§9 construction as an assumption. **It does not.** The proof term
adds nothing to the paper's hypothesis, `ν > 0`.

---

## 0. There is no section after §10

The paper's contents list runs 1–10 and then Appendices A–C (`ns.txt:9`). There is no §11 and
no §12. "Sections after 10" therefore has no referent; the only unopened item at proof-term
level is the assembly. This is why the file is not called `SECTION11_ROWS.md`.

§10's six rows are in `SECTION10_ROWS.md`. Nothing here re-opens them.

## 1. The term is four lines

`theorem_1_1` (`R3/Theorem.lean:46`):

```lean
theorem theorem_1_1 : ProblemStatement.breakdownStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, hg, _⟩ := theorem_1_1_with_initial_rest ν hν
  exact ⟨u, p, f, K, hc, hg⟩
```

`breakdownStatement` (`R3/ProblemStatement.lean:150`) is

```lean
def breakdownStatement : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f)
```

so the proof is the whole theorem: introduce `ν` and `0 < ν`, obtain the strengthened tuple at
that `ν`, and keep the first two conjuncts. The third conjunct — the initial rest clause — is
dropped by the `_` at `R3/Theorem.lean:48`.

`theorem_1_1` adds no hypothesis, no case split on `ν`, and no second construction. Everything
below it is either the `ν = 1` candidate or the dilation.

## 2. The construction happens once, at `ν = 1`

`theorem_1_1_with_initial_rest` (`R3/Theorem.lean:26`) proves the same conclusion plus
`∀ t, |t| ≤ 3/8 → u = p = 0`. Its construction step is `ν = 1` only:

| Paper clause of Theorem 1.1 | Produced at `ν = 1` by | Transported to `ν` by |
|---|---|---|
| `f` smooth, compactly supported in `t > 0` | `PositiveTimeForce.force` (`R3/PositiveTimeForce.lean:46`), smoothness `R3/PositiveTimeForce.lean:49`, support `R3/PositiveTimeForce.lean:61` | `scaledVelocity ν f`; `rescale_smooth`, `CompactPositiveTimeSupport.spatialScale` |
| `K` compact | `SpatialLocalization.supportCylinder`, through `R3/ActualCandidate.lean:51` | `(fun x => √ν • x) '' K`, an image of a compact set |
| `u, p` smooth on `[0,1)` | periodic `velocity_smooth`, `pressure_smooth` through `R3CompactCandidate.lean:179` | `rescale_smooth_on` |
| PDE at `ν`, divergence, zero datum | `navier_stokes`, `divergence_free`, `zero_initial_velocity` at `ν = 1` | `rescale_residual` (`R3/ViscosityScaling.lean:82`) |
| supports in `K` for `0 ≤ t < 1` | `localized_velocity_tsupport` / `localized_pressure_tsupport` (`R3/ActualCandidate.lean:51`, `:59`) | `tsupport_spatialScale_subset` (`R3/SpatialSupportScaling.lean:24`) |
| finite `L²` sup | `CompactEnergy.uniform_finite_energy` (`R3/CompactEnergy.lean:343`) | `UniformFiniteEnergy.spatial_smul` (`R3/SpatialEnergyScaling.lean:40`) |
| `limsup ‖u‖_L∞ = ∞` | periodic `speed_unbounded`, consumed by `local_model_unbounded` (`R3CompactCandidate.lean:162`) | `rescale_speed_unbounded` (`R3/ViscosityScaling.lean:93`) |
| no global finite-energy competitor | `no_global_solution_one` (`R3/CandidateBreakdown.lean:43`) | `normalized_global_solution` (`R3/ViscosityScaling.lean:182`) |

The refinement at `R3/Theorem.lean:33` names exactly the four scaled objects and
`candidate_at_viscosity hc hν` (`R3/ViscosityScaling.lean:172`), which is `rescale_candidate`
(`:103`) at `a = √ν`. All twelve `CandidateProperties` fields are carried by that one theorem.

**Code fact.** Within this proof term there is no construction at `ν ≠ 1`. A reader who wants
to audit the fields can do it at viscosity one and then check one homogeneity computation.

## 3. The scaling is an equivalence, so the competitor is transported rather than re-compared

`rescale a b` fixes time and acts by `a • g (t, b • x)` (`R3/ViscosityScaling.lean:24`). The
seven identities that make it a symmetry of the equation are all one-liners and all stated
with explicit factors:

| Object | Factor | Anchor |
|---|---|---|
| `temporalDerivative` | `a` | `R3/ViscosityScaling.lean:38` |
| `spatialDerivative` | `a * b` | `R3/ViscosityScaling.lean:44` |
| `spatialDivergence` | `a * b` | `R3/ViscosityScaling.lean:51` |
| `advection` | `a ^ 2 * b` | `R3/ViscosityScaling.lean:55` |
| `pressureGradient` | `a * b` | `R3/ViscosityScaling.lean:62` |
| `spatialLaplacian` | `a * b ^ 2` | `R3/ViscosityScaling.lean:69` |
| residual at `a²μ` | `a` | `R3/ViscosityScaling.lean:82` |

With `b = a⁻¹` and `a = √ν`, the Laplacian factor is `√ν · ν⁻¹ = ν⁻¹ᐟ²` and the viscosity
coefficient is `a² · 1 = ν`. That is the whole general-viscosity step.

The competitor side is the same symmetry inverted. `rescale_global_solution`
(`R3/ViscosityScaling.lean:141`) sends a viscosity-`μ` solution to viscosity `a²μ`;
`normalized_global_solution` (`:182`) applies it with `a = (√ν)⁻¹`, proves
`(√ν)⁻¹ ^ 2 * ν = 1`, and proves the force returns to `f` by `funext`. The proof at
`R3/Theorem.lean:35` is then

```lean
rintro ⟨v⟩
exact hc.no_global_solution_one ⟨normalized_global_solution hν v⟩
```

so the contradiction is produced at `ν = 1` and nowhere else.

**Code fact.** `WholeSpaceUniqueness.classical_uniqueness_on_Icc`
(`R3/WholeSpaceUniqueness.lean:30`) states the comparison at `navierStokesResidual 1`. There is
no comparison theorem at general `ν`. At general `ν` the only comparison used is the normalized
one, which is legitimate because the scaling is invertible and preserves the competitor class —
no support, decay, or pressure-growth condition is added to `v` by the normalization.

The energy transport factor is displayed, not existential: `‖a‖² * |(b ^ 3)⁻¹|`
(`R3/SpatialEnergyScaling.lean:40`). This is one place where the audit's finding 1 does not
apply to the *transport*: the factor is a formula. The constant it multiplies is still the
Gronwall constant of `uniform_finite_energy`, which is existential like every other `∃ C`.

## 4. The `ν = 1` candidate: what is inherited and what is re-proved

`ActualCandidate.of_localized_fields` (`R3/ActualCandidate.lean:78`) builds the whole-space
candidate from the periodic one. It is `R3CompactCandidate.of_localized_fields`
(`R3CompactCandidate.lean:248`), which is `of_periodic_local_model` (`:179`) applied to the
three local-equality and support lemmas (`:231`, `:240`, `:214`, `:224`).

| `CandidateProperties` field | Source |
|---|---|
| `velocity_smooth`, `pressure_smooth` | `local_model_smooth` (`R3CompactCandidate.lean:112`) |
| `support_compact`, `velocity_support`, `pressure_support` | `SpatialLocalization.supportCylinder`; `:214`, `:224` |
| `force_smooth` | `compactForce_smooth` (`R3/ActualCandidate.lean:67`) |
| `force_support` | `PositiveTimeForce.force_tsupport_subset` (`R3/PositiveTimeForce.lean:61`) |
| `zero_initial_velocity` | periodic field, restricted through the inner-cube germ |
| `divergence_free` | `local_model_divergence` (`R3CompactCandidate.lean:125`) |
| `navier_stokes` | `local_model_equation` (`R3CompactCandidate.lean:139`), with the `t < 3/8` case proved zero on both sides (`R3/ActualCandidate.lean:40`) |
| `energy_bounded` | **`CompactEnergy.uniform_finite_energy` (`R3/CompactEnergy.lean:343`)** |
| `speed_unbounded` | `local_model_unbounded` (`R3CompactCandidate.lean:162`) |

**This is the substantive finding of the pass.** The periodic `CandidateProperties`
(`ProblemStatement.lean:101`) has eleven fields; none of them is an energy bound. The whole-space
energy clause is not inherited from the construction. It is proved separately from the actual
PDE, compact support and zero datum, by the Gronwall estimate of `uniform_finite_energy`, whose
proof produces the explicit bound `(1 / 2) * (C * Real.exp 1)`.

So the division of labour in the code is: §§4–9 produce smoothness, the equation and the speed
blowup; §10's energy bound is re-derived at the whole-space level for those same fields. That is
a code fact about where the clause is proved, not a gap — the paper does the same thing in
Lemma 10.4, and `SECTION10_ROWS.md` §4 already maps it.

## 5. Where §§4–9 enters, and which outputs are actually consumed

`selected_candidate_one_with_initial_rest` (`R3/ActualCandidate.lean:143`) binds nine
components of `ActualCandidateAssembly.selected_witness` (`ActualCandidateAssembly.lean:1177`)
and uses two: the periodic candidate `hc` and the force's smoothness `hf`. The schedule value
`a`, its `SelectedSchedule` proof, the three endpoint extensions `ea`/`eb`/`ep`, the H3 blowup,
the decay tower and the boundary-jet identification are bound and unused. The three raw sums
are not separate components — they are the sums `Witness` feeds into `hc`, so they are consumed
through `hc`, not dropped.

`selected_witness` instantiates `witness` (`ActualCandidateAssembly.lean:1153`) at the fixed
budget and threshold. The statement of `witness` is `Witness`
(`ActualCandidateAssembly.lean:1121`), an existential over the schedule, the three extension
families, the forcing, and the periodic candidate **at the same three raw sums**. Its proof is
one application of `GermCandidateAssembly.exists_candidate_witness_of_finite_stages` to
`estimates` (`ActualCandidateAssembly.lean:1090`) and `endpoints` (`:1100`).

**Code fact.** The schedule is constructed, not assumed: `witness` has no hypothesis other than
`geometricThreshold ≤ N0`, discharged by `selectedThreshold_geometry`. The phrase "one diagonal
schedule" in the module docstrings is a real dependency, not a naming convention.

**Second consumer, off the theorem's path.** `PaperLocalization.local_theorem_with_compact_candidate`
(`PaperLocalization.lean:28`) joins the local §3.1 properties and a compact candidate for the
same schedule, using `LocalResidualFlatness.selected_schedule`
(`LocalResidualFlatness.lean:113`) and `LocalScheduleWitness.selected_compact_candidate`. That
is where the paper's "one schedule for both halves" clause is discharged. It is not used by
`theorem_1_1`, which imports the construction directly. The joint statement is a separate
theorem, and `PROOF_STEPS.md` step 2 records it as such.

## 6. The rest clause is not dead: each dropped clause has a consumer

| Theorem | Keeps | Consumer |
|---|---|---|
| `theorem_1_1` (`R3/Theorem.lean:46`) | first two conjuncts | `breakdownStatement` (`:62`), `candidateStatement` (`:52`), `theorem_1_1_with_dissipation` (`:66`) |
| `theorem_1_1_with_initial_rest` (`:26`) | all three | `PeriodicPaperTheorem.periodic_corollary` (`PeriodicPaperTheorem.lean:155`), which takes the strengthened tuple at `:158` |

The rest clause survives the dilation because `rescale` fixes time: the clause is pointwise in
`x` for each `t`, so no interval changes and the proof is the three-line rewrite at
`R3/Theorem.lean:38`. The spatial dilation moves the support set, not the time interval.

## 7. What this pass does not establish

- **`derived`, not replayed:** the two native bounds and the two chart-copy bounds that the
  per-mode bodies in §21 apply — `actual_native_potential_bound`,
  `actual_native_pressure_re_bound`, `vector_chart_physical_bound`,
  `scalar_chart_physical_bound` — and the label/cover absorption
  `CurrentParticularLabelBounds.local*_jet_bound_of_invariant`. The bodies' statements, branch
  structure, exponent and consumers are read; those helper terms are named only.
- **No compile and no kernel replay.** The term was read, not replayed. The kernel evidence
  remains E72/E73/E75 at the pinned commit.
- **No statement-level claim is revised.** `CROSSWALK.md`'s Theorem 1.1 row (E167) stays
  `placed, statement read`. This file does not move a ledger count.
- **No paper-versus-Lean prose bridge is re-argued.** The clause map in §2 is the field map,
  which `PROOF_STEPS.md` step 1 already states. What is new here is the *direction*: the paper
  reads as "construct for each `ν`", the term constructs once at `ν = 1` and scales. That is a
  difference in proof architecture, not in statement, and it is category 1.

## 8. Four code facts worth carrying forward

1. **Single-viscosity construction.** `theorem_1_1` has one construction, at `ν = 1`
   (`R3/ActualCandidate.lean:143`), and one transport, `candidate_at_viscosity`
   (`R3/ViscosityScaling.lean:172`). The general-`ν` no-global clause is the *normalized*
   contradiction at `ν = 1`, not a second comparison.
2. **The energy bound is re-proved, not inherited.** The periodic candidate has no energy field
   (`ProblemStatement.lean:101`); `energy_bounded` comes from `CompactEnergy.uniform_finite_energy`
   (`R3/CompactEnergy.lean:343`) on the same fields.
3. **The initial rest clause is real and has a consumer.** It is proved at `R3/Theorem.lean:26`,
   dropped at `:48`, and taken by the periodic corollary at `PeriodicPaperTheorem.lean:158`.
4. **The support at general `ν` is an image of a compact set**, `(fun x => √ν • x) '' K`, with
   containment proved by the inverse dilation (`R3/SpatialSupportScaling.lean:24`), not assumed.

None of the four is a defect. All are category 1.

## 9. The five-minute check

From the repository root:

```bash
cd ns-audit/NavierStokesAndEuler
sed -n '46,50p' NavierStokes/R3/Theorem.lean
sed -n '101,114p' NavierStokes/ProblemStatement.lean
grep -n -A3 'energy_bounded :=' NavierStokes/R3/ActualCandidate.lean
```

Expect: the four-line `theorem_1_1` with the `_` dropping the rest clause; eleven fields in the
periodic structure and no `energy_bounded` among them; and the whole-space assignment
`energy_bounded := CompactEnergy.uniform_finite_energy ...`. If any of the three differs, the
finding above is stale at that pin.

## 10. Limits

Statement-and-consumer reading extended to the top of the dependency term and one level into
the construction's seam. The assembly was read line by line; the record and its two producers
were read, the bodies beneath them were not. No proof was replayed, no kernel run was made, and
no new mathematical claim is asserted. **No defect is claimed.**

---

# Part II — inside the construction (§§4–§9)

The assembly above takes the §4–§9 work as one argument, `estimates`. This part opens that
argument one level. It is a seam map, not a replay: it names the record, the two producers and
the choices, and §21 follows the per-mode bodies to their exponent. §21 also names what stays
`derived` beneath them.

## 11. One call, two arguments from the construction

`witness` (`ActualCandidateAssembly.lean:1153`) is a single application of
`GermCandidateAssembly.exists_candidate_witness_of_finite_stages`
(`GermCandidateAssembly.lean:164`). The paper's §§4–§9 enter through exactly two of its
arguments:

| Argument | Built at | What it is | Label |
|---|---|---|---|
| `estimates` | `ActualCandidateAssembly.lean:1090` | `GluedStageEstimates.actualStageEstimates` (`GluedStageEstimates.lean:684`) | `read` |
| `endpoints` | `ActualCandidateAssembly.lean:1100` | `actual_germ_stage_endpoints_of_estimates`, applied to `estimates` | `read` |

The rest are the five field families (`initialPotential`, `positivePotential`, `directData`,
`initialPressure`, `positivePressure`), their five support lemmas (`:107`, `:120`, `:657`,
`:665`, `:673`), the three endpoint components, and the two axis hypotheses (`:144`, `:680`).
The five families are the stage sequences `potentialStages` / `directStages` / `pressureStages`
(`:531`, `:536`, `:540`), built from the initial, particular, signed and positive layering of
lines 1–500; that layering is not opened here.

**Code fact.** No argument to `witness` is an estimate. Every quantitative premise is inside
`estimates`; every support premise is one of the five lemmas; every endpoint premise is derived
at `:1100`. (read)

## 12. `StageEstimates` is twenty-four fields, and none is an infinite limit

`MixedCandidateAssembly.StageEstimates` (`MixedCandidateAssembly.lean:29`) is the record the
paper's §9 order arithmetic becomes:

| Group | Fields | Count |
|---|---|---|
| smoothness of the three sequences | `potential_smooth`, `direct_smooth`, `pressure_smooth` | 3 |
| the gain | `gain`, `gain_zero`, `gain_pos`, `gain_mono`, `gain_top` | 5 |
| losses, constants, logs | three each of `*Loss`, `*Constant`, `*Log` | 9 |
| raw bounds | `potential_bound`, `direct_bound`, `pressure_bound` | 3 |
| background and residual | `backgroundLoss`, `residualLoss` | 2 |
| finiteness | `finite_background`, `finite_residual` | 2 |

The docstring is exact: no infinite residual limit is a field. `finite_residual` is a `JetRate`
statement for each finite prefix `J`, not a limit object.

The three `RawStageBounds` are explicit pointwise inequalities on
`preterminal ∩ physicalSublevel`: a constant family `C j m`, a log power
`(1 + |log q|)^{p j m}`, and `q^{gain j − L m}`. The *form* of every bound is therefore in the
type, not hidden behind an existential. (read)

### 12.1 The twenty-four fields, each with its producer

The record contains **no `∃` field**. The three existential constant families of §13 are
projected into values before the record is built, so a consumer sees a function, never an
existence claim. Every field is one of four kinds: a **value** (a function chosen outright), a
**property** of a value, a **bound** (a universally quantified inequality), or a **rate** (a
`JetRate` statement at the terminal edge).

| # | Field | Declared | Kind | Produced |
|---|---|---|---|---|
| 1 | `potential_smooth` | `MixedCandidateAssembly.lean:31` | property | `GluedStageEstimates.lean:395` |
| 2 | `direct_smooth` | `MixedCandidateAssembly.lean:32` | property | `GluedStageEstimates.lean:396` |
| 3 | `pressure_smooth` | `MixedCandidateAssembly.lean:33` | property | `GluedStageEstimates.lean:397` |
| 4 | `gain` | `MixedCandidateAssembly.lean:34` | value | `GluedStageEstimates.lean:402` |
| 5 | `gain_zero` | `MixedCandidateAssembly.lean:35` | property | `GluedStageEstimates.lean:403` |
| 6 | `gain_pos` | `MixedCandidateAssembly.lean:36` | property | `GluedStageEstimates.lean:404` |
| 7 | `gain_mono` | `MixedCandidateAssembly.lean:37` | property | `GluedStageEstimates.lean:405` |
| 8 | `gain_top` | `MixedCandidateAssembly.lean:38` | property | `GluedStageEstimates.lean:406` |
| 9 | `potentialLoss` | `MixedCandidateAssembly.lean:39` | value | `GluedStageEstimates.lean:407` |
| 10 | `directLoss` | `MixedCandidateAssembly.lean:40` | value | `GluedStageEstimates.lean:408` |
| 11 | `pressureLoss` | `MixedCandidateAssembly.lean:41` | value | `GluedStageEstimates.lean:409` |
| 12 | `potentialConstant` | `MixedCandidateAssembly.lean:42` | chosen value | `GluedStageEstimates.lean:391` |
| 13 | `directConstant` | `MixedCandidateAssembly.lean:43` | chosen value | `GluedStageEstimates.lean:392` |
| 14 | `pressureConstant` | `MixedCandidateAssembly.lean:44` | chosen value | `GluedStageEstimates.lean:393` |
| 15 | `potentialLog` | `MixedCandidateAssembly.lean:45` | value | `GluedStageEstimates.lean:413` |
| 16 | `directLog` | `MixedCandidateAssembly.lean:46` | value | `GluedStageEstimates.lean:414` |
| 17 | `pressureLog` | `MixedCandidateAssembly.lean:47` | value | `GluedStageEstimates.lean:415` |
| 18 | `potential_bound` | `MixedCandidateAssembly.lean:48` | bound | `GluedStageEstimates.lean:416` |
| 19 | `direct_bound` | `MixedCandidateAssembly.lean:51` | bound | `GluedStageEstimates.lean:417` |
| 20 | `pressure_bound` | `MixedCandidateAssembly.lean:54` | bound | `GluedStageEstimates.lean:418` |
| 21 | `backgroundLoss` | `MixedCandidateAssembly.lean:57` | value | `GluedStageEstimates.lean:419` |
| 22 | `residualLoss` | `MixedCandidateAssembly.lean:58` | value | `GluedStageEstimates.lean:420` |
| 23 | `finite_background` | `MixedCandidateAssembly.lean:59` | rate | `GluedStageEstimates.lean:426` |
| 24 | `finite_residual` | `MixedCandidateAssembly.lean:62` | rate | `GluedStageEstimates.lean:436` |

Twelve values, seven properties, three bounds, two rates. Three values are re-assigned in
`actualStageEstimates` so the ledger theorem can state them by `rfl`: `potentialLoss` at
`GluedStageEstimates.lean:714`, `pressureLoss` at `GluedStageEstimates.lean:715`, `backgroundLoss`
at `GluedStageEstimates.lean:716`. The three log exponents are the zero function in this
construction (`GluedStageEstimates.lean:413`–`:415`); the logarithmic power appears when the
cutoff is applied, not in the uncut raw bound. `check_docs.py` compares this list, in this order,
against the structure, so an added, removed or reordered field fails a check rather than
silently redefining the record.

## 13. The three constant families are chosen; finding 1 is visible here

`represented_raw_bounds` (`GluedStageEstimates.lean:350`) returns
`∃ CA CB CP : ℕ → ℕ → ℝ` together with nonnegativity and the three raw bounds.
`stageEstimates_of_component_bounds` (`:402`) consumes them by projection: `hr.choose`,
`hr.choose_spec.choose`, `hr.choose_spec.choose_spec.choose`.

**Code fact.** The kernel checks that the three families exist and satisfy nonnegativity plus
the bound. It never evaluates them, and no later declaration compares their size to anything.
This is the Non-Evaluated Constant Barrier in a proof term rather than in a statement: three
`∃` binders, three `.choose` projections, and no consumer that inspects a value. It is
epistemic — no constant is wrong, and the headline theorem mentions none. (read)

The two quantitative producers are theorems, not hypotheses: `current_potential_bound` and
`current_pressure_bound` close by rewriting `gain_le_current_exponent` against `currentLoss`
(the last lines of both, at `GluedStageEstimates.lean:640–748`). §21 follows their per-mode
bodies below `*_mode_bound`; those bodies are `read`, the native and chart-copy bounds they
apply are `derived`.

### 13.1 The choice census on the assembly path

Finding 1 says the kernel checks that a constant exists, not what it is. On the assembly path
there are four nesting layers of such choice:

| Layer | Declaration | What is chosen | Consumer |
|---|---|---|---|
| per-mode family | `GluedStageEstimates.lean:467` `choose_mode_constants` | `C : ℤ → ℝ` from `∀ k ≠ 0, ∃ C, 0 ≤ C ∧ P k C` | the harmonic sum, with the explicit `2250 * ∑ …` factor at `GluedStageEstimates.lean:489` |
| local bound | `GluedStageEstimates.lean:489` / `:512` | one `∃ C` per mode sum | `glued_bound_of_local` (`GluedStageEstimates.lean:454`) |
| current bound | `GluedStageEstimates.lean:627` / `:647` | one `∃ C` per stage and order | `stageEstimates_of_component_bounds` (`GluedStageEstimates.lean:379`) |
| three families | `GluedStageEstimates.lean:350` `represented_raw_bounds` | `∃ CA CB CP` | `.choose` at `GluedStageEstimates.lean:391`–`:394`, assigned at `:410`–`:412` |

**Reading.** The only constraints the record states of `CA`, `CB` and `CP` are nonnegativity and
the three `RawStageBounds` it assigns them to (`GluedStageEstimates.lean:416`–`:418`). No
declaration in the record or in its ledger theorem compares a chosen constant with a paper
constant or records its size: `actualStageEstimates_ledger` (`GluedStageEstimates.lean:727`)
proves six definitional equalities by `rfl` — the gain, the three losses, `backgroundLoss` and
`residualLoss` — and none is about a constant. That is finding 1 at term level rather than at
statement level. (read for the projections and assignments; `derived` that no consumer weighs a
value, because the consumers' bodies are not read here.)

**What is not in this census.** Witness choices are different in kind. `exists_schedule`
(`MixedCandidateAssembly.lean:82`, `:160`) obtains a schedule whose existence is proved, and
`candidate_of_finite_stages` applies `Classical.choice` to the endpoint-extension propositions at
`MixedCandidateAssembly.lean:172` and `:176`. Those select an object from a proved `Nonempty`;
the statement fixes the object's properties, so no magnitude is left undetermined. The same
three-family projection appears once more on the pre-glued path,
`ActualStageEstimates.lean:347`, with `.choose` at `ActualStageEstimates.lean:362`–`:364`;
`GluedStageEstimates.actualStageEstimates` (`GluedStageEstimates.lean:684`) is the one `witness`
uses.

## 14. The endpoint branch is derived from the same estimates

`endpoints` (`ActualCandidateAssembly.lean:1100`) is
`actual_germ_stage_endpoints_of_estimates ... (estimates B N0 hN)`. The three one-sided
extension families that `witness` passes as `eA` / `eB` / `eP` are therefore consequences of the
stage estimates, not independent inputs. The only inputs not already in `estimates` are the two
axis hypotheses, and both are proved: `initialPotential_axisZeroOn` (`:144`) and
`positivePotential_axisZeroOn` (`:680`). (read for the call; `derived` that the extensions are
constructed)

**Code fact.** There is no endpoint-existence hypothesis left at the theorem. The paper's
"extend the fields to the terminal edge" step is a theorem applied to `estimates`.

## 16. The finite-stage witness: the schedule is a conclusion

`exists_candidate_witness_of_finite_stages` (`GermCandidateAssembly.lean:164`) is the theorem
`witness` applies. Its body takes the schedule from the record, not from a hypothesis
(`GermCandidateAssembly.lean:223`):

```lean
obtain ⟨a, hal, hap, had, ham, hat, hgap, hs, hz⟩ :=
  E.exists_schedule F.data.h_pos F.data.h_lt_half hqbig 1
```

| Clause | Bound at | Source |
|---|---|---|
| `1 ≤ a 0`, `0 < a j` | `hal`, `hap` | `StageEstimates.exists_schedule` (`MixedCandidateAssembly.lean:67`) |
| `2 * a j ≤ a (j + 1)` | `had` | the same theorem, stated at `MixedCandidateAssembly.lean:72` |
| `StrictMono a`, `a → ∞` | `ham`, `hat` | the same |
| `1 / a j < qbig` | `hgap` | the same, `MixedCandidateAssembly.lean:74` |
| `ThreeSmoothSums a h A B P` | `hs` | the same, `MixedCandidateAssembly.lean:75` |
| `VanishingJointJets (residual …)` | `hz` | the same, `MixedCandidateAssembly.lean:76` |

So the finite-stage choice is a conclusion of the record, not an assumption. The schedule theorem
delegates to `MixedDiagonalResidual.exists_physical_schedule_residual_zero`
(`MixedDiagonalResidual.lean:200`), which states the same eight clauses with the three raw bounds
as inputs; its body is not read here. (read for the call and the projection; `derived` that the
delegate produces the bounds.)

The rest of the witness body is the three endpoint families and the blowup:

- `hA0` (`GermCandidateAssembly.lean:232`), `hP0` (`GermCandidateAssembly.lean:236`) and `hB0`
  (`GermCandidateAssembly.lean:242`) build the stage-zero extensions at the axis. The first two
  choose from proved `Nonempty` propositions; the third uses
  `MixedDiagonalExtensions.extension_of_eventually_zero`.
- The five support hypotheses are transferred to the stages, stage zero being the initial field,
  and `MixedDiagonalExtensions.diagonal_awayExtensions_local` produces `ea`, `eb`, `ep`.
- `hcut` is `LocalAngularDiagonal.spatialCut_angularSum_divergence`
  (`GermCandidateAssembly.lean:262`); `haxis` is `origin_blowup` (`GermCandidateAssembly.lean:146`,
  applied at `GermCandidateAssembly.lean:264`).
- `CandidateConsequences.mixed_exists_force_with_consequences`
  (`GermCandidateAssembly.lean:266`) returns the forcing, `CandidateProperties`, smoothness, the
  H3 blowup, the decaying force jets and the boundary-jet identification in one theorem.

**Code fact.** The witness adds no hypothesis: the only inputs are `E`, the five support lemmas,
the three endpoint hypotheses and the two axis hypotheses. The schedule, the three extension
families and the force are all produced.

## 17. The endpoint branch: three equalities, then `RawStageBounds`

`actual_germ_stage_endpoints_of_estimates` (`GermEndpointInputs.lean:436`) is what
`ActualCandidateAssembly.endpoints` (`ActualCandidateAssembly.lean:1100`) applies. Its hypotheses
are, in order:

| Group | Hypothesis |
|---|---|
| the fixed run | `B N0 N`, `4 ≤ N`, `qbig ≤ ChartScales.Q N` |
| the three stage sequences | `initial`, `stages`, `D`, `pInitial`, `pStages` |
| the record | `E : StageEstimates h qbig A B P` |
| initial potential | `hInitial : EqOn initial (potential + initial stream family)` on the physical sublevel |
| initial direct | `hDirect : EqOn (rawSeries D 0) (initial angular family)` |
| initial pressure | `hPressure : EqOn pInitial (pressure + initial pressure family)` |

The conclusion is `ActualEndpointInputs.EndpointInputs` (`ActualEndpointInputs.lean:28`): for each
`x` with `x 2 ≠ 0` and `endpointRoot (2h) (x 2) < qbig`, a `OneSidedExtension` for every stage, in
each of the three families.

The body is one application of the base theorem (`GermEndpointInputs.lean:396`) with the same
field data, plus three derivations of jets from the record:

- `PhysicalJets.of_rawStage E.potential_bound` at `j + 1` (`GermEndpointInputs.lean:463`,
  constructor at `GermEndpointInputs.lean:53`);
- `PhysicalJets.of_rawStage E.direct_bound` at `j` (`GermEndpointInputs.lean:466`);
- `PhysicalJets.of_rawStage E.pressure_bound` at `j + 1`, after `pressureStages_succ`
  (`GermEndpointInputs.lean:469`).

**Code fact.** There is no endpoint-existence hypothesis. Every extension is derived from the
`RawStageBounds` fields of `E`; the only non-record hypotheses are the three `EqOn` statements at
the initial stage, and `ActualCandidateAssembly.endpoints` (`ActualCandidateAssembly.lean:1100`)
discharges those by `rfl`, with the direct case after `directStages_zero`. (read)

## 18. The carrier: three scales, each with a role

The fixed run is `runData` (`ActualCandidateAssembly.lean:476`), which bundles `invariant`, `step`
and `particular` from `ActualCyclePreservation` into `ActualStageEstimates.RunData`
(`ActualStageEstimates.lean:97`). The record's docstring is exact: it contains native wave
constructions, not a physical stage-bound or residual-bound oracle. `meanCycleInput`
(`ActualCandidateAssembly.lean:483`) supplies the mean and signed inputs through
`ActualCycleCoherence.mean_input_of_transport`; it is a theorem, not a hypothesis.

Three scales carry the geometry:

| Object | Definition | Role |
|---|---|---|
| `geometricThreshold` | `ActualCarrierGeometry.lean:26` | chosen once from the fixed nominal profile's positive reference charts, before `ActualPrimary.choice`; independent of Borel order, label and stage. Every carrier theorem takes `geometricThreshold ≤ N0`. |
| `firstBand` | `ActualCandidateConstruction.lean:142` | `max 4 (ActualCycleParameters.bandFloor B N0)`, with `bandFloor = (ActualPrimary.choice B N0).prepared.N` (`ActualCycleParameters.lean:236`). One positive band floor for every stage; `firstBand_four` (`ActualCandidateConstruction.lean:144`) gives `4 ≤ firstBand`. |
| `qbig` | `ActualCandidateConstruction.lean:155` | `ChartScales.Q (firstBand B N0)`, the scale in every `RawStageBounds`; positive by `qbig_pos`. |
| `residualBand` | `ActualCandidateConstruction.lean:165` | `firstBand + 1`; `twice_residual_scale` proves `2 * Q(residualBand) = qbig`, so a native point with `q / Q < 2` stays inside the raw field's validity. |

**Code fact.** The carrier hypothesis is one inequality, `geometricThreshold ≤ N0`; the band and
the scale are functions of `B` and `N0`, not additional choices. That is why `witness` takes only
`hN`. The charts and wave sums under `ActualCandidateConstruction` are not read here; §19 says so.

## 19. From the record to the three raw bounds

`actualStageEstimates` (`GluedStageEstimates.lean:684`) is one call to
`stageEstimates_of_component_bounds` (`:402`), which is one call to
`represented_raw_bounds` (`:350`). That theorem returns `∃ CA CB CP` with nonnegativity and the
three `RawStageBounds`; the record's three bound fields are those three conjuncts, assigned at
`:416`–`:418`.

| Record field | Bound on | Producer | Loss |
|---|---|---|---|
| `potential_bound` | `A` | `potential_bound` applied to `hbA` | `potentialLoss LA` |
| `direct_bound` | `Bdirect` | `direct_bound`, with no input bound | `directLoss h 0` |
| `pressure_bound` | `P` | `pressure_bound` applied to `hbP` | `pressureLoss LP` |

The A and P inputs are not hypotheses of the assembly. `current_potential_bound` (`:627`) and
`current_pressure_bound` (`:647`) supply `hbA` and `hbP`, with losses
`PhysicalStageBounds.potentialLoss h h 0` and
`PhysicalStageBounds.pressureLoss h (2 * CoordinateAlgebra.A h) 0`. The direct bound needs no
`hb`: `direct_bound` proves it from the mean data alone. `actualStageEstimates` then rewrites the
record's three loss fields to those same functions — `hA` and `hP` close by `max_self` — so the
`max` in the component losses is not a leftover choice.

**Code fact.** Each raw bound has the §9 shape “stage gain minus a loss with no stage argument”,
which is Lemma 9.8's requirement. The loss is a `K_m`-shaped component loss, not the printed
increment `ℓ_m`; `ℓ_m` is `SharpPhysicalCarrier.physicalLoss` (`:16`) and is consumed one level up
in `actual_increment_bound` (`WholeDomainPhysicalStageTheorem.lean:114`). The cumulative prefix and
residual loss is `paperLoss` (`WholeDomainPhysicalStageTheorem.lean:147`). The record has no
increment field, so it carries the state bound the next stage consumes, not (9.17) directly.

## 20. Theorem 1.1, clause by clause, and the sixteen steps

### 20.1 The clause map

`breakdownStatement` (`R3/ProblemStatement.lean:150`) is the paper's theorem with the competitor
clause; `theorem_1_1` (`R3/Theorem.lean:46`) is its proof term. Every clause is a field of
`CandidateProperties`, and every field has a producer:

| Paper clause | Lean field | Discharged by |
|---|---|---|
| `f` smooth | `force_smooth` | `compactForce_smooth` (`R3/ActualCandidate.lean:67`) |
| `f` compactly supported in `t > 0` | `force_support` | `PositiveTimeForce.force_tsupport_subset` (`R3/PositiveTimeForce.lean:61`) |
| `K` compact | `support_compact` | `SpatialLocalization.supportCylinder` |
| `u, p` smooth on `[0,1)` | `velocity_smooth`, `pressure_smooth` | `local_model_smooth` (`R3CompactCandidate.lean:112`) |
| supports in `K`, `0 ≤ t < 1` | `velocity_support`, `pressure_support` | `R3CompactCandidate.lean:214`, `:224` |
| `u(·,0) = 0` | `zero_initial_velocity` | the periodic field, restricted to the inner-cube germ |
| `div u = 0` | `divergence_free` | `local_model_divergence` (`R3CompactCandidate.lean:125`) |
| PDE on `[0,1)` | `navier_stokes` | `local_model_equation` (`R3CompactCandidate.lean:139`), zero case at `R3/ActualCandidate.lean:40` |
| `sup ‖u(t)‖_L² < ∞` | `energy_bounded` | `CompactEnergy.uniform_finite_energy` (`R3/CompactEnergy.lean:343`) |
| `limsup ‖u(t)‖_L∞ = ∞` | `speed_unbounded` | `local_model_unbounded` (`R3CompactCandidate.lean:162`) |
| no global finite-energy competitor | `¬ Nonempty (GlobalFiniteEnergySolution ν f)` | `candidate_at_viscosity` (`R3/ViscosityScaling.lean:172`) and `normalized_global_solution` (`:182`) |

Three differences are in the statement's shape, not in its content.

1. **The PDE interval.** The paper writes (1.1) on `[0,1)`; `navier_stokes` is
   `∀ t ∈ Ioo 0 1`. The residual is continuous on the closed half-domain — `u, p` are `C^∞` there
   and `f` is smooth — so the `t = 0` identity follows by continuity. No field is missing; the
   interval is open because the equation is differentiated only at positive times.
2. **`limsup` versus pointwise.** `SpeedUnboundedAtOne` (`R3/ProblemStatement.lean:94`) says: for
   every `M > 0` and every `δ > 0` there are `t ∈ (0,1)` with `1 − δ < t` and `x` with
   `M < ‖u(t,x)‖`. For a continuous slice with compact support, `‖u(t)‖_L∞` is the spatial
   supremum, so this is `limsup_{t↑1} ‖u(t)‖_L∞ = ∞`. The equivalence is not a separate
   declaration; the two definitions are read as equivalent here.
3. **The force class.** The paper's `f ∈ C_c^∞(R³ × (0,∞))` is a function on the open half-space;
   the Lean field is `ContDiff ℝ ∞ f` on all of `R³ × R` plus `CompactPositiveTimeSupport`
   (`tsupport f ⊆ Ioi 0 ×ˢ univ`). The zero extension is identified by
   `CompactPositiveTimeSupport.eq_zero_of_nonpos`. That is the standard total-function encoding,
   not an extra hypothesis.

### 20.2 The rest clause and the periodic corollary

The paper's Theorem 1.1 has no initial-rest clause. The tree proves a stronger statement,
`theorem_1_1_with_initial_rest` (`R3/Theorem.lean:26`), which adds
`∀ t, |t| ≤ 3/8 → u = p = 0`. `theorem_1_1` drops it at `:48` (the `_` in the `obtain`). It is
not dead: `PeriodicPaperTheorem.periodic_corollary` (`:155`) destructures the strengthened tuple
at `:158` and passes `hrest` to `compressedCandidate`; the compression needs the short-time
vanishing. So the clause is a strengthening of Proposition 10.1 consumed by Corollary 10.6, not a
clause of Theorem 1.1. No ledger row moves.

### 20.3 The sixteen steps

`PROOF_STEPS.md`'s verdicts are reused, not re-derived. The third column is the declaration the
step actually reaches; every one of the sixteen is anchored, so none is marked narrative.

| # | Paper | Lean | Verdict |
|---|---|---|---|
| 1 | Theorem 1.1 | `R3/Theorem.lean:46` | exact, on the path |
| 2 | Proposition 10.1 | `PaperLocalization.lean:28` | exact, **off the theorem's path**: the path uses `R3/ActualCandidate.lean:143` |
| 3 | Lemma 10.2 | `JointResidualLimits`; `LocalResidualFlatness`; `SpacetimeEndpoint.boundary_tensors_contDiff` | partial: the limit-tensor support clause |
| 4 | Lemma 10.3 | `SpacetimeGluing.smoothExtension_contDiff`; `SpatialBorelExtension.rightExtension_contDiff` | exact |
| 5 | Lemma 10.4 | `R3/IntegratedDissipation.lean:279` | exact |
| 6 | Lemma 10.5 | `R3/WholeSpaceComparisonClosure.eq_of_pressure_flux_bound`; `CandidateBreakdown.lean:43` | composition |
| 7 | Proposition 9.9 | `LocalPaperTheorem.local_theorem:179` | exact |
| 8 | Proposition 9.3 | `ActualStageEstimates.RunData.result` | composition |
| 9 | Lemma 9.7 | `ActualCandidateConstruction.lean:155`; `WholeDomainPhysicalStageTheorem.lean:154` | exact (a),(b); inexpressible (c) |
| 10 | Lemma 9.8 | `SharpPhysicalCarrier.lean:16`; `ExponentLedger.gain` | exact |
| 11 | Lemma 6.1 | `PartitionedCovariance.lean:323` | exact |
| 12 | Lemma 6.2 | `TorusCoverDegree.card_liftedRectangles`; `TorusAverages.squareAverage_covering_iterate`; `CommonCoverClass.bandGeometry_argumentCost_le` | partial: the fourth sentence |
| 13 | Proposition 7.2 | `PulseAmplitude`; `LinearWaveResidual` | partial: the map `f_m ↦ (t_m, π_m)` |
| 14 | Corollary 7.3 | `CorrectionStep` | partial: the operator the corollary is about |
| 15 | Proposition 7.6 | `SmoothCovariance`; `SignedCovariance` | partial: the map `Σ ↦ L_Σ` |
| 16 | Proposition 5.3 | `BaseResidual.truncationResidual_rate`; `SlowExpansionResidual.divergence_slowVelocity_eq_zero` | exact |

Step 2 is the one structural difference: `PaperLocalization` proves the paper's localization
clauses, but `theorem_1_1` reaches those clauses through `ActualCandidate`, which builds the
whole-space candidate directly. The two are consumers of the same construction, not the same
proof term. §5 records the path.

### 20.4 Three citation slips in the frozen step file

These are documentation facts about `PROOF_STEPS.md` at public `92cbc06d`; the file is not edited.

1. Step 1 says `breakdownStatement` has “five clauses” and then gives an eight-row table.
   `CandidateProperties` has twelve fields. “Five” is a narrative count, not a ledger count; the
   ledger's 74 is unaffected.
2. Step 7 writes the local theorem's binders as `h q* Xa Xext C A D u p`. The actual binder is
   `heatNormalization`, not `C` (`LocalPaperTheorem.lean:179`).
3. Step 10 names `BaseResidual.physicalLoss`. `BaseResidual` has no loss declaration; the printed
   `ℓ_m` is `SharpPhysicalCarrier.physicalLoss` (`:16`). The formula quoted in the step is correct.

**Code fact.** No clause of Theorem 1.1 and no one of the sixteen steps is unanchored: each clause
is a field with a producer, and each step is either a declaration or a named missing one. The
reconciliation moves no ledger count and revises no statement-level label.

## 21. The two current bounds, at body level

`current_potential_bound` (`GluedStageEstimates.lean:627`) and `current_pressure_bound`
(`GluedStageEstimates.lean:647`) are the last quantitative producers before the record. The
assembly path calls the `ActualCurrentParticularBounds` mode bounds
(`ActualCurrentParticularBounds.lean:873`, `ActualCurrentParticularBounds.lean:939`), not the
`SharpCurrentParticularBounds` namesakes (`SharpCurrentParticularBounds.lean:203`,
`SharpCurrentParticularBounds.lean:233`), which add a `(1+|log q|)^P` factor. The difference
matters for reading the loss: the path in use has no logarithmic factor at mode level.

**The statement.** For the potential mode, with the invariant `H` and `geometricThreshold ≤ N0`
fixed,

```lean
∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label B N0) (n : ℕ), 4 ≤ n →
  ∀ w ∈ ValidDyadicBandCover.band h n, physicalQ h w ≤ 1 →
  ‖iteratedFDeriv ℝ m (localPotentialMode (particularState x) l j n) w‖ ≤
    C * physicalQ h w ^ (h * ((1 / 2 + σ) + 1 / 2) - currentLoss h (2 * h) m)
```

`C` is fixed before the label, the band and the point. The pressure statement is the same with
`currentLoss (2 * CoordinateAlgebra.A h) (2 * h) m`; `currentLoss` is
`degree + ρ * m + graphLoss m + 1` (`ActualCurrentParticularBounds.lean:392`).

**The body** (`ActualCurrentParticularBounds.lean:873`, pressure at
`ActualCurrentParticularBounds.lean:939`):

1. Three projections of the invariant: carriers, input support, source class.
2. `actual_native_potential_bound` returns `A`, `p` and the native jets
   `≤ A * Q n ^ (h * ((1/2+σ)+1/2) − 2*h*m) * S n ^ p` on the native domain.
3. `vector_chart_physical_bound` transfers those jets to the physical mode at
   `(h, commonGap n)` and returns the single constant `C`. The native-to-physical gap is bounded
   by `commonGap_bound`.
4. One case split, on whether the profile radius lies in the nominal interval
   `Icc leftRadius rightRadius`:
   - inside: choose the chart, build `SmoothNear`, apply `native_bound_on_closed` to move the
     native jets onto the chart point, establish `q/2 ≤ Q n ≤ 2q`, apply the chart bound,
     rewrite along the germ `localPotentialMode_germ`, and close the exponent identity by
     `unfold currentLoss; ring`;
   - outside: `current_mode_annulus` supplies a zero germ, so the jet is zero and the right side
     is nonnegative.

The pressure body is the same with `actual_native_pressure_re_bound`,
`scalar_chart_physical_bound`, the `.2` half of `current_mode_annulus`, and one `neg_mul`
rewrite for the sign of `localPressureMode`.

**The body's only arithmetic is the exponent identity.** Every size estimate is in the two named
bounds; the body composes them and matches the exponent. This is a real closure of the item §7
used to mark `unverified`, and it is narrow: the native bound and the chart-copy bound are
applied, not replayed.

**The consumer chain, in order.**

| Step | Declaration | What it does |
|---|---|---|
| per mode | `ActualCurrentParticularBounds.lean:873` / `ActualCurrentParticularBounds.lean:939` | one constant per wave number; uniform in label, band and point |
| harmonic sum | `GluedStageEstimates.lean:489` / `GluedStageEstimates.lean:512` | `2250 * ∑ k ∈ modes, C k`; absorbs labels and bands through `local*_jet_bound_of_invariant` |
| glue | `GluedStageEstimates.lean:454` | a compatible family and a per-band bound give one `Bound` on the glued field |
| weaken | `ActualPhysicalStageBounds.lean:130` | `gain_le_current_exponent` (`GluedStageEstimates.lean:593`) and `current_potential_loss_le` (`GluedStageEstimates.lean:616`) / `current_pressure_loss_le` (`GluedStageEstimates.lean:622`) move the exponent to `gain − potentialLoss` / `gain − pressureLoss` |

**The bridge.** `current_loss_le_wave` (`GluedStageEstimates.lean:606`) proves, for `h < 1/2`,

```lean
degree + (2 * h) * m + graphLoss m + 1 ≤ waveLoss h m + degree
```

so the current loss sits inside the original wave loss. `current_potential_loss_le` and
`current_pressure_loss_le` instantiate it at `degree = h` and `2 * A h`. This is why the record's
loss fields close by `max_self` (§19): the exponent is a `K_m`-shaped component loss, not a new
loss. The printed `ℓ_m` is still one level up, in `SharpPhysicalCarrier.physicalLoss` (§19).

**Constants.** The mode constant is the product of the native constant and the
`vector_chart_physical_bound` constant, whose majorant is factored by
`mode_majorant_factorization` (private, same file) into `2^m * A * m! * (1+H)^m * B^m` times the
two scale powers. The glued constant is `2250 * ∑ C k` over the residual band's modes. They are
chosen once per mode by `choose_mode_constants` (`GluedStageEstimates.lean:467`), fixed before
the label and band, and never compared with a printed constant. That is finding 1 at the last
quantitative step: the term proves the bound has the paper's shape; the kernel does not weigh
the constant.

**What stays `derived`.**

- `actual_native_potential_bound` and `actual_native_pressure_re_bound`: applied, not replayed.
- `vector_chart_physical_bound` and `scalar_chart_physical_bound`: applied, not replayed.
- `CurrentParticularLabelBounds.localPotential_jet_bound_of_invariant` and its pressure
  counterpart: applied, not replayed.

**Code fact.** The A and P inputs of the record are reached without an added analytic
hypothesis: the only inputs are the invariant projections and `geometricThreshold ≤ N0`; the only
case split is the nominal annulus; the branch outside it is a zero germ, not an estimate.
Nothing compiled; no kernel replay; no ledger row moves. **No defect claimed.**
