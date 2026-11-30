# §10 at proof-term level: the six rows that build the whole-space force

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt` §10.1–§10.2, Corollary 10.6
**Audit.** `ns-audit-public@92cbc06d` (E137, E142, E143, E150, E167)
**Status.** `read` for §1–§4 and §6; `derived` for §5. Nothing compiled. No defect claimed.

§10 is the shortest route from the local construction to the theorem, and it is the one place
where the paper's proof is written to be *followed*: cut, take limits, extend, integrate the
energy, compare, periodize. The section-level audit placed five of the six rows and left Lemma
10.2 partial. This pass reads the proof terms and finds that the five placed rows are placed on
**the declarations that do the work**, not on a restatement of the paper's sentence — and that
Lemma 10.2's gap is narrower than E150 recorded, but in a different place.

---

## 1. Proposition 10.1 — the candidate is constructed, clause by clause

Paper (`ns.txt:5955–5963`): a compact `K`, smooth `u`, smooth `p` on `ℝ³ × [0,1)`, supports in
`K` for every `0 ≤ t < 1`, `div u = 0`, both zero for small `t ≥ 0`, agreeing with `u_loc, p_loc`
near the origin for times close to one.

The paper proves this by cutting the local fields: `u = curl(cA) + cB e_θ`, `p = c p_loc`, then
extending by zero (`ns.txt:5975–5990`). The tree does the same thing with one structural
difference: it never states the agreement clause as a theorem, because the whole-space fields
**are** the cut local fields by definition.

| Paper clause | Tree |
|---|---|
| smooth `u`, `p` | fields `velocity_smooth`, `pressure_smooth` of `R3CompactCandidate.Properties` |
| one compact `K` containing both supports, `0 ≤ t < 1` | `support_compact`, `velocity_support`, `pressure_support`, with `K := supportCylinder` |
| `div u = 0` | `local_model_divergence` — germ equality transfers the periodic divergence, and the zero region is handled by the same germ argument |
| zero for small `t ≥ 0` | `TimeLocalization.activatedVelocity_zero_early` / `activatedPressure_zero_early`; the `3/8` interval is carried by `ActualCandidate.selected_candidate_one_with_initial_rest` (`R3/ActualCandidate.lean:143`) |
| agrees with `u_loc, p_loc` near the origin, near `t = 1` | definitional: `velocity A B = activatedVelocity (cutVelocity A + cutPotential B)` and `pressure P = activatedPressure (cutPressure P)` (`R3CompactCandidate.lean:201,204`) |

The construction theorem is `R3CompactCandidate.of_periodic_local_model`
(`R3CompactCandidate.lean:179`), and it is assembled from four gluing lemmas, one per clause that
is not definitional: `local_model_smooth` (smoothness by `congr_of_eventuallyEq` on the inner cube,
and by `contDiffWithinAt_const` off the support cylinder), `local_model_divergence`,
`local_model_equation`, `local_model_unbounded`. `of_localized_fields` (`:248`) is the same
theorem applied to the three raw sums retained by `ActualCandidateAssembly.selected_witness`.

**Read, and complete.** The proof term is a clause-by-clause gluing argument, not a citation. The
one paper sentence with no Lean counterpart — "both cutoffs are one near `(0,1)`, so the local
fields are unchanged there" — is the definitional row above: `velocity` and `pressure` are built
*from* the local fields, so there is nothing to prove. That is a stronger reading than the paper's
neighbourhood statement, not a weaker one.

## 2. Lemma 10.2 — where the uniformity actually fails, and why it does not reach Theorem 1.1

Paper (`ns.txt:5997–6030`): every `∂_x^α ∂_t^j f` converges **uniformly on `ℝ³`** as `t ↑ 1`;
the limits `F_j` are `C_c^∞`, supported in `K`, vanish at the origin, and are compatible under
spatial and time differentiation, with the integral identity (10.10).

E150 left this row partial on one missing statement: no declaration gives the limit tensors a
support, so the upgrade from locally uniform to uniform on `ℝ³` is not made. Reading the
construction module confirms E150's diagnosis and localises it:

- The only convergence hypothesis in `CandidateFromLimits` is
  `hlim : ∀ n, TendstoLocallyUniformly (fun t x => iteratedFDeriv ℝ n (residual …) (t,x)) (fun x => L x n) (𝓝[<] 1)`
  (`CandidateFromLimits.lean:39`). It is **local** uniformity, assumed, not derived.
- `force_boundary_jets` (`:128`) identifies every full jet of the constructed force at `t = 1`
  with `L x n`. That is (10.6)'s limit, and it is only as global as `L` is supported.
- `force_smooth` (`:86`), `force_time_support` (`:124`) and `force_derivative_decay` give global
  smoothness, compact time support and polynomial decay of the **force's** jets. None of them
  states a support for `L`, because `L` is an input.

So the paper's last step — "all these derivatives vanish off `K`, therefore uniformly Cauchy on
`ℝ³`" — needs a support hypothesis on the limit that the abstract interface does not carry. That
is exactly E150's finding, and it is a **formalization-limit** of the conditional module
`CandidateFromLimits`, not a false step.

**What does not follow from that, and is worth recording.** Lemma 10.3 is proved from the cutoff
product, not from the `F_j` (E137). The whole-space candidate of Theorem 1.1 does not go through
`CandidateFromLimits`'s `L`: `R3CompactCandidate.of_localized_fields` receives a periodic
candidate whose `force_support` is already a field, and the theorem's force is
`PositiveTimeForce.force (compactForce f)` with compact spatial support proved at
`force_tsupport_subset` (`R3/PositiveTimeForce.lean:61`). On that force, "vanishes off `K`" is a
theorem, and local uniformity plus compact support gives global uniformity in the only form the
proof uses. The gap is real at the interface and inert for the theorem.

**Verdict: `derived`.** I did not follow `SpacetimeGluing.smoothExtension` or
`SpacetimeEndpoint.contDiffOn_joint_extension`; I read the hypothesis, the jet identification, the
support theorems, and the consumers. The row stays partial for the reason E150 gives.

## 3. Lemma 10.3 — the extension is a product, and its support is a theorem

Paper (`ns.txt:6071`): the force extends to `C_c^∞(ℝ³ × (0,∞))`, supported in `K × (0,1)`.

Tree: `PositiveTimeForce.force f := fun z => timeCutoff z.1 • f z` (`R3/PositiveTimeForce.lean:46`),
with `timeCutoff` equal to one on `[3/8, 1]` and zero outside `[1/16, 21/16]` (`:21`, `:34`).

- Smoothness: `force_contDiff` (`:49`) — `(timeCutoff_contDiff.comp contDiff_fst).smul hf`. One line,
  because both factors are globally smooth.
- Compact support: `force_tsupport_subset` (`:61`) proves
  `tsupport (force f) ⊆ [1/16, 21/16] × K` from `tsupport f ⊆ univ × K`. This is the paper's
  `K × (0,1)`, with the temporal margin made explicit.
- Positive time: `force_compactPositiveTimeSupport` (`:72`) upgrades that to
  `HasCompactSupport ∧ tsupport ⊆ {t > 0}`, which is the tree's `CompactPositiveTimeSupport`
  (`R3/ProblemStatement.lean:66`). The zero extension is then forced:
  `CompactPositiveTimeSupport.eq_zero_of_nonpos` proves the extension vanishes at every `t ≤ 0`.

**Read, and complete.** There is no choice of extension and no compatibility argument here — the
cutoff multiplies a force that is already globally smooth. The paper's phrase "a smooth extension
requires compatible limits" belongs to Lemma 10.2, and Lemma 10.3 does not consume it.

## 4. Lemma 10.4 — the energy bound, with the paper's constants and not an existential

Paper (`ns.txt:6115–6137`): with `F(t) = ∫_0^t ‖f(s)‖₂ ds`, `F(1) < ∞` and
`‖u(t)‖₂² + 2∫_0^t ‖∇u‖₂² ≤ F(t)²` for `0 ≤ t < 1`; kinetic energy uniformly bounded; total
dissipation finite. Proof: divide (10.14) by `(‖u‖² + δ²)^{1/2}`, discard dissipation, integrate
from zero, let `δ ↓ 0`; then integrate (10.14) again and use `2∫F′F = F²`.

The tree splits this into four declarations and the split is the interesting part.

| Paper step | Tree |
|---|---|
| `F(1) < ∞`, i.e. `‖f(·)‖₂` is interval-integrable | `l2Norm_intervalIntegrable` (`R3/ForceL2Norm.lean`), from compact spacetime support + continuity |
| `2∫_0^t F′F = F(t)²` | `integral_l2Norm_cumulative_eq_sq` — the exact square-primitive identity, proved from `HasDerivAt (cumulativeForceNorm …) (l2Norm f t) t` |
| divide by `(‖u‖²+δ²)^{1/2}`, `δ ↓ 0`, get `‖u‖ ≤ F` | `SharpEnergyBound.sqrt_energy_le_integral`, applied at `candidate_l2Norm_le_cumulativeForceNorm` (`R3/IntegratedDissipation.lean:143`) with `E := l2Sq u`, `q := l2Norm f`, and the hypothesis `E′ ≤ 2√E·q` derived from the energy balance by discarding `ν·dissipation` |
| `l2Sq u t ≤ F(t)²` and the dissipation inequality | `candidate_energy_dissipation_le` |
| total dissipation finite on `[0,1)` | `candidate_integrable_dissipation` (`:73`): exhaustion at `T ↑ 1`, uniform bound `(2E+C)/(2ν)` on every `Ioc 0 T`, then `integrableOn_Ioc_of_intervalIntegral_norm_bounded_right` |
| pass the bound to `t = 1` | `candidate_total_dissipation_le` (`:248`): `le_on_closure` on `Ico 0 1` |

**The coefficient is exactly the paper's.** `energy_balance` (`R3/CompactEnergy.lean:202`) states
`energyRate = -2·dissipation + 2∫⟪u,f⟫`, i.e. `d/dt‖u‖² = -2‖∇u‖² + 2⟨f,u⟩`, which is (10.14)
multiplied by two. `sqrt_energy_le_integral` takes `E′ ≤ 2√E q` — the same `2` that the chain rule
cancels — and proves `√E ≤ ∫q` by regularising `√(E+ε²)` and letting `ε → 0`. The paper's `δ` and
the tree's `ε` are the same device, and in the tree it is inside the lemma rather than inlined at
the call site.

No `∃ C` appears anywhere on this path: `candidate_energy_estimates` (`:279`) returns the four
statements with `F` the actual cumulative force norm.

**Read, and complete.** This is the cleanest row in the section: every constant is explicit, and
the only hypothesis is `CandidateProperties`.

## 5. Lemma 10.5 — the comparison, and the competitor class it is stated for

Paper (`ns.txt:6143`): fix `T < 1`; if `v, P` is smooth at viscosity one on `ℝ³ × [0,T]`, with the
force of Lemma 10.3, zero initial velocity, and `v ∈ L^∞([0,T]; L²)`, then `v = u` there. The proof
recovers `∇π` as a Riesz transform of `g_ij` (no growth condition on `P`), bounds the flux on
`B_R`, and lets `R → ∞`.

Tree: `WholeSpaceUniqueness.classical_uniqueness_on_Icc` (`R3/WholeSpaceUniqueness.lean:30`) is the
likelihood of the same statement with the paper's hypotheses made explicit:

- the reference's finite energy is **derived** from compact support, not assumed:
  `CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab`;
- the competitor contributes exactly `UniformFiniteEnergy (Icc 0 T) v`, i.e. `L^∞L²` plus square
  integrability at every time — the paper's hypothesis, and nothing else;
- no support, decay, pressure growth or derivative bound on `v`;
- the pressure flux bound is produced by `PressureFlux.exists_uniform_actual_pressure_flux_bound`
  from `PressureRecovery.Hypotheses` (`R3/PressureRecovery.lean:33`), whose ten fields contain
  smoothness of `p` and `q` but no pressure bound. That is `gradient_recovery` (`:407`) again —
  the step both outside readers stopped at.

`candidate_unique_on_Icc` (same file, below `classical_uniqueness_on_Icc`) discharges the
candidate's clauses and handles `T = 0` separately, where the conclusion is the two zero initial
conditions. `candidate_global_agrees_before_one` (`:104`) restricts a global competitor to
`[0,t]` for each `t < 1` and applies it. That is the paper's use of the lemma, and it is the
consumer the front door's checkpoint 4 relies on.

One difference to record: the paper fixes the force `f` and writes the equation for `v` against
it; the tree states residual **equality** `navierStokesResidual 1 u p = navierStokesResidual 1 v q`.
Residual equality is the weaker hypothesis (the force cancels without being named), and
`candidate_unique_on_Icc` instantiates it from the candidate equation and the competitor equation.

**`derived` for the interior of `classical_uniqueness_on_Icc`.** I read the statement, the
hypothesis record, and the two consumers; I did not re-follow `eq_of_pressure_flux_bound` in this
pass — that is `PRESSURE_FLUX_BRIDGE.md`, already read end to end.

## 6. Corollary 10.6 — the torus is a quotient of the constructed field, not a new construction

Paper (`ns.txt:6338`): for every `ν > 0`, a smooth force on `𝕋³ × [0,∞)`, compactly supported,
with a smooth solution that is singular at time one and has no global smooth periodic competitor.

Tree: `PeriodicPaper.periodic_corollary` (`PeriodicPaperTheorem.lean:155`) proves the full
quantified statement by:

1. taking the whole-space `theorem_1_1_with_initial_rest` and compressing its spatial support
   into the central quarter cube (`exists_compression_scale`, `ParabolicScaling.compressedCandidate`);
2. periodizing the compressed fields (`of_compact_candidate`, `:92`), which uses
   `contDiff_periodize` (`PeriodicLocalization.lean:155`) for smoothness, `navier_stokes_periodize`
   for the equation, and `periodize_tsupport_on_fundamentalCube` for the support clause;
3. excluding a global **periodic** competitor through `PeriodicViscosity.excludes_global_solution`,
   which is the same `candidate_global_agrees_before_one` argument with the periodic fields.

Two details that matter for the statement:

- Smoothness on `𝕋³` is represented by spatial periodicity of the lift
  (`UnitSpatialPeriodsOn`), and the support clause is `tsupport ∩ fundamentalCube ⊆ K`, not
  compact support of the lift — a nonzero periodic lift is never compactly supported. This is the
  correct encoding, and `PeriodicPaper.CandidateProperties` states it that way.
- The competitor class is `GlobalSmoothSolution`, which carries `velocity_periodic` and
  `pressure_periodic`. The corollary therefore excludes periodic competitors only, which is what
  the paper claims. The comparator version is converted both ways by
  `PeriodicComparatorSolution.periodicPaperSolution_of_comparator`.

**Read, and complete.** The only non-formal step is the compression, and it is a scaling with
`exists_compression_scale` supplying `K ⊆ fundamentalInterior`, `|x_i| ≤ 1/4` on the support and
`SupportedInCube (1/4) f` — the three hypotheses `of_compact_candidate` needs.

---

## 7. What this changes

| Row | Audit status | After this pass |
|---|---|---|
| Proposition 10.1 | placed | read: constructed clause by clause; agreement clause definitional |
| Lemma 10.2 | partial | partial, E150 confirmed at the hypothesis: `hlim` is local and `L` has no support; gap confined to `CandidateFromLimits`, unused by Lemma 10.3 |
| Lemma 10.3 | placed | read: product cutoff, support and positive-time margin both theorems |
| Lemma 10.4 | placed | read: constants explicit, `δ`-regularisation inside `sqrt_energy_le_integral`, no `∃C` |
| Lemma 10.5 | placed | derived: hypothesis record and consumers read; interior is `PRESSURE_FLUX_BRIDGE.md` |
| Corollary 10.6 | placed | read: compression → periodisation → periodic comparison, one path |

No ledger edit. `ns-audit` stays frozen at `92cbc06d`.

## Limits

- **Nothing compiled.** Statements and proof terms only; no Lean toolchain on this machine.
- **§5 is `derived`.** The interior of `classical_uniqueness_on_Icc` is the pressure-flux chain, read
  in `PRESSURE_FLUX_BRIDGE.md`; it was not re-followed here.
- **§2 is `derived` at the gluing layer.** `SpacetimeGluing.smoothExtension` and
  `SpacetimeEndpoint.contDiffOn_joint_extension` were not opened.
- The `ActualCandidateAssembly` layer that supplies `selected_witness` was not re-read; §1 reads the
  conversion from its output, not the assembly.
