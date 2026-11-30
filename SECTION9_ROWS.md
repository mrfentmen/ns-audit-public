# §9 at proof-term level: the cycle, its ledger, and the one row that is a `Finset`

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt` §9.1–§9.5
**Audit.** `ns-audit-public@92cbc06d` (E92, E94, E133, E134, E139, E149)
**Status.** `read` for §2–§6 and §8; `derived` for §1 and for §2(b)–(c). Nothing compiled. No defect claimed.

§9 is where the construction stops being a formula and becomes an induction. The audit placed
all eight rows at statement level. This pass asks the proof-term question instead: when a row says
"the residual is in the class", is the membership *proved*, or is it a field the next stage
receives? The answer differs by row, and the difference is the useful output.

---

## 1. Proposition 9.1 — three memberships, one conjunction, assembled not per-label

Paper (`ns.txt:5185–5192`): after adding the prescribed source, the normalized linear residual is
in `W_{α+1/2−3κ_s}`; the pressure amplitude is in `W_{α+1/2}`; and if `t_m ∈ W_α` the curl
correction is in `W_{α+1/2−κ_s}`, with cutoff tails admissible because their derivatives vanish to
infinite order.

`LocalizedWaveBounds.common_bounds_from_native_local:1014` states the three memberships as one
conjunction, repeated at `PeriodizedWaveBounds.lean:1256`:

```
WaveClass s W α a.common.amplitude
WaveClass s W α (a.commonCorrected s d).amplitude
WaveClass s W (α + 1/2) a.common.pressure
WaveClass s W (α + 1/2 - κ) (a.common.curlCorrection s d)
WaveClass s W (α + 1/2 - 3κ) (a.globalGood s d)
```

The residual object is `globalGood` (`PeriodizedWaveBounds.lean:799`), which is residual-minus-
explicit-tail by construction: `CorrectionInitializationNoOptions.linear_bound_and_identity:180`
proves `linearResidual = linearGood + excluded`. The tail qualifier is a theorem, not a hypothesis:
`FiniteHeadClass.waveClass_all_exponents:119` puts a finitely supported class in every exponent with
the same weight.

**`derived`.** I read E94's verbatim quotation of the conjunction and the identity that defines
`globalGood`, but did not open `LocalizedWaveBounds.lean:1014` in this pass. E94's limitation stands
and is a route difference: the paper states the result per label and harmonic `m`, the tree states
the assembled global coefficient with the label sum already taken. The per-harmonic form is not a
separate declaration.

## 2. Lemma 9.2 — clause (a) is read; (b) and (c) are E139's

Paper (`ns.txt:5242–5248`): (a) for a wave in `W_α` and a mean field with tangential components in
`M_µ` and radial in `M_{µ+1}`, the nonzero harmonics of `(w·∇*)v + (v·∇*)w` lie in `W_{α+µ−1/2}`;
(b) two curl-generated waves of one label give `W_{α+α′−κ_s}`, zero harmonic in `M_{α+α′−κ_s}`;
(c) distinct labels have zero products on their closed supports.

**(a), read.** `HarmonicMeanInteraction.meanCross_class:310` concludes, for every component `i` and
every `j ≠ 0`,

```
WaveClass s P (α + H - 1/2) (fun n x => meanCross c h b n i j x)
```

from `IncrementBounds s H h`, `WaveClass` bounds `b.WaveBounds s P α`, the band bounds at `−1/2`
on both frequency and angular frequency, `0 ≤ P`, and the operator/radius hypotheses. That is the
paper's exponent with `µ = H`. The split is in `IncrementBounds`'s three fields — radial at `H + 1`,
angular and axial at `H` — which is `(M_µ, M_{µ+1})` with the higher exponent on the radial slot.

**(b), (c): `derived`.** E139's evidence is `transport_wave_class`
(`HarmonicWaveInteraction.lean:386`), `transport_mean_class` (`:404`) and `labelCarrier_disjoint`
(`ActualCarrierGeometry.lean:342`). I did not reopen them; they are exact at `α + α′ − κ`, and the
zero-harmonic clause is a `MeanClass` statement of the same exponent.

## 3. Proposition 9.3 — the cancellation is an identity, but a *conditional* one

Paper (`ns.txt:5272`): three groups — the decomposition `R(u,p) = G + F` with supported sources and
one finite band-independent `H_j`; a flat remainder `|F|_m ≤ C q^N`; and the exact mean equations
including (9.6).

`PeriodizedWaveBounds.common_cancellation:1043` has the shape

```
(a.commonCorrected s d).harmonicResidual + source·carrier
  = (commonGood + commonGaussian)·carrier
```

but its proof opens by applying a **hypothesis** `hlocal`: for every copy, the local corrected
residual plus source equals `(localGood + localGaussian)·carrier`. So this theorem assembles the
identity over the finite cover; it does not prove the per-copy identity. That one is
`ParticularWaveAssembly.common_cancellation:1611` (and `ActualParticularDynamics:993` for the
native chart), where the same equation is derived from the local solve.

That division is the honest reading of the row: the decomposition is a theorem at the copy level
and an assembly at the global level, and reading only the global statement would overstate what it
proves. The supports are separate declarations —
`ActualCycleResidualBounds.source_support:59` puts every band's coefficient support inside
`modes x.coefficients.residualBand`, which is the fixed `Finset` E149 identified — and the mean
identity is `LiftedMeanResidual.angularMean_fullResidual:1174`, whose statement is that the actual
angular mean of the *full* residual equals `u.meanResidual c`, i.e. (9.6) with the stored base error
included.

## 4. Propositions 9.5 and 9.6 — the arithmetic is definitions, the state is not

Paper: 9.5 ends with the stage-0 fields forming a state in the sense of Definition 9.4 with
`B₀ = 0.7`, `C*₀ = 1.2`; 9.6 ends with a stage-`j+1` state whose orders are one tenth higher.

The arithmetic is not merely proved, it is *defined*:

- `ActualIterationLedger.residualWave_formula:231` — `residualWave J = J/10 + 7/10`, by rewriting
  `residualWave` through `ExponentLedger.waveExponent` and `sigma_formula`;
- `residualMean_formula:235` — `J/10 + 6/5`;
- `cycle_wave_output:239` — `waveExponent (sigma n) + 1/10 = residualWave (n+1)`, the increment as
  an identity between the stage exponent and the next stage's order.

At `J = 0` those are `0.7` and `1.2`. So the paper's numbers are consequences of two definitions and
one `ring`-level identity, not fitted constants.

What is not here is the existence half: that a `CorrectionState.State` exists at each stage with
those orders. That is `GluedStageEstimates.actualStageEstimates` and its component-bound chain,
which `LEADS.md` read to a single wave-class hypothesis on the actual source. The rows are placed
because the paper's *stated conclusion* in both is the order arithmetic; the state construction is
a different proposition's content.

## 5. Lemma 9.7 — one threshold, one domain, and a count that has no subject

Paper (`ns.txt:5669`): there is `q_big > 0`, independent of the correction stage and derivative
order, such that every finite partial sum is well defined below it; each stage needs finitely many
input derivatives; constants may depend on the stage.

- **(a) The threshold.** `ActualCandidateConstruction.qbig (B N0) := ChartScales.Q (firstBand B N0)`
  (`:155`), with `qbig_pos` (`:157`) and `qbig_le_choice` (`:159`). The type carries the
  independence: there is no stage argument and no order argument to vary.
- **(b) The finite partial sums.** `physicalDomain B N0` (`:189`) is the common domain, and
  `GermEndpointInputs.germ_stage_endpoints:316` carries
  `Jstages : ∀ j, PhysicalJets h qbig (stages j)` — one `qbig` across the whole sequence. The finite
  prefixes are `finiteVelocity` / `finitePressure` in `exact_physical_loss`
  (`WholeDomainPhysicalStageTheorem.lean:154`), which quantifies `∀ J` on one
  `physicalSublevel h (commonQ B N0)`. That is the paper's "every finite partial sum", and it is a
  theorem, not a hypothesis.
- **(c) Finitely many input derivatives.** **Unstatable.** Every Lean term is finite, so the paper's
  assertion is that its per-stage estimate is a finite expression in finitely many jets, which the
  kernel establishes by the term existing. E133 reached the same conclusion by search; the
  type-level reason is stronger than the search.

**The concrete node.** The node is the proof term of `current_pressure_bound`
(`GluedStageEstimates.lean:647`) at order `m`. The paper's clause says that term consumes finitely
many input amplitude derivatives. It does: the pressure reconstruction (9.16) inverts the
second-order `Q²A`, so the term's input orders are not its output order. But the count is a
property of the term, not of the field. `StageEstimates.pressure_bound`
(`MixedCandidateAssembly.lean:54`) is a bound at the same `m`, `RawStageBounds` carries one order
index, and no declaration has the type “output order `m` consumes input order `m + k`”. That is
the inexpressibility: no declaration is missing; the proposition has no subject. A reader can
check it with (9.16), the record's type and the paper's sentence — the tree adds nothing that
could carry the count.

**Read** for (a) and (b); **E133's finding**, sharpened by the node above, for (c).

## 6. Lemma 9.8 — the printed loss is the definition; the error term is dropped, not bounded

Paper (`ns.txt:5734`): for every derivative order `m`, with `g_j = h j /10`,
`ℓ_m` and `K_m` independent of `j`, bounds (9.17)–(9.18b), the last with a flat remainder `E_{j,m}`.

- `SharpPhysicalCarrier.physicalLoss h m = 2A + (m+1)(1 + 3h/2)` — the paper's `ℓ_m`, with the
  `(m+1)` that carries the recovery derivative.
- `WholeDomainPhysicalStageTheorem.actual_increment_bound:114` states the increment bound at
  `gain h (j+1) − physicalLoss h m`, with `∃ C, ∃ P` quantified **inside** `∀ j m` and before
  `∀ w ∈ physicalSublevel`. `C` and `P` may depend on `j` and `m`, as the paper's `C_{j,m}` do;
  nothing may depend on the point.
- `paper_physical_loss:243` is the all-orders `∀ k ≤ m` form, and its residual conclusion carries
  **no** `E_{j,m}` — the flat remainder is absorbed, so the paper's error term is unnecessary rather
  than omitted.

**Read.** The one thing not checked here is that `paperLoss`'s `max (finiteLoss) (fixedLoss)` is the
`K_m` a later step needs; E134's caveat stands, and its answer is that the consumers take
`paperJetLoss` itself.

### 6.1 The three losses, symbol by symbol

| Code | Formula | Paper symbol | Difference |
|---|---|---|---|
| `SharpPhysicalCarrier.derivativeCost h` (`:14`) | `1 + 3h/2` | `s_t` (9.19) | none |
| `SharpPhysicalCarrier.physicalLoss h m` (`:16`) | `2A(h) + (m+1)(1+3h/2)` | `ℓ_m` (9.17) | none; `A(h) = 1/2 + h` (`CoordinateAlgebra.lean:18`) |
| `PhysicalGraphBounds.waveLoss h m` (`:1322`) | `m(m+2) + m + hm/2 + 1` | none | quadratic in `m`, not `ℓ_m` |
| `PhysicalMeanJetBounds.loss degree m` (`:132`) | `m(m+2) + 1 + degree` | none | quadratic; the mean-chart loss |
| `PhysicalStageBounds.potentialLoss h h 0 m` (`:296`) | `max (waveLoss h m + h) (loss (A−1/2) m)` | `K_m`-shaped | not printed; the record's potential loss |
| `PhysicalStageBounds.pressureLoss h (2A) 0 m` (`:303`) | `max (waveLoss h m + h) (loss (2A) m)` | `K_m`-shaped | mean degree `2A` matches the paper's `Q^{-2A}` pressure rescaling |
| `PhysicalStageBounds.directLoss h 0 m` (`:300`) | `loss (A) m` | none | the direct angular mean |
| `WholeDomainPhysicalStageTheorem.paperLoss` (`:147`) | `max (finiteLoss) (fixedLoss)` | `K_m` | the cumulative object; `paperJetLoss` sums it over `k ≤ m` |
| `PhysicalClassBounds.physicalLoss h σ m` (`:446`) | `waveLoss h m − σ` | none | a different signature: the wave sum with an offset |
| `PhysicalResidualJetBounds.physicalLoss h β m` (`:742`) | `loss (residualDegree h) m + βm` | none | the residual loss |

**Reading.** Only `SharpPhysicalCarrier.physicalLoss` is the paper's `ℓ_m`, and it is exactly the
printed formula: `2A` for the two physical rescalings, `(m+1)` for `m` derivatives plus the one
recovery derivative, and `1+3h/2 = s_t` for every derivative. Since `s_t ≥ s_x = 1/2 + h/2` for
`h ≥ 0`, charging every space–time derivative at the time rate is the safe direction, and the code
matches it. The `max` losses in `PhysicalStageBounds` are not `ℓ_m`; they are `K_m`-shaped
(quadratic in `m` through `graphLoss m = m(m+2)`) and are the losses the mixed record actually
carries. The paper prints no formula for `K_m`, so there is no symbol to differ from; the tree's
cumulative object is `paperLoss`, and `paperJetLoss` is the all-orders form. No ledger row moves:
these are code facts about which loss is which, not a change of placement.

## 7. Proposition 9.9 — the summed field, in one application

Paper (`ns.txt:5794`): there are smooth `(u_loc, p_loc)` on `Ω*`, obtained by summing the finite
corrections, with `div u_loc = 0` and all conclusions of Theorem 3.1.

`LocalPaperTheorem.local_theorem:179` is exactly that: it existentially quantifies
`h, qstar, Xa, Xext, heatNormalization, A, D, u, p` and concludes `Properties …`. The proof is two
lines — `LocalResidualFlatness.selected_schedule` supplies the schedule and the fields, and
`properties_of_schedule` turns the schedule into the `Properties` record.

**Read.** The clause list is a structure, so "all conclusions of Theorem 3.1" is a field-by-field
match rather than a citation; E92 already read the fields. The proof term adds one fact worth
recording: the summed field is not a limit of the stage sequence at all — it is obtained from the
selected schedule, and the finite partial sums are a separate object. That is why Proposition 9.9
does not need Lemma 9.7's `qbig`.

---

## 8. What this changes

| Row | Audit status | After this pass |
|---|---|---|
| Proposition 9.1 | placed | derived: three memberships in one conjunction; `globalGood` is residual-minus-tail; per-label form not exposed |
| Lemma 9.2 | placed | (a) read at `α + H − 1/2`; (b), (c) derived from E139 |
| Proposition 9.3 | placed | read: the global cancellation *assumes* the per-copy identity; the copy-level theorem is the substantive one |
| Proposition 9.5 | placed | read: `0.7` is a definition at `J = 0`; state existence is a different chain |
| Proposition 9.6 | placed | read: `+1/10` is `cycle_wave_output`, an identity |
| Lemma 9.7 | partial-inexpressible | read (a), (b); (c) unstatable, with the concrete node in §5 |
| Lemma 9.8 | placed | read: `ℓ_m` is the printed expression; `E` dropped because absorbed |
| Proposition 9.9 | placed | read: one application of `selected_schedule`; not a stage limit |

No ledger edit. `ns-audit` stays frozen at `92cbc06d`.

## Limits

- **Nothing compiled.** Statements and proof terms only.
- **§1 and §2(b)–(c) are `derived`** from the audit's quotations and the named declarations; the
  declarations themselves were not reopened.
- **§4's construction half** (`GluedStageEstimates`, `ActualStageEstimates`) is `LEADS.md`'s reading,
  not this pass's.
- The `Finset` `modes` was read at its consumer `source_support`, not at `ActualCycleResidualBounds:44`.
