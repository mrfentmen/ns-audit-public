# `gradient_recovery`, expanded

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Audit reading.** `ns-audit-public@92cbc06d`, `PRESSURE_RECOVERY_MAP.md`
**Status.** `read` for every stage below. Nothing was compiled. No defect claimed.

This is the step the audit called the largest unexpanded one, and the step both
outside reviews stopped at. `PRESSURE_RECOVERY_MAP.md` named each declaration and
said it had not replayed the proof. This document replays it.

## The claim being proved

```lean
theorem gradient_recovery {T t : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ x, spatialPartial k (fun y => (p - q) (t, y)) x * ψ x) =
      -(∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorDiff u v t i j)
        (partialCLM k (realTest ψ hψ hcψ))).re
```
`NavierStokes/R3/PressureRecovery.lean:407`

In words: **the physical pressure-gradient pairing equals minus a canonical Riesz
pairing of the velocity-tensor difference.** The left side is the object that
appears in the localized energy identity. The right side is the object the flux
estimate bounds. The theorem says the equation, not a normalization, identifies
them.

Read the statement closely, because three things it does *not* say are the whole
point:

- It does not construct a pressure function. Only the gradient pairing appears.
  `averaged_value_zero` says so in its docstring: "No representative of the
  physical pressure on Schwartz tests has been introduced."
- It does not assume decay, growth, integrability at infinity, mean-zero, or any
  normalization on `p` or `q`.
- It holds at every interior time, not after averaging. The averaging is internal
  machinery, discarded in stage 11.

## The hypotheses, in full

`Hypotheses` at `PressureRecovery.lean:33` has exactly ten fields:

| Field | Statement | Is it a pressure assumption? |
|---|---|---|
| `positive` | `0 < T` | no |
| `smooth_u`, `smooth_v` | `ContDiffOn ℝ ∞` on the slab | no |
| `smooth_p`, `smooth_q` | `ContDiffOn ℝ ∞` on the slab | **the only pressure assumptions** |
| `div_u`, `div_v` | pointwise divergence-free on `Ioo 0 T` | no |
| `equation` | the Navier–Stokes residuals agree pointwise | no |
| `energy_u`, `energy_v` | `UniformFiniteEnergy (Icc 0 T)` | no |

Both velocities live on all of `ℝ³`. Neither is compactly supported, neither is
assumed to decay, and the pressure is smooth but otherwise unconstrained — it may
grow arbitrarily fast at spatial infinity.

---

## Stage 1 — the pressure enters, once, as a gradient against a compact test

`ConservativeDifference.weak_pressure_gradient`
`NavierStokes/R3/ConservativeDifference.lean:223`, slab form at `:281`

The conservative form of the difference equation is applied pointwise:

```
∂ₖ(p − q) = Δ(u − v)ₖ − ∂ₜ(u − v)ₖ − Σᵢ ∂ᵢ Tₖᵢ        (T = tensorDiff u v)
```

(`conservative_difference_equation`, from `difference_equation` + `advection_difference`
+ `pressureGradient_component` + `tensorDiff_divergence`.) Pair each side against
a compact `ψ`:

```
∫ ∂ₖ(p−q)·ψ  =  ∫ (u−v)ₖ·Δψ  −  ∫ ∂ₜ(u−v)ₖ·ψ  +  Σᵢ ∫ Tₖᵢ·∂ᵢψ
```

Mechanism, all three terms use compactness of `ψ` and nothing else:

- `Δ` moves onto `ψ` by two integrations by parts — `integral_scalarLaplacian_mul`.
- `Σᵢ ∂ᵢ Tₖᵢ` moves onto `ψ` by one — `integral_tensorDiff_divergence_mul`.
- `∂ₜ` stays on the velocity; the identity is an identity at fixed `t`.

Two details worth keeping:

1. **Continuity of `∂ₜ(u−v)ₖ` is derived, not assumed.** `hdt` is obtained by
   rewriting the time derivative through the equation itself, so no separate
   regularity of the time derivative is a hypothesis.
2. **`smooth_p` is used here for the last time as a smoothness claim.** It is what
   gives `∂ₖ(p−q)` a continuous representative so the integral exists. Nothing about
   the size of `p` is used, anywhere.

This is the only place in the entire chain where the pressure is touched, and it is
touched as `∂ₖ(p−q)` against a compact test.

## Stage 2 — the differentiated Poisson identity, derived

`ConservativeDifference.weak_pressure_poisson`
`NavierStokes/R3/ConservativeDifference.lean:431`

Replace `ψ` by `∂ₖψ` in stage 1 and sum over `k`. The left side becomes a gradient
pairing, which `integral_gradient_pairing` (`:403`) converts into `−∫(p−q)·Δψ`.
The two velocity terms die:

- the Laplacian term, because `Σₖ∫(u−v)ₖ·Δ∂ₖψ = Σₖ∫(u−v)ₖ·∂ₖ(Δψ)` (commuting
  partials, `partial_scalarLaplacian`) and the difference is divergence-free, so
  `integral_divergence_free_test` (`:342`) kills it;
- the time-derivative term, by `integral_time_derivative_divergence_free`: the
  compact pairing `Σₖ∫(u−v)ₖ∂ₖψ` is identically zero in time, so its derivative is
  zero, and that derivative is the term in question.

What survives:

```
∫ (p−q)·Δψ  =  − Σₖ Σᵢ ∫ Tₖᵢ · ∂ᵢ∂ₖψ
```

This is the differentiated Poisson equation for the pressure difference. It is
**derived from the residual equality**, not assumed. No boundary term appears at
any step, because `ψ` is compact.

## Stage 3 — put the time derivative on the test

`PressureTemporalIdentity.pressure_time_identity`
`NavierStokes/R3/PressureTemporalIdentity.lean:187` (interval form, then transported
to `Icc 0 T`)

Multiply stage 1 by a temporal test `a` with `tsupport a ⊆ Ioo 0 T` and integrate in
`t`. Integrate by parts in time so `∂ₜ` lands on `a`:

```
∫ₜ a·∫∂ₖ(p−q)ψ = ∫ₜ a·∫(u−v)ₖΔψ + ∫ₜ (∂ₜa)·∫(u−v)ₖψ + ∫ₜ a·Σᵢ∫Tₖᵢ∂ᵢψ
```

Three inputs, each doing one job:

| Input | Declaration | Job |
|---|---|---|
| `F` continuous on `[0,T]` | `component_test_continuousOn` | FTC endpoint values |
| `D` continuous on `(0,T)` | `component_time_test_continuousOn` | integrand legality |
| pointwise `HasDerivAt` | `component_test_hasDerivAt` | differentiation under the integral |

`compact_time_integration_by_parts` closes it, and the boundary terms vanish
because `a(0) = a(T) = 0` — which is exactly `tsupport a ⊆ Ioo 0 T`. This is the
first of three places where compact support is load-bearing rather than decorative.

**Why this stage exists.** After it, every velocity term is a time average weighted
by `a` or `∂ₜa`, and the pressure is still an *integral* over time. The next stage
turns the left side into a single pairing of averaged data, which is what makes the
functional linear on the test.

## Stage 4 — Fubini, so the averaged coefficients are the paper's coefficients

`PressureRecovery.noncanonical_average_identity`
`NavierStokes/R3/PressureRecovery.lean:129`

The averaged objects are defined once:

```
velocityAverage T a u v k   = timeAverage T a (fun z => (u−v) z k)
tensorAverage   T a u v i j = timeAverage T a (fun z => tensorDiff u v z.1 i j z.2)
```

Their integrability is not assumed either, it is inherited:

| Fact | From | Uses |
|---|---|---|
| `velocityAverage_memLp` (`:60`) | `timeAverage_difference_component_memLp_two` | joint smoothness + uniform finite energy |
| `tensorAverage_integrable` (`:66`) | `timeAverage_tensorDiff_integrable` | same |
| `tensor_bound` (`:72`) | `uniformFiniteEnergy_tensorDiff_bound` | the `L¹` bound uniform in `t` |

Then each pairing is exchanged for a time integral of the pointwise pairing:
`velocityAverage_pairing`, `tensorAverage_pairing`, and for the canonical Riesz
pairing `pressurePair_tensorAverage` (`:116`), which needs the Riesz test to be
bounded (`exists_bound_rieszTest`, `RieszSymbolRegularity.lean:115`).

Assembling with stage 3 gives the identity that carries the argument: **the three
averaged velocity terms equal the time integral of the physical pressure pairing.**
No pressure representative has appeared.

## Stage 5 — the functional, and where its constant comes from

`PressureFunctionals.averagedPressureDifferenceValue`
`NavierStokes/R3/PressureFunctionals.lean:122`

```
F(ψ) = ∫ W₀·Δψ + ∫ W₁·ψ + Σᵢ∫ Gₖᵢ·∂ᵢψ + ΣᵢΣⱼ pressurePairᵢⱼ(Gᵢⱼ, ∂ₖψ)
```
with `W₀ = velocityAverage a`, `W₁ = velocityAverage (deriv a)`, `G = tensorAverage a`.

That it is a genuine `ℂ`-linear functional is assembled, not asserted:
`averagedPressureDifference` builds it from `l2PairLinear`, `l1PairLinear` and
`pressurePairLinear` by composition and addition, and `averagedPressureDifference_apply`
proves the assembled map computes the displayed formula.

`averagedPressureDifference_bound` (`:279`) then gives

```
‖F ψ‖ ≤ C · sqrt (fourierHNormSq 3 ψ),
C = M · B,   M = 3‖W₀‖₂ + ‖W₁‖₂ + Σᵢ∫|Gₖᵢ| + ΣᵢΣⱼ∫|Gᵢⱼ|,
```

with `B` from `exists_uniform_test_bound` (`PressureTestBounds.lean:253`).

**This is worth pausing on.** Unlike the constants in the estimate chain, this `C`
is not an existential. It is a formula in the norms of the averaged data. The
`∃ C` in `eq_zero_of_compact_harmonic` is discharged by this explicit witness.
Whatever `Classical.choose` does elsewhere in the repository, it does not do it here.

## Stage 6 — harmonicity on compact tests, by cancellation

`PressureRecovery.averaged_value_real_harmonic`
`NavierStokes/R3/PressureRecovery.lean:259`

Evaluate `F` at a Laplacian: `F(Δ realTest ψ)`. Two terms.

**The canonical term.** `pressurePair_laplacianCLM` (`RieszTestOperators.lean:278`)
with `partial_laplacian_realTest` (`PressureRecoveryHelpers.lean:75`) gives

```
ΣᵢΣⱼ pressurePairᵢⱼ(Gᵢⱼ, ∂ₖ(Δ test))  =  − ΣᵢΣⱼ ∫ Gᵢⱼ · ∂ᵢ∂ⱼ∂ₖψ
```

**The physical term.** Stage 2, averaged over time (`averaged_gradient_poisson`,
`:188`, in complex form `:229`), gives

```
∫ₜ a · ∫ ∂ₖ(p−q)·Δψ  =  + ΣᵢΣⱼ ∫ Gᵢⱼ · ∂ᵢ∂ⱼ∂ₖψ
```

They cancel. That is the entire harmonicity step.

**This is not the classical polynomial argument, and it is worth saying plainly
what it is instead.** The two sides are the *same* double-divergence, reached by
two routes: one by differentiating the conservative equation (stage 2), the other by
the Riesz symbol of a Laplacian. The pressure never gets isolated, so there is no
"harmonic piece" to identify and no polynomial argument to run. The cancellation is
structural: `pressurePair(g, Δφ) = −∫g·∂ᵢ∂ⱼφ`, and the Poisson identity says
`∫(p−q)Δφ` *is* that same `−∫g·∂ᵢ∂ⱼφ`.

## Stage 7 — complex tests reduce to real ones

`compact_harmonic_of_real` (`PressureRecoveryHelpers.lean:101`), via
`compact_test_decomposition` (`:89`). A compact complex test is
`re + i·im`, both compact real tests, and `F` is `ℂ`-linear. No analysis here.

## Stage 8 — from compact harmonicity to a vanishing functional

`PressureRecovery.averaged_value_zero` (`:286`) calls
`HarmonicTestFunctionals.eq_zero_of_compact_harmonic` (`HarmonicTestFunctionals.lean:100`).

Three sub-steps, in this order.

### 8a. A Hilbert-space representative

`exists_inner_representation_of_fourierHNormSq_bound` (`:29`)

The `H³` bound plus the injection `B` (`FourierSobolevWeights.lean:72`, injective at
`:84`, with `sqrt_fourierHNormSq_three_le_norm_B` at `:144`) gives

```
∃ q ∈ L²(ℝ³, ℂ),  ∀ ψ,  F ψ = ⟪q, B ψ⟫
```

from `HilbertFunctionalExtension.exists_inner_representation` (`:22`). This is a
Riesz representation after a weighted Fourier embedding. It is not a statement that
`F` is given by a function of `x`.

### 8b. The representative vanishes away from the origin

`representative_eq_zero_of_harmonic` (`:53`)

Take `ψ = 𝓕⁻¹φ`. Since `fourier_laplacianCLM_apply` (`FourierTestDerivatives.lean:60`)
gives `𝓕(Δψ) = −4π²‖ξ‖²𝓕ψ`, the harmonicity hypothesis becomes

```
∀ φ,  ∫ star(q ξ) · (1+‖ξ‖²)² · ‖ξ‖² · φ(ξ)  =  0
```

`eq_zero_of_integral_weight_normSq_test_eq_zero` (`WeakFourierUniqueness.lean:75`)
applies the fundamental lemma of the calculus of variations
(`ae_eq_zero_of_integral_contDiff_smul_eq_zero`) to conclude the integrand is zero
a.e. Then `(1+‖ξ‖²)² ≠ 0` everywhere and `‖ξ‖² ≠ 0` except at the single point
`ξ = 0`, which is Lebesgue-null. So `q = 0` in `L²`.

**The key measure-theoretic point is that volume has no atom at the origin** — not
that a compactly supported harmonic function must vanish. `F` is never assumed
compactly supported; only the tests are.

### 8c. Compact tests are dense, so compact harmonicity is enough

`eq_zero_of_compact_harmonic` first upgrades, then applies 8b:

1. `continuous_of_fourierHNormSq_bound` gives `F` continuous on Schwartz space.
2. `SchwartzCompactApproximation.continuous_zero_of_compactSupport` (`:213`) extends
   `F(Δφ) = 0` from compact `φ` to all `φ`, using density from `tendsto_approximate`
   (`:188`): truncate by a cutoff at radius `R`, and every Schwartz seminorm of the
   error is `≤ errorTailBound/R`, so the truncations converge in the Schwartz
   topology.
3. `eq_zero_of_harmonic` (`:84`) then returns `F = 0`.

The order matters and is the reverse of the natural telling: **the upgrade to all
Schwartz tests happens first; the representative is killed second.** The `H³` bound
is what supplies the continuity that makes the density step legal.

## Stage 9 — discard the time average

`PressureRecovery.time_test_gradient_difference_zero`
`NavierStokes/R3/PressureRecovery.lean:353`

Feed stage 8's `F ψ = 0` into `averaged_value_realTest` (`:173`) and exchange the
sum for the integral of the pointwise sum (`canonical_sum_timeAverage`, `:326`).
The result is, for every compact `a` and compact `ψ`,

```
∫ₜ a(t) · ( P(t) + Q(t) )  =  0,
P(t) = ∫ ∂ₖ(p−q)(t)·ψ,     Q(t) = ΣᵢΣⱼ pressurePairᵢⱼ(T(t), ∂ₖ test).
```

Note the sign convention: `F` carries `+Q`, and stage 11 concludes `P = −Q`.

## Stage 10 — pointwise, from all compact temporal tests

`gradient_recovery_complex` (`:391`)

| Need | Declaration |
|---|---|
| `P` continuous on `(0,T)` | `pressure_gradient_pairing_continuousOn`, `PressureRecoveryHelpers.lean:162` |
| `Q` continuous on `[0,T]` | `canonical_sum_continuousOn` (`:319`) ← `pressurePair_continuousOn` (`:309`) |
| all compact test integrals zero ⇒ pointwise zero | `eq_zero_on_Ioo_of_setIntegral_tests`, `TemporalTestUniqueness.lean:40` |

`P`'s continuity is itself derived: `weak_pressure_gradient_on_slab` rewritten as a
sum of three continuous velocity pairings. `Q`'s continuity needs the Riesz test to
decay at spatial infinity (`rieszTest_tendsto_zero`, `RieszLinearityDecay.lean:77`)
plus the uniform tensor bound — that is, it needs `energy_u`/`energy_v`, not just
smoothness.

The measure-theoretic step here is the same fundamental lemma as 8b, now on the
real line restricted to an open interval, with `Measure.eqOn_open_of_ae_eq`
converting an a.e. statement into equality at every point of `(0,T)`.

## Stage 11 — real form, and the explicit wrapper

`gradient_recovery` (`:407`) takes real parts. `pressure_gradient_recovery` (`:419`)
restates the theorem with the ten hypotheses written out and no structure wrapper,
so the paper-facing form is checkable without opening `Hypotheses`.

That explicit form is the one to read if you are checking the paper: it lists
`smooth_p` and `smooth_q` and nothing else about the pressure.

---

## What the expansion shows

1. **The pressure is never represented, only paired.** No stage isolates a pressure
   object: stages 1–3 touch it as a gradient pairing, stages 4, 5, 7 and 8 are pure
   linear-functional manipulation over averaged data, and stages 9–11 only carry the
   same pairing through. The claim is about a pairing against compact tests, which is
   exactly what the energy method consumes.
2. **Compactly supported tests are load-bearing in three separate places:** no
   boundary term in the integrations by parts (stage 1), vanishing endpoints in the
   temporal integration (stage 3), and the density argument that upgrades compact
   harmonicity (stage 8c). This is not a convenience hypothesis.
3. **The `H³` bound is derived, not assumed.** `averagedPressureDifference_bound`
   is a formula in the norms of the averaged data. So the "the constant is
   existential" pattern from the audit does *not* appear in this chain.
4. **The harmonic step is a cancellation, not a classical argument.** Two routes to
   the same double-divergence. There is no harmonic piece to bound and no polynomial
   to exclude. Wording in the front door that says the `H³` bound controls "that
   piece" is a summary of the bound on the functional; the piece itself never
   appears.

## What this document still does not cover

The chain is closed from the equation to the gradient pairing, and the next step is
closed in `PRESSURE_FLUX_BRIDGE.md`: the energy identity pairs the pressure with
`∇χ·w`, not with `ψ`, and that bridge is
`LocalizedDifferenceEnergy.integral_weighted_pressure` plus the three-component trick
in `PressureFluxIdentity`, which keeps recovery at undifferentiated tests.

What remains is one item, and it is not a gap in the argument:

- **Nothing recompiled.** Every claim above is a reading of the proof term, not a
  kernel check.

The four stage-1 lemmas that were cited but unopened are now read, so they no longer
appear here as caveats:

| Lemma | Where | What its proof is |
|---|---|---|
| `advection_difference` | `PeriodicUniqueness.lean:62` | pure algebra: `advection u − advection v = ∂u(w) + ∂w(v)`, via `spatialDerivative_sub` and `abel`. No divergence hypothesis. |
| `difference_equation` | `:112` | the four-term difference equation, from the line above plus `spatialLaplacian_sub`, `pressureGradient_sub` and the residual equality, again by `abel`. |
| `pressureGradient_component` | `ConservativeDifference.lean:73` | two lines: the gradient is `Σᵢ ∂ᵢp • eᵢ`, project onto `k`, and `coordinateVector` is orthonormal. |
| `tensorDiff_divergence` | `:120` | the one with content. It needs **both** velocities divergence-free: `div(u ⊗ u) = ∂u(u) + u·div u`, and the second term is what `hdivu`/`hdivv` kill. Without them the identity is false. |

The last row is worth keeping in mind when reading the paper: divergence-freeness is
not decoration in the conservative form, it is the reason the tensor divergence is the
advection difference at all.

## What would change the verdict

- A step whose conclusion does not follow from its stated hypotheses. None found.
- A hypothesis used that the paper does not grant. None found: `smooth_p`/`smooth_q`
  are weaker than anything the paper's Lemma 10.5 grants.
- A hidden use of pressure decay or normalization. None found; the strongest thing
  said about the pressure anywhere is that it is `C^∞` on the slab.
- A gap between `averaged_value_zero` and `gradient_recovery` — stage 9 to 11. Read,
  and it is two applications of the same fundamental lemma.
