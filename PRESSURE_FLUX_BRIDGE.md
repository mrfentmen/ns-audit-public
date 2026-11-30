# The consumer bridge: from the recovered pairing to the flux bound

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Predecessor.** `PRESSURE_RECOVERY_EXPANDED.md` in this folder
**Status.** `read` throughout, stages 1–9. Nothing in this document is `unverified`.
Nothing compiled. One claim from an earlier version was falsified by opening the
closure and is corrected at 9c. No defect claimed.

`PRESSURE_RECOVERY_EXPANDED.md` closed the chain from the equation to
`gradient_recovery`. That theorem ends at a pairing of the *pressure difference*
against an arbitrary compact `ψ`. The energy estimate never produces such a pairing.
It produces the pressure against a **cutoff gradient**:

```
∫ (p − q)(t,x) · ∂χ_x[(u − v)(t,x)]
```

This document closes the distance between those two objects. It is shorter than the
recovery chain and it is where a gap would be easiest to hide, because the two sides
look unrelated.

## The claim, end to end

```
difference_energy_balance        pressure term in the energy identity
        ↓  integral_weighted_pressure
   the flux object, ∂χ moved onto the pressure
        ↓  pressure_flux_eq_of_gradient_identification
   flux = canonical Riesz pairing of T at test realTest(∂χ·w)
        ↓  pressure_flux_eq_canonical   (instantiates the gradient identification)
        ↓  actual_flux_eq_canonicalCutoffFlux
   flux = (canonicalCutoffFlux).re,   χ = weight R
        ↓  actual_flux_integrable_and_le_canonicalNorm
   |flux| ≤ ‖canonicalCutoffFlux‖
        ↓  norm_canonicalCutoffFlux_le  (9 components)
   ≤ 9 · max component bound
        ↓  cutoff_pressurePair_bound + exists_uniform_canonicalCutoffFlux_bound
   CP · ((B^{1/2}+1)(A/R + 1/R²) + R^{-7/4} B^{3/4})
        ↓  WholeSpaceComparisonClosure.eq_of_pressure_flux_bound
   the closure of the uniqueness argument
```

Each arrow is a named declaration. The rest of this document is what each one does.

### The same chain in the appendix's row format

`APPENDIX_ROWS.md` and `APPENDIX_FRONT_DOOR.md` list a paper result as a row: the declared
fragment, the missing bundle, the label. This chain is `read` end to end, so its table is short
and the missing column is empty; the format is shared so a reader can move between the two
documents without relearning what a row means.

| Row | Paper | Declared fragment | Missing bundle | Label |
|---|---|---|---|---|
| 1 | §10, the pressure term in the localized energy identity | `LocalizedLaplacian.lean:144` `integral_weighted_spatialLaplacian`; `integral_weighted_transport`; `LocalizedTransport.lean:83` `integral_weighted_pressure` | none — `χ` compact, `w` divergence-free | `read` |
| 3 | the identification, instantiated on the actual theorem | `PressureFluxIdentity.lean:114` `pressure_flux_eq_of_gradient_identification`; `ActualPressureFlux.lean:38` `pressure_flux_eq_canonical` | none — `smooth_p`, `smooth_q`, `div_u`, `div_v` are the theorem's own hypotheses | `read` |
| 4–5 | the actual weight `χ = weight R`, and the real flux inside a complex norm | `PressureFlux.lean:211` `actual_flux_eq_canonicalCutoffFlux`; `PressureFlux.lean:221` `actual_flux_integrable_and_le_canonicalNorm` | none — `|flux| ≤ ‖canonicalCutoffFlux‖` | `read` |
| 6 | nine components | `PressureFlux.lean:204` `norm_canonicalCutoffFlux_le` | none — `9 · max` component bound | `read` |
| 7 | the bound itself | `PressureFlux.lean:496` `cutoff_pressurePair_bound`; `PressureFlux.lean:546` `exists_uniform_canonicalCutoffFlux_bound` | none — `CP · ((B^{1/2}+1)(A/R + 1/R²) + R^{-7/4}B^{3/4})` | `read` |
| 8b | the local pairing, expanded | `PressureFlux.lean:316` `localized_pair_bound`; `LocalizedTensorBounds.lean:170` `weighted_tensorDiff_bound`; `PressureFlux.lean:289` `riesz_rTest_bound` | none — every factor has a declared bound | `read` |
| 8c | the commutator against the cutoff | `PressureFlux.lean:463` `cutoff_commutator_bound` | none — the `R^{-7/4}` rate | `read` |
| 9 | the closure consumes the bound | `WholeSpaceComparisonClosure.lean:32` `eq_of_pressure_flux_bound` | none | `read` |

The one substantive correction this document records is at 9c: an earlier claim about the sign
of a term was falsified by opening the closure, and the row that carries it is `read` in its
corrected form. The constants' kinds — explicit, `∃`-bound, `Classical.choose` — are tabulated
at 8d and are unchanged.

---

## Stage 1 — the pressure term in the localized energy identity

`LocalizedDifferenceEnergy.difference_energy_balance`
`NavierStokes/R3/LocalizedDifferenceEnergy.lean:102`

The balance is derived, not postulated. Pointwise, the difference equation gives
`∂ₜw = Δw − u·∇w − w·∇v − ∇(p − q)` with `w = u − v`. Test against `χ w` and integrate
over `ℝ³`:

```
½ · d/dt ∫χ|w|² + ∫χ|∇w|²  =  −∫χ⟨w, ∂u·w⟩
                            + ½∫|w|² Δχ
                            + ½∫|w|² ∂χ(v)
                            +  ∫ (p − q) · ∂χ(w)
```

The fourth line is the one that matters here. It carries a `+` sign and it is the
**only** appearance of the pressure in the entire energy identity. There is no
`|p|²`, no `‖p‖`, no pressure at a point: only `p − q` against `∂χ(w)`.

Three integrations by parts get there, each with a different support requirement:

| Term | Lemma | Requirement |
|---|---|---|
| `∫χ⟨w, Δw⟩` | `integral_weighted_spatialLaplacian` (`LocalizedLaplacian.lean:144`) | `χ` compact |
| `∫χ⟨w, ∂u·w⟩` | `integral_weighted_transport` | `χ` compact, `w` divergence-free |
| `∫χ⟨w, ∇(p−q)⟩` | `integral_weighted_pressure` (`LocalizedTransport.lean:83`) | `χ` compact, `w` divergence-free |

`integral_weighted_pressure` is the moment the pressure stops being differentiated:

```
∫ χ · ∂(p−q)[w]  =  − ∫ (p−q) · ∂χ[w]
```

The derivative moves from the pressure to the weight, and `χ` is compactly supported,
so the right side exists no matter how the pressure grows at infinity. `hπ` in that
lemma is `ContDiff ℝ ∞ π` and nothing else.

## Stage 2 — the three-component trick

`PressureFluxIdentity.pressure_flux_eq_of_gradient_identification`
`NavierStokes/R3/PressureFluxIdentity.lean:114`

This is the step worth understanding, because it is the reason the recovery theorem's
`ψ` can be a *plain* compact test rather than a differentiated one.

The identification you have (`gradient_recovery`) says, for each `k` and each compact
`ψ`:

```
∫ ∂ₖ(p−q)·ψ  =  − ( ΣᵢΣⱼ pressurePairᵢⱼ(T, ∂ₖ realTest ψ) ).re
```

You want the flux `∫(p−q)·∂χ(w)`. Define one test per component:

```
weightedComponent χ w k  =  χ · w_k                    (:49)
```

Then `sum_partial_weightedComponent` (`:61`) proves

```
Σₖ ∂ₖ(χ wₖ)  =  ∂χ(w)
```

from `divergence_weighted` plus divergence-freeness of `w`. So

```
∫ (p−q)·∂χ(w)  =  Σₖ ∫ (p−q)·∂ₖ(χ wₖ)
               =  Σₖ −( ΣᵢΣⱼ pressurePairᵢⱼ(T, ∂ₖ realTest(χ wₖ)) ).re
```

Now use `sum_partial_realTest_weightedComponent` (`:77`):

```
Σₖ ∂ₖ realTest(χ wₖ)  =  realTest(∂χ w)
```

— because `partialCLM_realTest` pulls the derivative inside `realTest`, and the sum of
the components is the flux function by the same divergence identity. Linearity of the
Riesz pairing (`canonicalPressureLinear`, `:94`) then assembles the sum into one
pairing at the single test `realTest(∂χ w)`.

**What this buys.** Recovery is applied three times, each at an *undifferentiated*
compact test `χ wₖ`. No derivative of `ψ` is ever required, so the recovery chain of
the previous document is used exactly as proved. The `∂ₖ` is absorbed by a divergence
identity instead of by strengthening the hypothesis.

Also here: `fluxFunction_smooth` (`:26`) and `fluxFunction_hasCompactSupport` (`:31`)
show that `∂χ(w)` is a legal test — smooth because `χ` is, compact because
`tsupport(∂χ) ⊆ tsupport(χ)`.

## Stage 3 — instantiating with the actual theorem

`ActualPressureFlux.pressure_flux_eq_canonical`
`NavierStokes/R3/ActualPressureFlux.lean:38`

The abstract `hgrad` is discharged by

```
fun k ψ hψ hcψ => gradient_recovery H ht hψ hcψ k
```

and the remaining side conditions are derived rather than assumed:

| Need | Where it comes from |
|---|---|
| `π = p − q` smooth | `H.smooth_p.sub H.smooth_q` |
| `w = (u−v)(t,·)` smooth | `H.smooth_u.sub H.smooth_v` |
| `w` divergence-free | `H.div_u`, `H.div_v`, `spatialDivergence_sub` |
| `T` integrable | `H.tensor_bound` |

The result is the flux in canonical form, with no new pressure hypothesis introduced.
That is the claim the previous document could not make on its own.

## Stage 4 — the actual weight, and the constant `8`

`ComparisonCutoffs.weight` is `cutoff R ^ 8` (`ComparisonCutoffs.lean:35`), not `cutoff R`.
The energy balance uses `weight R`, so its pressure term is against
`∂(cutoff⁸)(w) = 8·cutoff⁷·∂cutoff(w)`.

`PressureFlux.actual_flux_eq_canonicalCutoffFlux` (`:211`) puts the
flux in terms of `canonicalCutoffFlux` (`:191`), whose test is
`fluxTest R` (`:159`) — the Schwartz representative of `∂(weight R)(w)` itself.

The reduction to `cutoff`-based quantities is a separate identity:

```
fluxTest R hR w hw  =  cutoff R ^ 2 • rTest R hR w hw        (:173)
```

`rTest` (`:153`) is built from `PressureFluxTest.cutoffTest` (`:284`), so every `L⁶` and
dissipation quantity downstream — `cutoffL6 (cutoff R)`, `dissipationRoot (cutoff R)`,
both defined in `ComparisonSetup.lean:47` and `:50` — is stated for the *cutoff*, while
the test is the *weight*. The `cutoff²` factor is what reconciles them, and the
remaining `8·cutoff⁵` is absorbed into the constant.

This is a small point with a large consequence: the bound is uniform in `R` because
`cutoff ≤ 1`, so higher powers only make the weight smaller.

## Stage 5 — from a real flux to a complex norm

`PressureFlux.actual_flux_integrable_and_le_canonicalNorm` (`:221`)

```
Integrable (fun x => (p−q)(t,x) · ∂(weight R)_x[(u−v)(t,x)])  ∧
|∫ …|  ≤  ‖canonicalCutoffFlux R hR u v t hu hv‖
```

The second conjunct is `Complex.abs_re_le_norm` applied after stage 4: the flux is the
*real part* of the complex canonical flux, and `|re z| ≤ ‖z‖`.

This is the only lossy step in the bridge, and it is harmless: a factor of at most 1,
already inside the constant.

## Stage 6 — nine components

`canonicalCutoffFlux_eq_sum` (`:198`) is definitional: the canonical
flux is the sum over `i, j : Fin 3` of `pressurePairᵢⱼ(Tᵢⱼ, fluxTest R)`. So

```
norm_canonicalCutoffFlux_le  (:204)  :  ‖canonicalCutoffFlux‖ ≤ 9 · C
```

whenever every component is `≤ C`. The `9` is the tensor's `3 × 3` and nothing else.

## Stage 7 — the bound itself

`PressureFlux.exists_uniform_actual_pressure_flux_bound`
`NavierStokes/R3/PressureFlux.lean:576`

```
∃ CP ≥ 0, ∀ R ≥ 1, ∀ t ∈ (0,T),
  |∫ (p−q)(t,x) ∂(weight R)_x[(u−v)(t,x)]|
    ≤ CP · ( (B^{1/2} + 1) · (A/R + 1/R²) + R^{−7/4} · B^{3/4} )
```

where, at the given `t`,

- `A = dissipationRoot (cutoff R) (u−v) t` — the weighted dissipation, a square root,
- `B = cutoffL6 (cutoff R) (u−v) t` — the cutoff-weighted `L⁶` norm,
- and the three data norms `M₀, U₀, G₀` are fixed outside: `‖u−v‖₂`, `‖u‖₃`, `‖Tᵢⱼ‖₁`,
  each bounded uniformly in `t` on `[0,T]`.

Two structural facts about `CP`:

1. **It is uniform in `R` and in `t`.** The quantifier order is
   `∃ CP, ∀ R, ∀ t` — the same order the constant audit checks in
   `le_div_radius_of_deriv_le`. It comes from
   `exists_uniform_canonicalCutoffFlux_bound M₀ U₀ G₀`, which takes the three uniform
   norms as data and returns one constant.
2. **It is existential, not explicit.** Unlike `C` in
   `averagedPressureDifference_bound`, `CP` here is `9 · uniformCoefficient …` where
   `uniformCoefficient` (`PressureFlux.lean:380`) is itself a `max` of products of
   `M₀, U₀, G₀`. Its value does
   not matter, because only `CP/R → 0` is consumed. This is exactly the situation the
   audit's finding 1 describes, and here it is benign for the stated reason.

The two halves of the bound have different mechanisms:

| Term | Rate | Mechanism |
|---|---|---|
| `(B^{1/2}+1)(A/R + 1/R²)` | `1/R` | the Riesz test on the *commuted* side; `A` is the dissipation the energy estimate already controls |
| `R^{−7/4} B^{3/4}` | `R^{−7/4}` | the Riesz commutator against the cutoff, `cutoff_commutator_bound` |

The second term is strictly smaller than the first for `R ≥ 1`, which is why the `1/R`
rate survives.

## Stage 8 — the bound, expanded to the kernel and the constants

`cutoff_pressurePair_bound` (`:496`) splits each component into a local pairing and a
commutation error. Both are now expanded, and both constants resolve to fixed reals.

### 8a — the test `r`, and why the exponent is 8

Everything downstream is stated for one scalar test, `PressureFluxTest.lean:23`:

```
r φ w  =  8 · φ⁵ · ∂φ(w)
```

Its job is the identity at `:31`:

```
φ² · r φ w  =  ∂(φ⁸)(w)
```

That is why the energy carries `weight = cutoff⁸` and the flux identity carries
`multiplier = cutoff²`: dividing the weight's derivative by the multiplier leaves
`8cutoff⁵∂cutoff(w)`. The `8` is not a chosen constant, it is `d/dt (t⁸)`. So
`fluxTest = cutoff² • rTest` (`PressureFlux.lean:173`) is a restatement of that
identity, and the reconciliation in stage 4 is exact rather than approximate.

### 8b — the local pairing: `localized_pair_bound` (`PressureFlux.lean:316`)

Hölder at `6/5` against `6`, with the tensor split as `tensorDiff_eq` (`:97`) permits:

```
Tᵢⱼ  =  uᵢwⱼ + wᵢuⱼ − wᵢwⱼ        (w = u − v; exact algebra)
```

| Factor | Declaration | Bound | Mechanism |
|---|---|---|---|
| `‖φ²Tᵢⱼ‖_{6/5}` | `weighted_tensorDiff_bound` (`:170`) | `‖w‖₂^{3/2}B^{1/2} + 2‖w‖₂‖u‖₃` | cross + quadratic, below |
| `‖Rᵢⱼ(rTest)‖₆` | `riesz_rTest_bound` (`:289`) | `3S·D·(A/R + ‖w‖₂/R²)` | Sobolev on Riesz + cutoff derivative |

**The tensor half.** Pointwise, uniform in `i,j` (`norm_weighted_tensorDiff_le`, `:119`):

```
‖φ²Tᵢⱼ‖  ≤  2‖u‖‖w‖ + ‖φw‖²
```

- Cross term: Hölder with exponents `3, 2, 6/5` (`cross_norm_bound`, `:46`) gives
  `‖‖u‖‖w‖‖_{6/5} ≤ ‖u‖₃‖w‖₂`. Exact: `1/3 + 1/2 = 5/6`.
- Quadratic term: `φ²w²` is interpolated, not estimated directly
  (`quadratic_cutoff_bound`, `:58`). `cutoff_interpolation_twelve_fifths`
  (`WeightedInterpolation.lean:150`) gives `‖φw‖_{12/5} ≤ ‖w‖₂^{3/4}‖φ⁴w‖₆^{1/4}`;
  Hölder of `12/5` with itself squares it, and `2·(3/4, 1/4) = (3/2, 1/2)`.

Both exponents land on `cutoffL6`, which is why that quantity is defined with `φ⁴` and
not `φ`. The weighted interpolation is the only place the fourth power is needed.

**The Riesz half.** Three inequalities, no new hypothesis:

1. `lpNorm_six_rieszTest_le` (`RieszTestOperators.lean:223`):
   `‖Rᵢⱼψ‖₆ ≤ 3S‖∇ψ‖₂` with `S = eLpNormLESNormFDerivOfEqInnerConst volume 2` —
   mathlib's *explicit* Sobolev constant, not a `choose`.
2. The `3` is the coordinate sum: `‖∇(Rᵢⱼψ)‖₂ ≤ 3‖∇ψ‖₂`
   (`lpNorm_two_fderiv_rieszTest_le`, `:184`), each Riesz transform being
   `L²`-contractive.
3. `memLp_and_lpNorm_fderiv_r_two_le` (`PressureFluxTest.lean:228`), for `L = d₁/R`
   and `J = d₂/R²`:

   ```
   ‖∇(r φ w)‖₂  ≤  (24L)·A  +  (40L² + 8J)·‖w‖₂ ,      A = √∫φ⁸|∇w|²
   ```

   Expanded at `norm_fderiv_r_le_raw` (`:139`) and `norm_fderiv_r_le_amplitude`
   (`:187`), `∂r` has exactly three pieces, one per factor of `8φ⁵·(∂φ·w)`:

   | piece of `∂r` | contributes | because |
   |---|---|---|
   | `8φ⁵ ∂φ ⊗ ∂w` | `24L·φ⁴|∇w|` | `24 = 8·3`, the `3` from `‖∂w‖ ≤ 3√(gradientSq)` |
   | `8φ⁵ ∂²φ · w` | `8J‖w‖₂` | second cutoff derivative, hence `R^{−2}` |
   | `8·5φ⁴ \|∂φ\|² w` | `40L²‖w‖₂` | `40 = 8·5`, the `5` from `d(φ⁵)` |

   Substituting `L = d₁/R`, `J = d₂/R²` and collecting
   `D = max(24d₁, 40d₁² + 8d₂)` (`cutoffDerivativeConstant`, `:323`) gives exactly the
   `D/R` and `D/R²` pair in the statement. **The `R^{−2}` term is genuinely second
   order in the cutoff, not slack.**

The point worth recording: no unweighted `‖∇w‖₂` appears. `8φ⁵∂φ·∂w` is bounded by
`φ⁴|∇w|` only because `φ ≤ 1`, so the velocity's own derivative is never assumed
integrable at infinity. `WeightedSobolev`'s docstring claims this; the constant `24` is
where it is paid for, and the claim is now checkable rather than asserted.

### 8c — the commutator: `cutoff_commutator_bound` (`PressureFlux.lean:463`)

This produces the `R^{−7/4}` term. The exponent comes from the kernel, not from the
constants.

```
riesz_commutator_eq_heatKernel      (HeatKernelCommutator.lean:60)
  Rᵢⱼψh − φ²Rᵢⱼψ  =  ∫₀^∞ ∫ ∂ᵢⱼΓ_s(x−y)·(φ(y)² − φ(x)²)·ψ(y) dy ds
```

The cutoff difference is inserted **before** the time/space interchange, so the object
is absolutely convergent and no principal value is taken. Then:

1. **Pointwise majorant.** `cancelledTimeKernel_le` (`HeatKernelCancellation.lean:157`)
   needs only `∫₀^∞|∂ᵢⱼΓ_s(z)|ds ≤ C‖z‖^{−3}` plus two one-line bounds on
   `φ(y)² − φ(x)²`: `≤ 2|φ(y) − φ(x)| ≤ 2L‖x−y‖/R`, and `≤ 1`. Their minimum
   (`cutoffSquareDifference_abs_le_scaled_min`, `:74`) gives

   ```
   |kernel|  ≤  C·max(2L,1) · ‖z‖^{−3} min(‖z‖/R, 1)  =:  C·max(2L,1)·K_R(z)
   ```

   The cancellation is **bounded-difference**, not oscillatory: the sign of the kernel
   is never used, only `|∂ᵢⱼΓ_s|`.

2. **`K_R ∈ L^{4/3}`, and the exponent is forced.** Near `0`, `K_R ~ ‖z‖^{−2}/R`, which
   is integrable in three dimensions but only just. At infinity `K_R ~ ‖z‖^{−3}`, whose
   `L¹` norm diverges logarithmically. That is why `4/3` and not `1`:
   `(‖z‖^{−3})^{4/3} = ‖z‖^{−4}`, integrable. `radialCommutatorKernel_memLp`
   (`RadialKernelBounds.lean:189`) proves it by layer cake, splitting at `t = 1`
   between the `‖z‖^{−4}` and `‖z‖^{−8/3}` level sets.

3. **The scaling is exactly `R^{−3/4}`.** `K_R(z) = R^{−3}K₁(z/R)`
   (`radialCommutatorKernel_scale`, `:164`), so

   ```
   ‖K_R‖_{4/3}  =  R^{−3} · R^{3/(4/3)} · ‖K₁‖_{4/3}  =  R^{−3+9/4}‖K₁‖  =  R^{−3/4}‖K₁‖
   ```

   (`radialCommutatorKernel_lpNorm_scale`, `:233`). The `9/4` is the dilation exponent
   in dimension `3`; no constant is chosen to make it come out.

4. **Hölder `4/3` against `4`** per section, then `L¹` outside
   (`norm_paired_kernel_le_scaled`, `PairedKernelBound.lean:242`). This consumes the
   `L⁴` of `rTest`, which is why `rTest_four_bound` (`PressureFlux.lean:307`) exists:

   ```
   ‖rTest‖₄  ≤  (8d₁/R)·‖w‖₂^{1/4}·B^{3/4}
   ```

   from `8L‖φ³w‖₄` (`norm_r_le`, `PressureFluxTest.lean:61`) and
   `‖φ³w‖₄ ≤ ‖w‖₂^{1/4}‖φ⁴w‖₆^{3/4}`, interpolation with `θ = 1/4` on `L²`.

5. The two `R` powers multiply: `R^{−3/4}·R^{−1} = R^{−7/4}`
   (`rpow_three_fourths_div`, `:445`).

### 8d — the constants, and what kind they are

The audit's finding 1 says constants enter as `∃` and are never shown to be small. In
this branch that is true in a sharper form, and worth stating exactly:

| Constant | Definition | Kind |
|---|---|---|
| `S` | `eLpNormLESNormFDerivOfEqInnerConst volume 2` | mathlib's explicit Sobolev constant |
| `d₁, d₂` | derivative bounds for the *unscaled* bump | `Classical.choose`, of a proposition mentioning no data |
| `D` | `max(24d₁, 40d₁² + 8d₂)` | fixed real |
| `localPairConstant` | `3·S·D` | fixed real |
| `heatKernelTimeConstant` | `(4π)^{−3/2}(4^{5/2}Γ(5/2)/4 + 4^{3/2}Γ(3/2)/2)` | closed form in Γ-values |
| `C_H` | `heatKernelTimeConstant·(‖K₁‖_{4/3} + 1)` | explicit: one formula, one norm |
| `‖K₁‖_{4/3}` | `comparisonLpNorm (4/3) (radialCommutatorKernel 1)` | computed norm of one explicit kernel |
| `commutatorConstant` | `(C_H·max(2d₁,1))·8d₁` | fixed real |
| `CP` | `9·uniformCoefficient M₀ U₀ G₀` | `∃`, but **witnessed** by the displayed term |

No `choose`-constant in this chain depends on `R`, `t`, `u`, `v`, or the pressure. So
`CP`'s `∃` is an artefact of packaging, not of information loss: the witness is written
down. `uniformCoefficient` (`:380`) is monotone in the three data norms, which is all
`uniform_expression_bound` (`:391`) needs. That lemma is also where `(M₀ + 1)` and
`(B^{1/2} + 1)` appear, as the two slack multipliers that let `A/R + M/R²` be compared
against `A/R + 1/R²`.

### 8e — the three classical lemmas, and what they turned out to be

These were the last unread items. All three are read, and none hides a hypothesis.

**`heatKernelSecond_integral_abs_le`** (`HeatKernelTimeBound.lean`). The kernel is
decomposed exactly (`heatKernelSecond_inverseTime_decomposition`):

```
∂ᵢⱼΓ_s(z) = (4π)^{−3/2} ( zᵢzⱼ/4 · s^{−7/2}e^{−|z|²/4s}  −  δᵢⱼ/2 · s^{−5/2}e^{−|z|²/4s} )
```

and both terms integrate in `s` to the same power. The substitution `t = 1/s` makes
`∫₀^∞ s^{−(p+1)}e^{−r²/4s}ds = 4^p r^{−2p}Γ(p)`
(`integral_inverseTimeGamma_square_scale`), so `p = 5/2` contributes `r^{−5}`, which
the prefactor `r²/4` lifts to `r^{−3}`, and `p = 3/2` gives `r^{−3}` directly. Hence

```
∫₀^∞ |∂ᵢⱼΓ_s(z)| ds  ≤  heatKernelTimeConstant · ‖z‖^{−3}
```

with `heatKernelTimeConstant = (4π)^{−3/2}(4^{5/2}Γ(5/2)/4 + 4^{3/2}Γ(3/2)/2)` — a
**closed form**, not a `choose`. That is the `C` quoted by 8c's majorant, and the only
place in the branch where a transcendental enters.

**`cutoff_interpolation_four` and `cutoff_interpolation_twelve_fifths`**
(`WeightedInterpolation.lean`). Both are instances of one generic `cutoff_interpolation`
with `k ∈ {1,2,3}`; the exponent arithmetic is discharged by `norm_num`. The engine is
a pointwise factorization followed by a two-factor Hölder with real exponents:

```
‖φ^k • w‖  =  ‖w‖^{1−k/4} · ‖φ⁴ • w‖^{k/4}          (norm_weight_pow_eq)
```

`k = 3` gives `L⁴` with exponents `(1/4, 3/4)` — exactly the pair consumed in 8c. One
detail worth keeping: the hypothesis is `0 ≤ φ`, and the module docstring observes that
`φ ≤ 1` is *not* needed here. (`φ ≤ 1` is used elsewhere, at `φ⁵ ≤ φ⁴` in 8b, but not
for the interpolation.)

### 8f — where the branch now stands

Every stage above has a named declaration, an accounted-for exponent, and a constant
that is either an explicit formula or monotone in the three data norms. The pressure
enters exactly once, as an equality (stage 2), and never as a norm. On the reading
recorded here, the pressure half of Lemma 10.5 is contiguous from the difference
equation to `eq_of_pressure_flux_bound`, with `smooth_p` and `smooth_q` as the only
pressure hypotheses.

What this is not: a compilation. That limit stands as stated under "The consumer".

---

## Stage 9 — the closure, and the three signs

`WholeSpaceComparisonClosure.eq_of_pressure_flux_bound`
`NavierStokes/R3/WholeSpaceComparisonClosure.lean:32`

This is the declaration the earlier version of this document left closed. Opening it
produced one correction to this document, so it is recorded in full.

### 9a — what it reduces to

Two constants are fixed first, both from positivity lemmas and neither depending on
`R`:

```
C0 = weightLaplacianConstant · M² / 2
C1 = 4 · d₁ · M^{3/2}
```

`weightLaplacianConstant` is `3 · weightSecondDerivativeConstant`
(`LocalizedFluxEstimates.lean:237`, `:184`), and the second factor is a `choose` over a
bound on the second derivative of the *unscaled* weight — the same kind of constant as
`d₁, d₂` in 8d, and likewise independent of the data. So the closure introduces no new
`choose` that depends on anything.

`ComparisonRateBound.exists_uniform_rate_bound` (`:127`) then returns `D ≥ 0` such that,
for every `R ≥ 1` and every `G`,

```
½E' + A² ≤ G·E + C0/R² + C1/R·B^{3/2} + CP·envelope(R,A,B)
    ⟹    E' ≤ 2G·E + D/R
```

with `E`, `E'` the weighted energy and its rate, and `A²` the weighted dissipation. The
implication is the Young absorption, and its parameter is **fixed at `δ = 1/2`** — the
literal `by norm_num : (0:ℝ) < 1/2` in the call to `exists_uniform_flux_absorption`
(`:31`). It needs no small parameter, because `A²` sits on the left and only `A/R`
(order one in `A`) appears on the right; the closing `nlinarith only [henergy, hbound,
hC0radius, sq_nonneg A]` spends the surplus `A² ≥ 0`. The other step is `C0/R² ≤ C0/R`
for `R ≥ 1`. So no hypothesis here asks for a coefficient to be small — the constant
audit's conclusion, with the mechanism now visible rather than asserted.

`WholeSpaceEnergyLimit.eq_zero_of_weighted_rate_bound` (`:70`) consumes that with
`K = 2G` and `C = D`, and closes through `eq_zero_of_radius_bound` (`:53`): the weighted
integrals tend to `l2Sq w` as `R → ∞` by dominated convergence, while `D/R → 0`, so
`l2Sq w = 0`; a continuous square-integrable field with zero `L²` mass is zero
everywhere.

### 9b — the four terms, and their constants

The rate obligation is discharged by rewriting the balance into it
(`rw [hAsq, hbalance]`) and bounding the four right-hand terms of
`difference_energy_balance` (`LocalizedDifferenceEnergy.lean:102`):

| term of the balance | bound used | constant |
|---|---|---|
| `−∫χ⟨w, ∂u·w⟩` | `neg_coupling_le_weightedEnergy` (`LocalizedFluxEstimates.lean:37`) | `G·E` |
| `½∫‖w‖²Δχ` | `weight_laplacian_flux_bound` (`:258`) | `C0/R²` |
| `½∫‖w‖²∂χ(v)` | `transport_flux_bound` (`:90`) | `C1/R·B^{3/2}` |
| `∫(p−q)∂χ(w)` | stage 7, `PressureFlux.lean:576` | `CP·envelope` |

The third row is where the constants meet: `transport_flux_bound` produces
`8d₁M^{3/2}/R·B^{3/2}`, and `8d₁M^{3/2} = 2C1`, so the `½` brings it to exactly `C1`.
Nothing is chosen there either.

`hAsq` deserves a line. `dissipationRoot (cutoff R) w t` is *defined* as
`√(weightedDissipation (fun x => φ x ^ 8) w t)` (`ComparisonSetup.lean:47`), and
`weight R` is `cutoff R ^ 8`, so the squared root is `weightedDissipation (weight R) w t`
by definition. Hence `hAsq` is `Real.sq_sqrt` of a nonneg quantity, not a new identity:
the `A/R` of stage 7 and the `A²` of the balance are literally the same number.

### 9c — the three signs, and one correction

**The pressure sign costs nothing.** The balance carries `+∫(p−q)∂χ(w)`. The closure
does not negate it. It applies `le_abs_self` — `x ≤ |x|` — and then the stage-7
hypothesis, which is stated for `|∫…|`. That is why `hpressure` carries no minus on
either side: the sign of the pressure coupling is never used, so it cannot be wrong.

**The transport sign is killed by `norm_neg`.** `∂χ(u−v) = ∂χ(u) − ∂χ(v)`, and
`hvanish` says `∂χ(u) = 0`, so `∂χ(v) = −∂χ(w)` — the `hswitch` inside
`transport_flux_bound`, which closes with `neg_neg`. The resulting minus meets
`norm_neg` in the pointwise majorant and disappears. Along the way
`∂(cutoff⁸) = 8·cutoff⁷·∂cutoff` and `cutoff ≤ 1` give `cutoff⁷ ≤ cutoff⁶`, which is
where the `φ⁶‖w‖³` integrand and the `B^{3/2}` come from.

`hvanish` is not a hypothesis about the competitor. It comes from
`CompactComparisonBounds.exists_radius_weight_derivative_zero hK hsupp`: `u` is
supported in the compact `K`, while `cutoff R` is identically one on the ball of radius
`R`, so once `R` exceeds the diameter of `K` the weight is locally constant on the
support of `u` and its derivative kills `u`. The `R₀` in the statement is exactly that
threshold. This is the one hypothesis in the closure that a reader should test first,
and it is a property of the reference flow rather than of `v`.

**Correction: `neg_div` is inert.** The earlier version of this document said the
consumer "moves the flux to the other side as `−flux`" and that
`simpa only [pressureEnvelope, neg_div]` is what makes the two agree. That is wrong on
both counts. `neg_div` is mathlib's `-a / b = -(a / b)` — there is no project-local
`neg_div` in the tree. After `pressureEnvelope` unfolds, the goal is

```
(B^{1/2} + 1)·(A/R + 1/R²) + R^{−7/4}·B^{3/4}
```

whose only divisions have nonnegative numerators, so the lemma matches nothing and the
rewrite is a no-op; it is a leftover. The sign agreement was never a rewrite at all —
it is `le_abs_self` inside the closure. This is the one claim in this folder that
opening a body falsified, and it is recorded rather than quietly deleted.

---

## The consumer

`WholeSpaceUniqueness.classical_uniqueness_on_Icc`
`NavierStokes/R3/WholeSpaceUniqueness.lean:60`

The consumer does four things:

1. Builds `PressureRecovery.Hypotheses` from the comparison hypotheses. Note that
   `energy_u` is **derived** from compact support
   (`uniformFiniteEnergy_of_compact_slab`), not assumed.
2. Extracts the three uniform norms: `M` from the finite energy of the difference, `U`
   from the compact support of `u`, `G₀` from the tensor bound. Each is an `∃`
   elimination over a hypothesis the paper already grants.
3. Calls stage 7 for `CP`.
4. Hands `CP` and the bound to `eq_of_pressure_flux_bound`, which is stage 9.

`R₀` is produced here as well, by
`CompactComparisonBounds.exists_radius_weight_derivative_zero hK hsupp`. That is where
the bounded-support hypothesis on the reference velocity is finally spent: it is what
makes `hvanish` true for large `R`, and `hvanish` is what removes `∂χ(u)` from the
transport term (9c).

One thing this section previously got wrong, corrected at 9c: the `simpa only
[pressureEnvelope, neg_div]` at `:68` does not reconcile a sign.

## What the bridge shows

1. **The bridge is four lemmas, not a re-derivation.** Recovery → component tests →
   divergence identity → sum. No new analysis enters after the recovery theorem.
2. **Recovery is used only at undifferentiated tests.** The derivative in the flux is
   absorbed by `Σₖ ∂ₖ(χ wₖ) = ∂χ(w)`, so the previous document's theorem applies
   verbatim. This is the design decision that makes the whole branch work.
3. **The pressure hypothesis does not grow.** `HP` needs `smooth_p`/`smooth_q`; the
   flux identity needs `ContDiff ℝ ∞ π`; the bound needs the three *velocity and
   tensor* norms. At no point does a pressure norm appear.
4. **`CP` has the right quantifier order and the wrong kind of value** — uniform in
   `R` and `t`, but existential. Both facts are used: uniformity for the limit, and the
   fact that only `CP/R → 0` matters for the conclusion.

## What would change the verdict

- A use of pressure decay, integrability or normalization between stages 1 and 7.
  None found.
- A non-uniform constant — `CP` depending on `R` or `t`. Not found: the quantifier
  order at `:576` is `∃ CP, ∀ R, 1 ≤ R → ∀ t ∈ Ioo 0 T`.
- A sign mismatch between the balance and the closure. Now checked inside the closure:
  the pressure coupling is used with a `+` sign and bounded by `le_abs_self`, and the
  transport sign is consumed by `norm_neg`. The earlier reading of `neg_div` was wrong
  and is corrected at 9c.
- A defect in one of stages 1–8. All eight are now read: the exponents and constants
  are accounted for in 8b–8d, and no step assumes a pressure norm.

## Next

Nothing in this document is unread. Two things remain:

1. **A compilation.** Nothing here was kernel-checked. This is a reading of statements
   and proof terms as text, and a build is the only thing that turns it into a claim
   about correctness.
2. **A reader.** Three outside readers stopped at pressure recovery; that gate is now
   expanded twice over. The next useful input is someone disagreeing with a row.
