# §8 at proof-term level: which clauses are proved, and which are received

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt` §8.1–§8.6
**Audit.** `ns-audit-public@92cbc06d` (E140, E141, E145, E146, E147, E151, E152, E153)
**Status.** `read` for §1, §3, §8; `derived` for §2, §4–§7. Nothing compiled. No defect claimed.

§8 is the row where the audit's phrase "the algebra is stated and the bounds are assembled" is
literally true, and this pass makes the split explicit. Every §8 proposition has the same shape:
a *definition* of a defect, an *identity* relating the defect to the actual residual, and a
*class* claim whose hypotheses are shell support and smoothness. The identity is the theorem. The
class claim is what the next lemma receives.

---

## 1. Proposition 8.1 — the mean residual is derived from averaging, not defined

Paper (`ns.txt:4536–4575`): with `u = base + mean + oscillation`, `⟨w⟩_θ = 0`, angularly invariant
`p_m`, the angular mean of the residual is `(D_r p_m − g_r, E_θ, E_z)` with the three displayed
expressions, the base flat residual retained separately.

`MeanIncrementBounds` defines the components with the paper's operators — `Operators.time` (`:75`)
is `slowTime + fastTime`, `radialDiv e` (`:83`) is `dr + e·(r⁻¹·)`, `dz` (`:71`) is `ε∂_Z`,
`viscosity c` (`:88`) is `ε(∂_r² + r⁻¹∂_r + ∂_z² − c r⁻²)` — and the residual triple at `:328–342`
(`thetaResidual`, `axialResidual`, `gr`) is the paper's display term for term, including `p` in the
axial `D_z` group.

The proposition is not that definition. `MeanResidual.reynoldsAngular_total_sub:821` proves

```
reynoldsAngular (total b m o) − baseAngular b − radialDivergence 2 Tθ = Etheta b m o Tθ
```

from smoothness, angular invariance of base and mean, and `∀ q, average (o i) q = 0`. The proof
averages the product, splits the radial divergence and the Laplacian, and closes by `ring`. The
companion `reynoldsRadial_total_sub:837` does the radial component, and `gr`'s
`−meanLaplacian + m/radius²` is the paper's `ε(∆₀ − R⁻²)β` at `ε = 1`.

**Read.** The zero-mean hypothesis is consumed exactly where the paper says it is: the angular
derivative terms average to zero. The base error is a separate field and a separate split
(`CorrectionState.meanResidual:130`, `meanResidual_eq_good_add_excluded:140`), which is the paper's
"retained as a separate additive error" made structural.

## 2. Lemma 8.2 — the primitive, (8.7), and a hypothesis that is stronger than the paper's

Paper (`ns.txt:4608–4630`): `T_e f = R^{-e} I_c(R^e f)`, `D_e = D_r + e/R`,
`D_e T_e f = f − A_e f`; support in the active shell and the `(Z,T)` projection; `M_α`; and if
`∫R^e⟨f⟩_Y dR = 0` then `⟨A_e f⟩_Y = 0` and `A_e` is flat to every order.

`SignedStressPrimitive` is the construction:

| Paper | Declaration |
|---|---|
| `I_c` | `primitive P e F` (`:150`) = `∫₀^r s^e · adjusted P e F (s,p)` |
| `T_e` | `sigma P e F` (`:168`) = `−primitive / r^e` |
| `A_e` | `bumpCorrection` (`:196`) = `momentDensity · mass e F` |
| `D_e T_e = −adjusted` at `e = 2` | `angular_divergence` (`:342`) |
| at `e = 1` | `axial_divergence` (`:357`) |
| general `e` | `weighted_sigma_hasDerivAt` (`:381`) |
| support | `sigma_supported` (`:245`) |
| class | `meanClass_sigma` (`:424`) |
| moment | `bumpCorrection_moment` (`:200`) |

The derivative in the divergence identities is derived from `primitive_hasDerivAt` and the
transport identity, not assumed.

**The one place the tree is strictly stronger.** The paper's flatness clause is conditional on
`∫R^e⟨f⟩_Y dR = 0`; the tree's `bumpCorrection` is `momentDensity · mass e F`, so under that
hypothesis it is `momentDensity · 0` — zero pointwise. `adjusted` then equals `F` and `A_e ≡ 0`,
which is the paper's *last* sentence (the `Y`-independent case) holding where the paper only claims
flatness. That is not a gap and not a defect; it is why no Diophantine multiplier is needed in this
module.

**`derived`.** I read the audit's quotation of the statements, not the proof terms; the
`e = 1`/`e = 2` split and the general-`e` derivative are three declarations where the paper has one
identity, and that is a strengthening of the interface rather than a weakening.

## 3. Proposition 8.3 — the pressure residual is an identity about `graphDr`

Paper (`ns.txt:4735–4780`): (8.13) `D_r p_m − g_r = −ρP − A₀(g_r − ρP)`, the bar derivative
`∂_R⟨p_m⟩ = ⟨g_r⟩ − ρP`, the classes `P ∈ S_α`, `p_m ∈ M_α`, and the stream reconstruction
`Ψ, Ψ*, Δβ, Δγ` with `Δγ = γ_d − A₁γ_d`.

Read at the declaration:

```
PressureStream.meanPressure_radial_residual_global:796
  graphDr (physicalSpeed d M) (0, v) (meanPressure d a b M hab v f) p − f p
    = −rho a b hab p.1 * pressureMass f p.2.1 − pressureAlias d a b M hab v f p
```

That is (8.13) with `A₀(g_r − ρP)` written as `pressureAlias`; `meanPressure_radial_residual_cutoff:809`
expands the alias as `deriv (physicalCutoff) · physicalTotal (pressureSource)`, i.e. the cutoff
remainder named as a derivative of the bump times the primitive. `meanPressure_bar_hasDerivAt:697`
is the bar derivative, derived from `meanPressure_bar_eq_integral:682` rather than assumed.

The stream half: `streamPotential` (`:438`) is `divideRadius (physicalCompact (weightedSource γd))`,
`streamBeta` (`:310`) is `−graphDz w Ψ`, `streamGamma` (`:313`) is `graphDr + divideRadius`, and
`streamGamma_eq_desired_sub_alias_global:759` is `Δγ = γ_d − alias/r` at every point including the
axis. `reconstructed_divergence_zero:740` has an explicit axis branch, so the `1/r` never meets
`r = 0`.

**Read for (i); `derived` for the class exponents (ii).** The exponent row is where the audit's
E152 finding matters: `streamGamma` and `streamPotential` are at `α`, and `streamBeta` is at `α`
*unscaled*, while the scaled direction `ε • β` gains the paper's `α + 1` in
`radial_physical_scale_gain`/`meanClass_scaledRadialUpdate`. So `Δβ ∈ M_{α+1}` is true of the
object the construction builds, because the `ε` sits inside the direction — exactly where the
paper's `Q^h = ε` puts it. Nothing gains an exponent by being differentiated.

## 4. Proposition 8.4 — both flux identities are theorems about the actual residual

Paper (`ns.txt:4795–4820`): (8.16) `∫R²⟨E_θ⟩ = ε∂_Z J_θ` and
`∫R⟨E_z⟩ = ε∂_Z(J_z + c_ρP)`, with `c_ρ = ½∫R²ρ` allowed to depend on `(Z,T)`.

The defects are definitions — `pressureDefect` (`CorrectionState.lean:229`),
`thetaDefect` (`:232`), `axialDefect` (`:236`), and `debt` (`:242`) in the paper's row order. The
identities are `StateMomentBalances.state_angular_moment` (`:772`) and `state_axial_moment` (`:980`),
stated about `u.thetaResidual c` and `u.axialResidual c`.

The proof structure is four rewrites, and they are the paper's four moves:

- endpoint terms: `positive_radialMoment` (`IntegratedMeanBalances.lean:790`) converts the integral
  over `ℝ⁺` into the moment before anything is estimated;
- divergence terms: `moment_angular_divergence` / `moment_axial_divergence` applied to the actual
  radial flux and to the residual stress tensor's divergence;
- viscous terms: `moment_angular_viscosity` / `moment_axial_viscosity`, the two integrations by
  parts, with the coefficients `2 − 1 − 1` and `−1 + 1` closed inside the proof;
- time and axial terms: `zero_mass_parameterPartial` moves the derivative onto the two zero
  moments (8.2) and kills them.

**The `c_ρ` point.** `integrated_axial_reconstructed:783` differentiates the **sum**
`axialDefect + c_ρ · P` in one `fderiv`. No declaration ever asks `pressureCoefficient` to be
differentiable by itself, which is precisely the paper's remark about the moving `q`. That is a
proof-structure match, not a coincidence: the paper states the identity for the pair because the
pair is what is differentiable, and the tree's statement is the pair.

**`derived`.** I read the hypotheses and the head of `state_axial_moment`, and the audit's
statement of the conclusion; the four rewrite lemmas were not reopened.

## 5. Corollary 8.5 — the two targets are `sigma`, and the weights are the paper's `e`

Paper (`ns.txt:4842–4861`): `H_θ = −T₂(⟨E_θ⟩ − σ_θ ε∂_Z J_θ)`,
`H_z = −T₁(⟨E_z⟩ − σ_z ε∂_Z(J_z + c_ρP))`, and `(D_r + 2/R)H_θ`, `(D_r + 1/R)H_z` equal the
right-hand sides.

`SignedStressPrimitive.angular_divergence:342` and `axial_divergence:357` are exactly those two
identities at `e = 2` and `e = 1`, with `radialDivergence e σ = σ′ + e σ/r`. `sigma_supported:245`
gives the shell and the `(Z,T)` projection together; `meanClass_sigma:424` gives `M_α`;
`adjusted_moment_zero:296` gives the moment. `bumpCorrection_moment:200` is the identity that makes
the cutoff remainder's moment equal the source's.

**`derived`.** Two shape differences are recorded in E145 and stand: the statement is
`Y`-pointwise (independence from `Y` is inherited from a `Y`-independent source, not asserted), and
the paper's `T_e` prefactor is the class index rather than a separate definition. Neither changes a
bound, and no consumer takes a `T_e` symbol.

## 6. Lemma 8.6 — the inverse, with the paper's symbol and a five-order loss

Paper (`ns.txt:4885–4935`): `N = v_t·∂_y` on `𝕋²`, `v_t = (√2−1, 1)`; the inverse is the Fourier
series with multiplier `1/(2πi v_t·k)`; uniqueness of the zero-mean solution; and (8.20)–(8.22),
including `Δv = −c_{i0}^{-1} N_{i0}^{-1} E_θ` and the cancellation `c_{i0} N_{i0} Δv = −E_θ`
modulo a flat remainder.

| Paper | Declaration |
|---|---|
| `v_t·k` | `TorusInverse.symbol:224` — `k.1 * vector.1 + k.2 * vector.2` |
| inverse | `directionalInverse`, `inverseCoeff` (`:412`) |
| uniqueness | `TemporalMeanUpdate.timeDerivative_unique:126` |
| pointwise jet | `inverse_derivativeWord_bound` (`:498`) |
| seminorm from `C^{p+4}` | `SmoothFourierData.coefficient_seminorm_bound:368` |
| `Δv` prefactor | `TemporalMeanUpdate.desiredIncrement:544`, `desiredIncrement_native_pullback:654` |
| (8.22) | `desiredIncrement_fastDerivative:590` |

**The one real shape difference in §8.** The composite needs `|w|+5` pure torus jets, not the
paper's `|w|+4`. The extra order is the tree's own summability choice: `coefficient_seminorm_bound`
spends four orders on top of the seminorm index, where the paper spends three on top of the
multiplier's one. The printed `+4` is recoverable (`weight^{-3}` closes the same sum in two
dimensions) but is not printed anywhere. Nothing downstream consumes the index — the chain needs
one fixed finite loss per order, which both forms supply.

**`derived`**, with that difference recorded rather than smoothed.

## 7. Lemma 8.7 — the five-row solve, and what "unique" means here

Paper (`ns.txt:4955–4990`): three azimuthal and two axial bump profiles in `I_m`; a unique linear
combination solving (8.25) for arbitrary targets; row-by-row normalization (8.17); increments
independent of the angular and auxiliary variables; `S_α → M_α`; `Δγ = γ_d` exact and
`Δβ ∈ M_{α+1}`; the two integral constraints preserved; and the last three rows cancelling the base
contributions.

The algebra is `FiveRowRank`: `angularPowers = ![2, −2−2λ, −2λ]` and `axialPowers = ![1, 1−2λ]`
(`:81`), `angularDebt = ![0, −P/(2C), J_z/C]` and `axialDebt = ![0, −J_θ/C]` (`:94`), the five rows
as one predicate (`FiveRows:241`), and `exists_five_row_repair:311` for existence. Uniqueness is
`LocalizedMomentRepair.matrix_det_ne_zero:91` plus `coefficients := matrix⁻¹ · debt` (`:111`) — the
inverse is *used*, not asserted. The class half is `MeanRankUpdate.rank_update_meanClass:899`, and
`five_rows_on_patch:249` takes `V = backgroundλ C R`, `G = 0` pointwise and proves the rows, which
is (8.24) as a hypothesis pair.

**`derived`.** Two shape facts: "unique" is `det ≠ 0` plus a used inverse, not a theorem named
`unique`; and the lemma is stated in two modules, algebra in `FiveRowRank`, class in
`MeanRankUpdate`. Neither is an unmatched clause.

## 8. Lemma 8.8 — `R_g` is a definition, (8.26) a derivation, (8.27) an identity

Paper (`ns.txt:5041–5099`): `R_g := g_{r,new} − g_r − (2V/R)Δv` equals (8.26); the three new
defects are (8.27); and under `v, γ ∈ M_{0.9}`, `β ∈ M_{1.9}`, `α ≥ 0.9`, the gain is
`α + 0.9 − 2κ_s`.

Read at the declarations:

- `DefectIncrementBounds.actualRadialError:349` is `gr(updated) − gr − leadingRadial`, with
  `leadingRadial` the paper's `(2V/R)Δv`.
- `actualRadialError_eq_formula:401` concludes
  `Agree U (actualRadialError …) (radialRemainder …)` — the identity, proved by `gr_change` (`:408`),
  not assumed.
- `defects_update:474` is `defects(new) = defects(old) + linearRows(h) + remainders(m,h)`, with
  `linearRows` the three rows of (8.25) and `remainders` the three right-hand sides of (8.27) —
  including the `−½ barMoment 2 (actualRadialError)` in the axial row.
- `defects_after_solved_rows:504` is one line: from `linearRows o base h = −defects o base m W`,
  conclude `defects o base (updated m h) W = remainders o base m h W`. The solved rows cancel the
  old defects, and what is left is exactly (8.27) — before any estimate.

**Read at the identity level.** The exponent is the paper's with `H` the increment's class:
`actualRadialError_mem` at `H + 9/10 − 2κ`, `remainders_mem` and `defects_after_rank_mem` at the
same index, consumed by `rankStage_defectBounds` whenever `1 + σ ≤ H + 9/10 − 2κ`. The three
hypothesis records are the paper's, one for one (`BaseBounds`, `OperatorBounds`, `CumulativeBounds`,
`IncrementBounds`).

---

## 9. What this changes

| Row | Audit status | After this pass |
|---|---|---|
| Proposition 8.1 | placed | read: the residual *definition* is the paper's display; the decomposition is proved from averaging |
| Lemma 8.2 | placed | derived: (8.7) at `e = 1, 2` and general `e`; `A_e ≡ 0` under the paper's moment hypothesis, stronger than flatness |
| Proposition 8.3 | placed | read (i), derived (ii): the pressure residual is an identity about `graphDr`; the `α+1` is in the scaled direction |
| Proposition 8.4 | placed | derived: both moments about the actual residual; `c_ρ` never differentiated alone |
| Corollary 8.5 | placed | derived: `sigma` at `e = 2, 1`; `Y`-pointwise, class index replaces `T_e` |
| Lemma 8.6 | placed | derived: symbol and inverse exact; composite loss `m+5`, not the printed `m+4` |
| Lemma 8.7 | placed | derived: five rows as one predicate; "unique" is `det ≠ 0` plus a used inverse |
| Lemma 8.8 | placed | read: (8.26) derived by `gr_change`; (8.27) is `defects_after_solved_rows`, an identity before estimates |

No ledger edit. `ns-audit` stays frozen at `92cbc06d`.

## Limits

- **Nothing compiled.**
- **§2, §4–§7 are `derived`** from the audit entries' quoted statements and the named declarations;
  proof bodies were not followed.
- **§3(ii)'s exponent transfer** (`meanClass_scaledRadialUpdate`, `radial_physical_scale_gain`) is
  E152's reading, not re-opened here.
- The `e = 1`/`e = 2` divergence identities were not re-derived; `SignedStressPrimitive`'s proof
  bodies are E145's reading.
