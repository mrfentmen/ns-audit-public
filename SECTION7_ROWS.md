# §7's three partial rows: unmatched, or only unnamed?

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Audit.** `AUDIT_LOG.md` E154, E158, E162 at `ns-audit-public@92cbc06d`
**Status.** `read` for §1–§3 and for the declarations in §4; `derived` for the
correspondence in §4. Nothing compiled. No defect claimed.

E162 states the pattern behind three rows: the §7–§8 construction is written in terms of
the **fields it produces**, not the **maps it uses**. That is why Lemma 7.1, Lemma 7.4 and
Proposition 7.5 place cleanly (they produce fields) and Corollary 7.3, Proposition 7.2 and
Proposition 7.6 do not (they are maps).

The pattern is a statement about declarations. It leaves two questions that are statements
about *consumers*, and this document answers them:

1. E158 recorded Proposition 7.2's pressure clause as **"I did not check it"**, naming where
   it must be. It is checked here, and it is present.
2. E162 asserts the operators are "only ever applied implicitly, inside
   `assemble`/`actualStageEstimates`". That is an assertion about how consumers use them,
   and it is checked here.

The result changes one row's recorded reason and leaves two rows' status alone.

---

## 1. Proposition 7.2, clause (i): (7.13) is declared, twice, and it is load-bearing

The paper's clause (`.setup/paper/ns.txt:3992–4025`):

```
π_m = ( i k_m n_Φ·K t_m  −  n_Φ'·t_m  +  n_Φ·f_m ) / |n_Φ|²           (7.13)
```

`TangentProjection.pressureCoefficient` (`TangentProjection.lean:34–35`) is that formula
and nothing else:

| Paper | Tree |
|---|---|
| `n_Φ · K t_m` | `⟪n, Kt⟫_ℝ` |
| `− n_Φ' · t_m` | `− ⟪n', t⟫_ℝ` |
| `+ n_Φ · f_m` | `+ ⟪n, f⟫_ℝ` |
| `/ ‖n_Φ‖²` | `/ ⟪n, n⟫_ℝ` |

The `i k_m` prefactor is the complex layer's `Complex.I * · / frequency` at
`LinearWaveResidual.lean:316`.

**The cancellation is a theorem, not a remark.** π exists so that (7.5) holds, and
`TangentProjection.pressure_cancellation` (`:74–79`) proves exactly that:

```
projectedRhs n n' t Kt f δ  +  Kt  +  δ • t  −  pressureCoefficient n n' t Kt f • n  =  −f
```

That is (7.5) with the principal part cancelled to minus the source. `complex_pressure_sign`
(`:144`) is the `i·(i/c) = −1` bookkeeping that makes the complex form agree with it.

**Two levels.** `LinearWaveResidual.projectedPressure` (`:316`) is the complex form;
`principal_projectedPressure` (`:341`) proves that substituting it into `principal` leaves
`− n·(numerator)/‖n‖²` at every component — the normal part of the residual, cancelled by
construction, for an arbitrary amplitude and an arbitrary supplied coefficient.
`projectedPressure_force` (`:321`) is the same identity one step earlier, and
`contDiffOn_projectedPressure` (`:364`) carries the regularity the jet bounds need.

**On ℝ³, with the initial value the paper needs.** `ParticularWaveBounds.projectedPressure`
(`ParticularWaveBounds.lean:783`) is `i · pressureCoefficient / frequency` at the slot's
actual phase normal. `principal_eq_neg_source_of_projected` (`:791`) closes it: from the
projected equation for the amplitude and the shear identity for the action, the principal
part equals `−source`. Its own docstring says why that is the paper's clause — "it works
with any initial value and therefore also with the nonzero homogeneous primary seed" — which
is the sentence after (7.13): the same π serves the zero-data inverse of Proposition 7.2 and
the homogeneous pulse of Lemma 7.4.

**It is the pressure field, not a standalone lemma.** `SignedWaveUpdate.homogeneousCoefficients`
(`SignedWaveUpdate.lean:203`, pressure at `:209`) and `coefficients` (`:212`) set each wave
block's `pressure` to exactly this function, and its jets are bounded at
`PrimaryCopyBounds.projectedPressure_jets` (`:533`), `ParticularCopyBounds.forced_projectedPressure`
(`:208`) and `SignedCopyBounds.local_projectedPressure` (`:569`) — the last at class
`α + 1/2`, which is the paper's (7.15) exponent.

So the pressure half of Proposition 7.2 is declared at both the abstract and the slot level,
proved to give the cancellation the paper uses it for, lifted to an arbitrary initial value,
and consumed as the pressure of every signed wave block. **E158's clause (i) closes: checked,
present, exact.** The row is no longer partial on an unread clause.

## 2. Proposition 7.2, clause (ii): the threshold sentence, and why no theorem states it

What remains is the paper's sentence "the threshold `q*` does not depend on `M`, `α`, or the
correction stage" (`ns.txt:4013–4014`). E158's reading stands, and this pass adds the arity
evidence for it.

In Lean you state that a definition ignores three parameters by *defining it without them*.
The §8 threshold is such a definition: `qbig` has a budget and a geometric floor, no stage
argument and no derivative-order argument (E131), and `LocalScheduleWitness` carries one
`qbig` across `∀ j`. A theorem saying "this number does not depend on its absent arguments"
would have no content to prove.

So the clause is neither unread nor false. It is a sentence about **arities**, which is the
same species as Lemma 9.7's third clause (E159, `partial-inexpressible`). E158 asked for the
convention to be settled once, for both rows. That convention is now the *whole* of
Proposition 7.2's remaining gap.

## 3. Corollary 7.3: the operator is a lambda, and the uniformity is a quantifier

The paper's clause (`ns.txt:4114–4122`) is two things: an operator `f_m ↦ (t_m, π_m)` with
`t_m(0) = 0`, and a uniformity — the same `0 < q < q*` at every finite correction stage, at
every finite harmonic set, and at every derivative order.

**The operator is a one-line lambda.** `PrimaryODE.solution` (`PrimaryODE.lean:180`) takes the
source as an argument — `solution hab d j x₀ f p` — so `fun f => solution hab d j x₀ f p` *is*
`f ↦ t`, and §1's `projectedPressure` applied to that *is* `f ↦ π`. `primary` (`:404`) is the
zero-source instance at `j = 1`. What no declaration does is name the pair.

**No consumer takes the lambda.** The users are
`SignedWaveUpdate.homogeneousCoefficients` (`:203`) and `coefficients` (`:212`), together with
the jet bounds `PrimaryCopyBounds.projectedPressure_jets` (`:533`),
`ParticularCopyBounds.forced_projectedPressure` (`:208`) and
`SignedCopyBounds.local_projectedPressure` (`:569`). Every one instantiates at a concrete
source; none composes two of them, differentiates in `f`, or inverts one. E162's "only ever
applied implicitly" is therefore true *and complete*: implicit application at a fixed source
is the whole use, so the map's absence costs no consumer anything.

**The uniformity is where `j` occurs.** It occurs once: `damping j = j² · viscosity`
(`PrimaryODE.lean:76`). That enters `GrowingMode.modalOperator` (`GrowingMode.lean:22`) by
being *subtracted* from both diagonal entries, so larger `|j|` is strictly more damped, and
`solution_forward_bound` (`:494`) is stated for every `j ≠ 0` at the same `S, C, D` — and the
cone condition `2·coneConstant ≤ S` and slab condition `b − a ≤ L·S` that `primary_bounds`
(`:433`) needs contain no `j` either. "Increasing the harmonic set changes constants and polynomial degrees, not the domain"
is therefore a fact about the arity of `damping` and the quantifier of the bound. There is
nothing to prove, and — for the same reason as §2 — no theorem states it.

**Verdict.** Corollary 7.3 is unmatched as a *sentence about an operator* and matched as
*content*. The operator is constructible in one line from two declared functions, no consumer
wants it, and the uniformity is an arity fact. That is the "weaker but sufficient" species of
Proposition 7.5 (E161), not the "missing bundle" species of Appendix B.

## 4. Proposition 7.6: the identity is present, as a summand

The paper (`ns.txt:4317–4345`) defines `LΣ = √ε Σ_σ δa_σ b_σ` with
`δa_σ = (H⁻¹(Σ/ε))_σ / (2a_σ)`, proves `B(W₀, LΣ) = Σ` (7.34), and concludes "`L` is a right
inverse of `DC(W₀)`".

E162's finding stands: no declaration is `Σ ↦ LΣ`, and `signedTensorRemainder`
(`CorrectionStep.lean:2309`) *subtracts* the target rather than constructing it:

```
signedTensorRemainder primary old tangent curl
  = covarianceIncrement old (tangent + curl) − symmetricCovariance primary tangent
```

The expansion `signedTensorRemainder_exact` (`:2313`) gives

```
signedTensorRemainder primary old tangent curl
  = symmetricCovariance (old − primary) tangent
  + symmetricCovariance old curl
  + bilinearCovariance (tangent + curl) (tangent + curl)
```

The paper's bilinear form `B(W₀, LΣ)` is the **first summand**, with `tangent` in the slot
where `LΣ` sits. The paper's identity asserts that this summand *equals* `Σ`; the tree never
says so, and at `:3242–3243` it says instead that the whole remainder is the covariance difference:

```
(u.addIncrement m p (tangent + curl) q e).covariance − u.covariance − Σ
  = signedTensorRemainder primary old tangent curl
```

which is `newCov = oldCov + Σ + remainder` — the same equation, solved for the difference
instead of for the target.

**`derived`, not `read`:** I matched the first summand to `B(W₀, LΣ)` from the expansion and
the shapes, not by reading the `assemble` layer that chooses `primary`, `old`, `tangent` and
`curl`.

**What the consumer needs.** The correction argument consumes "the covariance moves by `Σ`
plus a remainder of known class": that is `:3242–3243` together with the expansion and the class of
each summand. It never needs to invert `B(W₀, ·)`. That is why the right-inverse *statement*
can be absent with no consumer noticing — and also why absence is not the same as sufficiency:
a later step that wanted surjectivity of `DC(W₀)` would need the map. No step in the tree does.

## 5. What changes, and what does not

| Row | Before this pass | After |
|---|---|---|
| Proposition 7.2 | partial: pressure clause unread **+** threshold sentence | partial: threshold sentence only |
| Corollary 7.3 | partial: no operator | partial: no operator; content matched, no consumer needs it |
| Proposition 7.6 | partial: no `Σ ↦ LΣ`, identity absent | partial: same; identity present as a summand of the remainder |

No ledger edit is made here. `ns-audit` is frozen at `92cbc06d` while three readers hold links
into it. The recommendation for when it unfreezes is in §2: settle the meta-sentence
convention for Lemma 9.7 and Proposition 7.2 together, once.

## Limits

- **Nothing compiled.** There is no Lean toolchain on this machine — no `lake`, no `elan`, and
  `.lake` holds no build artifacts — so this is a reading of statements and proof terms.
- **§4 is `derived`.** The identification of `symmetricCovariance (old − primary) tangent` with
  `B(W₀, LΣ)` was not checked against `assemble`.
- **The `assemble` layer was not read.** `CorrectionStep.lean` is 9849 lines; only the
  declarations named above were opened.
