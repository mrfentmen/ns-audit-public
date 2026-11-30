# §6 at proof-term level: one structure, one missing predicate, one count that is stronger and different

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt` §6.1–§6.4
**Audit.** `ns-audit-public@92cbc06d` (E129, E148, E163, E164, E166, E168)
**Status.** `read` for §1 and §4; `derived` for §2–§3. Nothing compiled. No defect claimed.

§6 has the audit's one recorded **correction** — E163's closed-support step, retracted in E166 and
replaced in E168 — and it is the section where "placed" needed a second look at what the paper
actually infers. At proof-term level the section splits cleanly: Lemma 6.1 is a structure whose
fields are the paper's clauses; Lemma 6.2 is three theorems and one missing *predicate*; Lemma 6.3
is a count that is stronger than the paper's in one direction and not the same statement; and
Proposition 6.6's six clauses are five declarations and one hypothesis form.

---

## 1. Lemma 6.1 — the slot system is an inhabited structure, and the bridge is `cross_product_zero`

Paper (`ns.txt:3392–3430`): there are centers `c_γ` and one radius `r₀ > 0`, chosen once for every
label and band, such that the enlarged rectangles of (6.10) are injectively parametrized on their
band torus, and two labels whose slow supports meet have disjoint lifted enlarged rectangles:

```
γ ≠ γ′,  K_γ ∩ K_γ′ ≠ ∅  ⟹  R^abs,+_γ ∩ R^abs,+_γ′ = ∅.        (6.13)
```

`PartitionedCovariance.SlotSystem` is that object:

```
structure SlotSystem (D h : ℝ) (vr vt : Plane) where
  radius     : ℝ
  radius_pos : 0 < radius
  injective  : ∀ L, InjOn quotientPoint (slotSet h radius vr vt L)
  disjoint   : ∀ L M, SlotColoring.Adj D L M → Disjoint (liftedSupport … L) (liftedSupport … M)
```

and `exists_slotSystem:233` inhabits it for every `D`, `h ≥ 0`. The quantifier order is the
paper's: `radius` is a *field*, fixed before `∀ L`, so "one radius for every label and band" is a
typing fact rather than a claim. The `2r₀` enlargement is inside `slotSet`
(`SlotGeometry.lean:387`).

Where the pieces come from:

| Paper step | Tree |
|---|---|
| bounded interaction degree | `SlotColoring.neighbors_card_le`, `degreeBound D = 18·(2·indexRadius D + 1)³` (`:276–305`) |
| finitely many colours | `Palette = Fin 9 × ((Fin 3 → Fin 5) × Bool)`, `palette_card = 2250` (`:158–165`), `colorData_proper` (`:167`) |
| one radius before the level quantifier | `SlotGeometry.exists_oriented_slots:410` — `∃ r > 0, ∀ level n, …` |
| the level-gap bound (6.14) | `SlotColoring.nativeIndex_gap:400`, `nativeGap h` from `nativeGapBudget` (`:337`) |

**The corrected bridge.** E163 first argued: a point of `K_γ ∩ K_γ′` makes both masks nonzero.
That is invalid — a smooth cutoff vanishes at the boundary of its own support, and
`masks_force_adjacency:297` *requires* the nonzero hypotheses. E166 replaced it with a
tsupport-containment route (`physicalSlowMask_tsupport_subset_physicalBox`, closed
`lineMask_tsupport`), and E168 then found that no such route is needed: the paper never starts
from a point of the closed supports. It starts from a **nonzero product** of fields supported in
`K_γ × R^abs_γ`. `SlotSystem.cross_product_zero:323` is that argument — case on each mask being
zero, and if neither is, `Adj` holds, the lifted supports are disjoint, and a point in both
covered supports is a contradiction.

So the paper's `K_γ ∩ K_γ′ ≠ ∅` hypothesis is consumed in its contrapositive form, starting from
the product, which is the only form the product-zero use needs. The one modelling identification
is the paper's `F_γ` versus the tree's `covered` field. **Read**, and no longer provisional.

## 2. Lemma 6.2 — three clauses declared, the fourth a predicate the tree does not have

Paper (`ns.txt:3450–3520`), four clauses: (1) `H ↦ Y_i` has uniformly bounded derivative factors;
(2) `R^H_γ` is `14^{Δ_ℓ}` disjoint lifts of `R_γ`; (3) Haar averages agree on the absolute, common
and band tori for pullbacks; (4) radial integration at fixed `(z,t)`, torus translation, averaging
and directional Fourier inversion on zero-mean functions preserve common-torus descent without
introducing a new dyadic band.

| Clause | Declarations | Status |
|---|---|---|
| 1 | `ActualSignedGeometry.slowChangeCost`, `norm_slowChange_le` (`:516`); `CommonCoverClass.argumentCost` (`:171`), `bandGeometry_argumentCost_le` (`:354`); `slotGeometry_common_cost` (`:437`) | exact, constants printed |
| 2 | `TorusAverages.covering` (`:39`), `TorusCoverDegree.card_liftedRectangles:296` (`= 14 ^ gap`), `pairwise_disjoint_sheetRectangles:247`, `preimage_nativeRectangle_sheets:221` | exact, and for any gap |
| 3 | `TorusAverages.squareAverage_covering_iterate:108`, `_smooth:123`, `squareAverage_torusLift:103` | one identity at arbitrary `n`, which covers all three tori |
| 4 | translation: `periodize_periodic:317`; averaging: `centered_zeroMean`; inversion: `inverse_solves_smooth_periodic`, `directionalInverse_periodic`, `inverse_zeroMean`; radial integration: **no preservation statement** | three of four operations declared; the property has no name |

The missing half is not an operation, it is a *predicate*. "Common-torus descent" is what the
sentence asserts is preserved, and the tree has no `CommonTorusDescent`; the radial integrals it
uses do fix `(z,t)` and do leave the band index untouched, but that is a fact about their
arguments, not a theorem. The nearest statement is a docstring (`commonSolve_contDiffOn_within`:
"The source need only descend to the common torus; no band descent is added"), and a docstring is
not a declaration. That is E164's finding, and it is the same species as E162: the construction is
written in terms of the fields it produces, not the property it preserves.

**`derived`.** I read the audit's quotation of the four clauses and the named declarations; the
absence of `CommonTorusDescent` is E164's search, not re-run here.

## 3. Lemma 6.3 — a fixed 2250 where the paper writes `C·S_ref³`

Paper (`ns.txt:3507`): there is a constant `C`, independent of band and point, bounding the number
of labels met by the integral, with the proof's bound `O(S_ref³)`, `S_ref = ℓ²_ref`.

The tree's counting layer is `LabelSumBounds`:

- `window_card_le:319` — the active window has at most a fixed number of labels;
- `jet_zero_off_window:329` — a jet vanishes off the window;
- `finite_sum_jet_bound:337` — bounds the sum by the overlap count times the constant, with the
  file's own comment "Only its at-most-2250 locally supported derivatives contribute at `x`".

So the tree's bound is **2250**, independent of band and point, where the paper's is `C·S_ref³`
with `S_ref = ℓ²` growing with the dyadic level. The two are both band-independent in the sense the
sums need, and the tree's is stronger as a number; they are not the same statement, and neither is
derived from the other in either direction. That is why the row is `partial-unread` rather than
placed: the paper's *displayed* bound is not the tree's, and no declaration states the cubic form.

**`derived`.** The row's content is E129's reading, confirmed against the restored count in E165;
the `finite_sum_jet_bound` proof term was not opened.

## 4. Proposition 6.6 — six clauses, five declarations and one hypothesis form

Paper (`ns.txt:3640–3710`): closure of every §6.4 class under finite sums at a fixed exponent, and
five further items — products (6.30), same-label wave products (6.31), distinct labels, the
operator table (6.32), and finiteness of band-independent harmonic sets.

| Clause | Tree | How |
|---|---|---|
| finite sums | `window_sum_memClass:369`, `UniformClass.sum:417` | direct |
| `M·M`, `M·W` | `MeanClass.bilinear:429`, `bilinear_wave:449`, `mean_wave_cmul` | direct |
| `W·W` at `α+β` | `wave_cmul_wave:99`, `uniform_angularProduct:410` for the zero harmonic | class level |
| distinct labels vanish | `jet_zero_off_window:329`, `window_card_le:319`, `labelCarrier_disjoint:342` | operational form |
| operator table | `UnweightedClass s (−κ) Vr` (the `D_r` row), `UnweightedClass s 1 Vz` (the `D_z` row), the `ε·` class in `PrimaryMaterialDefect:198` (the `−ε∂_T` row), `meanClass_chartPrefactor_all:335` for `c_{i0}⁻¹` | four rows as the classes consumers demand |
| finiteness | `Finset` support fields, `BandLimited`, `window_card_le` | direct |

Two of E129's three negatives are now resolved as shape, not absence:

- **The pre-cutoff rectangle.** `LocalCoefficientBounds s A α f` (`MeanLocalCoefficient.lean:14`) is
  a record whose content is: `f` is smooth on `s.domain` and every jet is bounded **only on `A n`**,
  uniformly in band and point. `coefficient_mul:41` takes that and `MeanClass s β g` with
  `tsupport (g n) ∩ s.domain ⊆ A n`, and concludes `MeanClass s (α+β) (f*g)`. So the labelled
  rectangle is a parameter of hypothesis and conclusion — the theorem's shape *is* "the algebra is
  used only on its rectangle". E148's reclassification is right, and E129's reading was defensible;
  the difference is whether an ambient hypothesis counts, and this audit says it does.
- **The `N_abs` row.** The tree states the class preservation for the prefactor it applies,
  `c_{i0}⁻¹ = Q^{-1-h}·Tg^{-i0}`: `chartPrefactor_eq:286`, `meanClass_chartPrefactor_all:335`,
  with an explicit constant `Tg + Σ_{i<4} chartPrefactor h i`. The forward operator is
  `fastAtIndex:658` and its cancellation is `temporalAtIndex_fast_cancellation:676`. The paper's
  forward-only `C_α → C_α` entry is therefore present in the inverse direction — the direction the
  construction uses.

**Read** at clause granularity. The row is placed, and the only thing not present as a single
declaration is the five-row *table*; every row is a class at the consumer.

---

## 5. What this changes

| Row | Audit status | After this pass |
|---|---|---|
| Lemma 6.1 | placed (after E168) | read: `SlotSystem` is the paper's object, radius a field; the bridge is `cross_product_zero`, starting from a nonzero product |
| Lemma 6.2 | partial | confirmed partial: three clauses exact, the fourth needs a `CommonTorusDescent` predicate the tree never forms |
| Lemma 6.3 | partial-unread | derived: tree's 2250 is stronger than the paper's `C·S_ref³` and not the same statement |
| Proposition 6.6 | placed | read: five clause groups as declarations; the rectangle is a hypothesis form, the `N_abs` row is the inverse direction |

No ledger edit. `ns-audit` stays frozen at `92cbc06d`.

## Limits

- **Nothing compiled.**
- **§2–§3 are `derived`** from E164 and E129/E165; the proof bodies of the counting lemmas and the
  covering-degree theorem were not opened in this pass.
- **Lemma 6.1's order-2250 palette** is E163's reading; the `palette_card` statement was not
  recomputed.
- The `LocalCoefficientBounds` reclassification is a judgement recorded on the record, not a
  change to the ledger.
