# §5 at row level: one separated choice, one placed exponent

**Upstream.** `openai/NavierStokesAndEuler@f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
**Paper.** `.setup/paper/ns.txt` §5.1–§5.3
**Audit.** `ns-audit-public@92cbc06d` (E92, E97, E169, E170)
**Status.** `derived` for both rows. Nothing compiled. No defect claimed.

§5 is the recursion that builds the positive-order profiles. Its two rows are in different states:
Lemma 5.1 is partial because the paper bundles a *choice* the tree makes elsewhere; Proposition 5.3
is placed because the printed exponent is a definition and the missing constant turned out to be
the same number.

---

## 1. Lemma 5.1 — the solve is declared; the cone-margin interval is a separate choice

Paper (`ns.txt:2364–2440`): there is an interval `0 ≤ ξ ≤ a`, `ξ = √X`, from the axis into the
inner collar of Theorem 4.6(i), on which the stress cone inequalities hold with a uniform positive
margin; on it every positive order `n` has a unique solution of (5.2)–(5.6) with
`φ_n(0,η) = U_n(0,η) = Π_n(0,η) = 0`; the profiles are smooth in `X` and holomorphic in `η` near
`[-1,1]`; `a` does not depend on `n`; uniqueness holds in the holomorphic class with bounds uniform
on `0 ≤ ξ ≤ a`.

The declared fragment is `PositiveAxisExistence`:

| Paper clause | Declaration / field |
|---|---|
| solution of the positive-order system | `IsPositiveOrderSolution` (`:838–859`), fields `integral`, `equation`, `positive_order` |
| existence at one order | `exists_positive_order_solution:864` |
| smooth in `X` | `profiles_smooth` on `Ico 0 (R²) × realParameterDomain U` |
| zero axis values | `profiles_zero` — all six profiles at `X = 0` |
| axis jets / leading traces | `profiles_axis_jets`; lower orders preserved by `Function.update` |
| holomorphy in `η` | `LowerInputRegularity.holomorphic`, the `AxisFunction` class |
| uniqueness | `positive_order_solution_unique:890` in the holomorphic `SidePathSolution` class |

`exists_positive_order_solution` takes `R` before `n`, so one radius serves every order. That is the
paper's "`a` does not depend on the order" as a quantifier order.

**What is not a field, and why the row stays partial.** Three things:

1. **The cone-margin interval.** `R` is any positive radius below the input-regularity radius `T`;
   the theorem does not assert that the cone inequalities hold on `[0,R]`. That is Theorem 4.6's
   conclusion, and choosing `R` inside its collar is a composition. The paper bundles the choice
   into Lemma 5.1; the tree separates it.
2. **`∀ n > 0` in one statement.** The tree proves the solve at each `n` separately with the same
   `R`; it does not state the single quantified theorem. Packaging, not content.
3. **The printed system (5.2)–(5.6).** `positive_order` uses `PositiveOrderEquations`, and
   `positiveSolution_extends_order` transfers from `ProfileSystem`; the algebra against the printed
   equations was not checked line by line in E169, and is not checked here.

None of the three is a false inference. The row is partial in the strict sense this audit uses:
the fragment is read, the bundle is not one declaration.

**`derived`.** I read E169's statement-by-statement mapping, not the proof terms of
`exists_positive_order_solution`.

## 2. Proposition 5.3 — the exponent is the paper's, and the missing `K_m` is the same number

Paper (`ns.txt:2874`): the fixed leading profiles admit a sequence of positive-order profiles with
every finite velocity sum divergence-free and
`|F_slow(U[N])|_m ≤ C_{N,m} q^{2h(N+1) − K_m}`, with `K_m` independent of `N`.

Two declarations carry it:

- **The exponent.** `SlowExpansionResidual.slowOrder h n = 2nh`, with the docstring "The
  manuscript's slow order `λ_n = 2nh`". `slowOrder_succ` gives the increment `2h`, so truncating at
  `N` leaves the first uncancelled order at `2h(N+1)`. That is not an inference from the name:
  `recurrence_truncation_of_zero` proves that when the retained coefficient equations hold, the
  physical residual equals `pairTail N w K − w(N+1)·A_N` exactly — every retained order cancels,
  and only order `N+1` and the tail survive.
- **Divergence-freeness.** `divergence_slowVelocity_eq_zero`, stated for the ordinary
  three-dimensional divergence of the summed field; the neighbouring theorem identifies that
  divergence as the finite coefficient series, not merely as something small.

**The `K_m`.** E92 left the row partial because no single constant bounded the truncated residual's
`m`-th derivative independently of `N`. E97 closed it: the tree prints `2Nh − 2 − M` where the
paper prints `2h(N+1) − K_m`, and the two are the same number at `K_m = m + 2 + 2h`. So the loss is
exact and does not grow with the truncation; the apparent mismatch was notation, not a gap.

**`derived`.** E92 and E97's readings; the `recurrence_truncation_of_zero` proof term was not
reopened here.

---

## 3. What this shows

| Row | Audit status | After this pass |
|---|---|---|
| Lemma 5.1 | partial | confirmed: the solve, smoothness, axis values, holomorphy and uniqueness are fields; the cone-margin interval is a composition with Theorem 4.6, and the `∀n` form is packaging |
| Proposition 5.3 | placed | confirmed: `2h(N+1)` is `slowOrder`'s definition; `K_m` is `m + 2 + 2h`, so the tree's printed loss is the paper's |

No ledger edit. `ns-audit` stays frozen at `92cbc06d`.

## Limits

- **Nothing compiled.**
- **Both rows are `derived`.** E169's and E97's statement-level readings are the source; the proof
  bodies of `exists_positive_order_solution` and `recurrence_truncation_of_zero` were not followed.
- The identification `K_m = m + 2 + 2h` is E97's arithmetic, not re-derived here.
