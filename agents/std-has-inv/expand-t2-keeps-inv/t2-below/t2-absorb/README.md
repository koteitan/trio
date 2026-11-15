[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-absorb

the absorption input of `t = 2` with `bnd = x`, at the columns whose bump term goes down (`T2BelowAbsAtW`)

Status: 🚨 open

## Lemma

At a step of type `t = 2`, for `n ≥ 2` and a valuation `σ` of `N = M[n]` as in `t2-below`, with `v_N(r) = v_M(r)`, the facts at the seed `r` (`SeedFacts`) and the facts of `q` given as hypotheses. Write `W_M(i) = bumpW M ρ i` and `W_N(i) = bumpW N σ i` (the summand `ω^(1 + bump terms)` of `v(i)`).

- For every column `i < x` whose rows 1 and 2 are nonzero and with `W_N(i) < W_M(i)`: `AbsAt M N ρ σ i`, or `BadAbsShape M N ρ σ i`, or `UpgAbsShape M N ρ σ i`. `AbsAt` says: every summand `t` of `v(P_1(i))` with `ψ_0(2) ≤ t` and `W_N(i) ≤ t < W_M(i)` satisfies `t ◁ W_M(i)`.
- `NotBumpKidX M N x ρ σ`: if the absorption fails at a column `i < x` of the bad shape, then `m = P_0(i)` is not a bump child.

Lean: `T2BelowAbsAtW`, `absAt_of_not_lt`, `t2Below_of_seedE_absW` (`V3ABlwAbs.lean`); the earlier form `T2BelowAbsAt` (`V3ABlwSplit.lean`); `AbsAt`, `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape`, `AbsWNxU`, `NotBumpKidXU` (`V3AbsUpgShape.lean`), `NotBumpKidX` (`WfT2X3.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- The form `T2BelowAbsAt` (`AbsWNxU` and `NotBumpKidXU` at every column `i < x` of bump type) follows from this one (`t2BelowAbsAt_of_W`): where `W_N(i)` is not below `W_M(i)`, `AbsAt` has no summand to speak of (`absAt_of_not_lt`), and `NotBumpKidXU` follows from `NotBumpKidX` (`notBumpKidXU_of`).
- Measurement (`../probe_abs.py`, `../abs_small_cap6000.log`; the 79 sets below 100 MB, 6000 matrices sampled from each, `n = 2, 3`): 4,799,784 instances of a bump-type column `i < x`.
  - `W_N(i) = W_M(i)` in 4,328,994, `W_N(i) < W_M(i)` in 470,790, `W_N(i) > W_M(i)` in none.
  - Of the 470,790: in 470,032 no summand of `v(P_1(i))` lies in `[W_N(i), W_M(i))`, so `AbsAt` holds with nothing to check; in 110 such summands exist and all satisfy `◁` (36 in the case qn at `i = q`, 74 in the case qr at a proper row-0 ancestor of `r`); in 648 `AbsAt` fails.
  - All 648 failures are in the case qr, at a proper row-0 ancestor `i` of `r`: 647 have `BadAbsShape`, 1 has `UpgAbsShape`. `NotBumpKidXU` holds at all of them. Smallest matrices found: 36 columns (`BadAbsShape`), 42 columns (`UpgAbsShape`); they are in the log.
  - In the cases sv, qn, C1, C2 the absorption never fails (no instance among 2,463,786 columns), so there `NotBumpKidX` has no instance.
  - On the 7 larger sets (20000 matrices sampled from each, `../fields_big_cap20000.log`) the absorption does not fail at any column.
- Where `W` goes down (`../probe_abs2.py`, `../abs2_small_cap6000.log`), with the summands `t ≥ ψ_0(2)` of `v(P_1(i))`: in 356,552 instances all of them are `≥ W_M(i)`; in 113,480 some are below `W_N(i)` and none lies in `[W_N(i), W_M(i))`; in 758 one lies in `[W_N(i), W_M(i))` (36 in qn, 722 in qr).
- Not an invariant of `M`: "no summand `t ≥ ψ_0(2)` of `v(P_1(i))` is below `W_M(i)`" fails at 144,864 of the 2,399,892 bump-type columns `i < x` of the measured steps.
- The same pair of statements for `t = 0`, with `bnd = r`, is the lemma `expand-t0-keeps-inv/t0-absorb`.
- Earlier false forms (recorded in the Lean sources): `AbsWN M M[n]` (a 36-column matrix, `WfAbsWCex.not_absAt`), and `AbsWNx` without the alternative `UpgAbsShape` (a 41-column matrix, `V3T2AbsXFalse.lean`).
- No proof was attempted. What a proof has to do: describe the columns `i < x` whose bump term changes in `N` (measured positions: `q`, row-0 ancestors of `q`, and other columns), and show that no summand of `v(P_1(i))` falls into `[W_N(i), W_M(i))` except in the shapes above.
