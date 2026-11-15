[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-closure-frames

with a bad call at the seed level: the three conditions at the frames of the closure of the bad calls in `M[n]` (`rest`, `ResT1Bv`)

Status: 🚨 open

## Lemma

At a step of type `t = 1` with `P_0(x) ≠ r`, assume that some column is a bad call at the seed level `ζ_0`. Let `n ≥ 2`, `B` the set of bad calls at `ζ_{n-2}`, `ρP` a valuation of `M[n-1]` with `Good3` and `o_P(r) = ζ_{n-2}`, and `σ` a valuation of `N = M[n]` that agrees with the glue (`glueZ`: the values of `M` off `D`, `fsD(·, ζ_{n-2})` on `D`, the copy of `ρP` from `x` on) at every call outside the closure of `B`. Then:

1. (`hVSN`) for `i < x` with `o(i)` in the closure, `CL_N(i) = Lc ++ [c]` and `v_N(c) ≠ v_M(c)`: every component of `v_N(c)` at the level `v_M(i)` is `≤ Ω_{v_N(c)}` or `≤ spArg(v_M(i), 0, Σ o_M(Lc))`;
2. (`hHard`) for such `i`, `c` with `o_M(c) = ψ_s(y)`, `o_N(c) = ψ_s(y′)`, `v_M(i) < s`, a trigger at `c` in `N` and in `M`, and the high part of `y′` below the high part of `y`: every component of `y′` at the level `v_M(i)` is `≤ H s y′`;
3. (`hAbsW`) for `i < x` with `v(i)` in the closure, `i` not bad, rows 1 and 2 of `i` nonzero: a summand `q ≥ ω^2` of `V_i` with `q < W_i` in `M` and `¬ q < W_i` in `N` satisfies `q ◁ W_i` (the `W_i` of `M`).

Lean: the field `rest` of `QnBadRes7` (`V3AT1QnVlt.lean`) and of `QnBadRes` (`V3AT1QnKids.lean`), which is the field `rest` of `QnInputsV3`; `ResT1Bv` (`WfQnA15.lean`); `rest_clean`

## Tree

No children. This lemma is a leaf.

## Points

- Used by `WfQnA15.resT1B_of` → `WfQnA8.ResT1B` → the engine on the closure `WfQnA3.engine_t1B`.
- Vacuous at a level `n` without bad calls: the closure is empty. Without bad calls at the seed it is proved (`rest_clean`, with `bad_seed`). Bad calls were found only in `graftQ1`, `graftQ2`, `graftQ3`.
- Measured (the 86-set audit, see the parent README): condition 1: 304,711 instances, condition 2: 676,252 instances, 0 failures. Condition 3: 0 instances, its antecedent (`q < W_i` in `M` and `¬ q < W_i` in `N`) never holds; so the weaker statement "`q < W_i` in `M` implies `q < W_i` in `N` for `q ≥ ω^2`" has 0 failures on the same data.
- Not examined further in this run. No proof was attempted.
