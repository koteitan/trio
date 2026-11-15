[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2

the lower bound for `t = 2` at the last root (`HCntRoot2`)

Status: ⬜ open

## Lemma

Let `A` be standard (`≠ SRO`, `≠ []`) with last column `x` of type 2, `eval(A)` a value whose rightmost path ends at a successor argument, `n = k + 2`, `N = A[n]`. Let `Rt` be the last root: a row-0 ancestor of `x` with column `(0,0,0)` such that no later column has row 0 equal to 0. Then

`fsD(o_A(Rt), k) ≤ o_N(Rt)`.

Lean: `WfCofC3.HCntRoot2` (`WfCofC3.lean`); design note `HCntV2` in the same file

## Tree

- ⬜ [engine-on-call-set](engine-on-call-set/README.md) — the engine for an arbitrary set of calls, not tied to `DepX` and `glueQ`
- ⬜ [lb-t2-cnt](lb-t2-cnt/README.md) — `HCntRoot2` when `x` is a counted child of `q = P_0(x)`
- ⬜ [lb-t2-bump](lb-t2-bump/README.md) — `HCntRoot2` when `x` is the bump child of `q = P_0(x)`
- ⬜ [lb-t2-upg](lb-t2-upg/README.md) — `HCntRoot2` when `x − 1` upgrades to `x`

## Points

- This is the only open hypothesis of the surjectivity side besides the order residuals.
- Measured (`tmp/claude/t2base.py`, `t2chain.py`; 4 sets, at most 6,000 matrices each, `n = 2, 3`): `x` falls into three classes — **cnt** (4,311): `x` is a counted child of `q = P_0(x)`; **bump** (1,217): `x` is the bump child of `q`; **upg** (263): `x − 1` upgrades to `x`. The children `lb-t2-cnt`, `lb-t2-bump`, `lb-t2-upg` are these classes.
- In every class: above the first calls whose frame changes (the bases), the dependent calls form one chain with unchanged frames; calls off the chain keep their values; the lower and upper bounds hold at the bases with 0 exceptions.
- The lower bound does not hold at `x` itself. Example `(0,0,0)(1,1,1)`: `o_A(x) = Ω_ω`, `o_N(x) = ψ_1(Ω_n)`. Only after the trigger at the frame of `q` extracts `Ω_n` is the value at least `fsD`. So the base is at `q` (or at `x − 1` for upg), not at `x`.
- In `N` the column `x` changes from `(a,b,1)` to `(a,b,0)`. So the change enters not only through `o(x)`: also through `v(x)` (read by `x − 1` when it upgrades to `x`) and through `x` being a bump child of `q`. `tmp/claude/depbranch.py` found 6,895 value changes outside `DepX` for `t = 2`.
- The successor point is inside `v`: for cnt and upg it is the `ω` of `v(x) = v(P_1(x)) + ω`; for bump it is the `+ 1` inside the bump term `ω^(… + 1)` of `v(q)`.
- The upper bounds at the bases have to come from the `t = 2` order residuals (the seed relations). Which fields give them has not been identified.
- Material: the theory of the copies for `t = 2` (`V3ExpT2*.lean`, `CopyFacts`, `shf`); the design `HCntV2` (the `ω`-bump of `v` along the row-1 path; named and measured, not used).
- Order of work that worked for `t = 0`: measure the explicit forms at the bases → brute-force a candidate term lemma → Lean for the term lemma → matrix side → engine.
