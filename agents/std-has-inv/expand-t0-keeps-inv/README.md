[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# expand-t0-keeps-inv

the expansion of type `t = 0` keeps the invariant and lowers the value

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Let the last column be `(a,0,0)` with `a ≠ 0` (`t = 0`, `r = P_0(x)`), and `n ≥ 2`. Then `N = M[n] = M.take(r) ++ B^n` (`B` = the bad part, columns `r … x − 1`; no row ascends) has `Inv3V3`, and `eval(N) < eval(M)`.

Proved from the two inputs below, the frame lemma, and the drop lemma (through the step context `StepCtx3`).

Lean: `ExpOutV3 0` (`V3MainV3.lean`), `T0AtV3` (`V3T0CarrierV3.lean`), `t0_core` (`V3T0M.lean`), `t0_coreG` (`V3T0Bad.lean`)

## Tree

- 🚨 [t0-absorb](t0-absorb/README.md) — the absorption input of `t = 0` (`T0AbsWU`)
- 🚨 [t0-seeds](t0-seeds/README.md) — the values around `g = P_0(r)` drop by `◁` in `M[n]` (`T0SeedsN`)

Depends on (not a child): [frame-holds](../frame-holds/README.md), [drop-keeps-inv](../drop-keeps-inv/README.md)

## Points

- Only the frames around `g = P_0(r)` change their shape in `N`: `o(g)` if `r` is a counted child of `g`; `v(g)` if `r` is the bump child of `g`; `v(p)` if `g` is the bump child of `p = P_0(g)`. The other columns before `r` keep their defining equations.
- Values in `N`: the roots of the middle copies have a common value `omid = ψ_{v(r)}(Y0)`, and `o_M(r) = ψ_{v(r)}(Y0 + 1)`. Templates for the computation: `t0_core` (`V3T0M.lean`, lines 380–560), `t0_S1` (`V3T0F.lean`), `t0_S2G` (`V3T0G.lean`), `t0_S3` (`V3T0S3.lean`), `t0_vals`.
- Exceptional shape: the first copy root can fail to be a counted child of `g` only when `r − 1` upgrades to `r` and `r` is topped in `M.take x` (`counted_first0G`, `V3T0BadCnt.lean`). In that case `Y0 = 0` (`t0_y0_zero`, `V3LBT0.lean`).
- The engine runs from the conclusion of the drop lemma, not from its inputs: on the special family `Bad2` an input of the old drop residual is false while the conclusions of the drop lemma hold.
- The lower bounds for `t = 0` on the surjectivity side (`eval-surjective/fsd-lower-bound/lb-t0`) compute `o_N(g)`, `v_N(g)`, `v_N(p)` explicitly.
