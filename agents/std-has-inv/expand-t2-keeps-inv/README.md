[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# expand-t2-keeps-inv

the expansion of type `t = 2` keeps the invariant and lowers the value

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Let the last column be `(a,b,1)` (`t = 2`, `r = P_2(x)`), and `n ≥ 2`. Then `N = M[n]` (rows 0 and 1 of the copies ascend by `e0(x) − e0(r)` and `e1(x) − e1(r)`) has `Inv3V3`, and `eval(N) < eval(M)`.

Proved from 11 residuals, each stated at a step of type `t = 2` (`T2AtV3`), the frame lemma, and the drop lemma (through the step context `StepCtx3`). The 11 residuals are grouped into the children below.

Lean: `ExpOutV3 2` (`V3MainV3.lean`), `T2AtV3` (`V3TranslationInputsV3.lean`), `CopyFacts` (`V3ExpT2CF.lean`)

## Tree

- ⬜ [t2-below](t2-below/README.md) — the seed columns of `M[n]` before `x` (`T2BelowAtV3U2`)
- 🟡 [t2-seed-frames](t2-seed-frames/README.md) — the frames of the seed column in every `M[n]` (`SeedVFResV3R21`)
- ⬜ [c2-kids](c2-kids/README.md) — case C2: the values of the counted children of `r` in `M[n]` (`C2Kids6`)
- ⬜ [c2-root-rel](c2-root-rel/README.md) — case C2: the argument of `o(r)` built from all counted children does not grow (`T2C2RootRel4`)
- ⬜ [sibling-v-le](sibling-v-le/README.md) — for adjacent same-column siblings `u < w`, `v(w) ≤ v(u)` (`HSibColV3`)
- 🟡 [t2-copy-frames](t2-copy-frames/README.md) — the frames of the copies in `M[n]` satisfy the component conditions

Depends on (not a child): [frame-holds](../frame-holds/README.md), [drop-keeps-inv](../drop-keeps-inv/README.md)

## Points

- Cases of the seed, by `q = P_0(x)` and the counted children `CL M r` of `r`: **qr** — `q = r` and no column upgrades to `x` (`CL M r = Lc ++ [x]`); **sv** — `q = r` and `x − 1` upgrades to `x`; **qn** — `q ≠ r` and `q` is the last counted child of `r` (`CL M r = Lc ++ [q]`); **C** — `q ≠ r` and `q` is not the last counted child of `r`. **C2** is the case C with `upg M (x − 1) = some k`. The seed column `p` is `r` if `q = r`, and `P_0(q)` otherwise (`T2Seed`).
- Values of the copies: a guarded copy column has `v_N(i + L) = shf V V′ (v_P(i))` where `P = M[n − 1]`, `V = v_P(r)`, `V′ = v_N(r + L)`; an unguarded copy column keeps its value (`CopyFacts`). `sh V V′` and `shf V V′` are the shift of terms (written `σ` in older notes).
- Proved parts of the seed: the strict increase in the case sv (`t2SVStrict_holds`) and in the case C1 (`c1_strict_holds`), by an induction along the set of changed calls `ChgX` (`flow_sib2`, `flow_top2`, `chg_struct`, `no_anc_upg`); `decP` when `c0` is topped; the shape lemma `decPColEq_holds` (adjacent siblings have the same column).
- False forms found here: `FDsh` (pure term statement; `FDCut.not_FDsh`), `ClSh`, `RwClosed` (the weaker `RwClosedL` is enough), `T2SeedCNext`, the strong `T2UpgAbs`, the first field of the old `T2SeedQNDom`, `T2SeedCDom1`, `T2VAncStep` and `HVAncStd` (false on grafted shapes).
- Before carrying a residual through the induction, look at where it is used: one residual (`HRwClL`) disappeared by replacing its two consumers instead of proving it.
