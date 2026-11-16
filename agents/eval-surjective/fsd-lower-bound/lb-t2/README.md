[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2

the lower bound for `t = 2` at the last root (`HCntRoot2`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Let `A` be standard (`≠ SRO`, `≠ []`) with last column `x` of type 2, `eval(A)` a value whose rightmost path ends at a successor argument, `n = k + 2`, `N = A[n]`. Let `Rt` be the last root: a row-0 ancestor of `x` with column `(0,0,0)` such that no later column has row 0 equal to 0. Then

`fsD(o_A(Rt), k) ≤ o_N(Rt)`.

Lean: `WfCofC3.HCntRoot2` (`WfCofC3.lean`); design note `HCntV2` in the same file. Assembled in `V3LbT2Asm.lean`: `LbT2Asm.hCntRoot2_of_leaves` (from the three class theorems), `LbT2Asm.hCntRoot2_res` (from the 17 order residuals and the leaves `C1RuleCA`, `C1RuleBA`, `BumpBase SubC2`), and the top theorem `V3Main.SeedPF.translation_surj_res40` (surjectivity with these three leaves in place of `HCntRoot2`)

Depends on (not a child): `std-has-inv` (through the order residuals)

## Tree

- ✅ [engine-on-call-set](engine-on-call-set/README.md) — the engine for an arbitrary set of calls, not tied to `DepX` and `glueQ`
- 🟡 [lb-t2-cnt](lb-t2-cnt/README.md) — `HCntRoot2` when `x` is a counted child of `q = P_0(x)`
- 🟡 [lb-t2-bump](lb-t2-bump/README.md) — `HCntRoot2` when `x` is the bump child of `q = P_0(x)`
- 🟡 [lb-t2-upg](lb-t2-upg/README.md) — `HCntRoot2` when `x − 1` upgrades to `x`

## Points

- This is the only open hypothesis of the surjectivity side besides the order residuals.
- Measured (`tmp/claude/t2base.py`, `t2chain.py`; 4 sets, at most 6,000 matrices each, `n = 2, 3`): `x` falls into three classes — **cnt** (4,311): `x` is a counted child of `q = P_0(x)`; **bump** (1,217): `x` is the bump child of `q`; **upg** (263): `x − 1` upgrades to `x`. The children `lb-t2-cnt`, `lb-t2-bump`, `lb-t2-upg` are these classes.
- State on 2026-11-16 (workflow of 2026-11-15): each class is proved in Lean from the order residuals (`ALbC.hCntRoot2Cnt_of`, `ALbU.hCntRoot2Upg_holds`, `ALbB.hCntRoot2Bump_of_leavesA`; the class bump also needs its leaves `c1-rules`, `c2-base`). `ALbU.hCntRoot2_of_cls` combines three class statements into `HCntRoot2`, and `ALbU.cls_exhaustive` shows that the classes cover every case. The assembly is done (2026-11-16, `V3LbT2Asm.lean`, written by codex and checked here: `leanman check` exit 0, axioms `propext`, `Classical.choice`, `Quot.sound`).
- The base is `(o, r)` with `r = P_2(x)` in every class (`q = r` in cnt and upg; `q ≠ r`, `P_0(q) = r` in bump). The bases measured earlier, `(v, q)` and `(o, q)` for bump and `(v, x − 1)` for upg, are false for `n ≥ 4`: the earlier measurement used only `n = 2, 3`. Smallest examples: bump `(0,0,0)(1,1,1)(2,1,1)`, upg `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`, `n = 4`.
- Above the base the dependent calls form one chain, carried by the engine `ALbE.lb_engine_chain'` / `ALbE.lb_chain_fsD` (cnt uses the older `lb_engine_gen`). The engine separates the changed calls `D` from the chain `E`, because some changed calls carry no lower bound for `n ≥ 4`.
- The lower bound does not hold at `x` itself. Example `(0,0,0)(1,1,1)`: `o_A(x) = Ω_ω`, `o_N(x) = ψ_1(Ω_n)`. Only after the trigger at the frame of `q` extracts `Ω_n` is the value at least `fsD`. So the base is not at `x`.
- In `N` the column `x` changes from `(a,b,1)` to `(a,b,0)`. So the change enters not only through `o(x)`: also through `v(x)` (read by `x − 1` when it upgrades to `x`) and through `x` being a bump child of `q`. `tmp/claude/depbranch.py` found 6,895 value changes outside `DepX` for `t = 2`.
- The successor point is inside `v`: for cnt and upg it is the `ω` of `v(x) = v(P_1(x)) + ω`; for bump it is the `+ 1` inside the bump term `ω^(… + 1)` of `v(q)`.
- The upper bound at the base comes from the seed field of `T2BelowResXU2` (the second group, inside `T2BelowAtV3U2`) at the seed `p = r`: `Lhd z (σ.o r) (ρ.o r)`. All three class proofs use it.
- Material: the theory of the copies for `t = 2` (`V3ExpT2*.lean`, `CopyFacts`, `shf`); the design `HCntV2` (the `ω`-bump of `v` along the row-1 path; named and measured, not used).
- Order of work that worked for `t = 0`: measure the explicit forms at the bases → brute-force a candidate term lemma → Lean for the term lemma → matrix side → engine.
