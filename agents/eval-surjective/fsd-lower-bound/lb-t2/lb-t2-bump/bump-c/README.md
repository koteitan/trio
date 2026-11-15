[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-c

`HCntRoot2` on class bump when `q` is not the last counted child of `r` (`HCntRoot2BumpC`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

Class bump, sub-class C (`SubC A`): `x` is the bump child of `q = P_0(x)`, `r = P_2(x)`, and `q` is not the last counted child of `r`. Then for `N = A[k+2]` and the last root `Rt`: `fsD(o_A(Rt), k) ≤ o_N(Rt)`.

The chain above the base `(o, r)` is proved, so the statement follows from the relation at the base (`BumpBase SubC`: `fsD(o_A(r), k) < o_N(r)`, and `o_A(r) = ψ_{v(r)}(X)` with `X ≠ 0` not a successor). The base is split by `upg(x − 1)`: C1 (`none`) and C2 (`some k`).

`hCntRoot2BumpC_of_star` proves the statement from `BumpC1Star` (case C1) and `BumpBase SubC2` (case C2); `bumpC1Star_of_rules` proves `BumpC1Star` from the two frame rules `C1RuleC`, `C1RuleB` and `C1Form`, which is proved (`c1Form_holds`). The matrix part of `C1RuleC` is proved (`c1RuleC_frame`). The rules with the relation for every `k` (`C1RuleCA`, `C1RuleBA`) are enough (`bumpC1Star_of_rulesA`).

Lean: `ALbB.SubC`, `ALbB.HCntRoot2BumpC` (`V3ALbBMain.lean`); `ALbB.BumpBase`, `ALbB.hCntRoot2Bump_of_base`, `ALbB.hCntRoot2BumpC_of` (`V3ALbBC.lean`); `ALbB.SubC1`, `ALbB.SubC2`, `ALbB.BumpC1Star`, `ALbB.base_c1`, `ALbB.hCntRoot2BumpC_of_star` (`V3ALbBC1.lean`); `ALbB.bumpC1Star_of_rules` (`V3ALbBFlow.lean`); `ALbB.c1Form_holds` (`V3ALbBForm.lean`)

## Tree

- 🚨 [c1-rules](c1-rules/README.md) — case C1: the two frame rules of the flow, with the relation for every `k` (`C1RuleCA`, `C1RuleBA`)
- 🚨 [c2-base](c2-base/README.md) — case C2: the relation at the base `(o, r)` (`BumpBase SubC2`)

Depends on (not a child): [std-has-inv](../../../../../std-has-inv/README.md)

## Points

- The order residuals used here, all leaves of `std-has-inv`: `HDropV3`, `HFrameV3`, `Inv3V3` of every standard matrix, `T2BelowAtV3U2` (`t2-below`), `HSibColV2` (from `sibling-v-le`), and for the value of `r` in the case C1 also `SeedVFResV3R21` (`t2-seed-frames`), `T2VRAQNDom` (`vra-qn-dom`), `T2VRASeedC` (`vra-seed-c`).
- Measured, the base `BumpBase SubC` (`p5_cbase.py`, `n = 2 … 5`): 0 failures of the three parts and of the upper bound `o_N(r) < o_A(r)`. The 80 sets below 100 MB capped at 6,000 each: 6,001 instances, 24,004 pairs `(A, n)`. The 6 sets above 100 MB, 100,000 sampled matrices each: 4,658 instances, 18,632 pairs.
- Counts: C1 4,982 and C2 1,019 on the 80 sets; C1 4,657 and C2 1 on the 6 large sets.
- Structure, 0 exceptions on all instances above: `q` is an upgrade target and topped in `A`; the column that upgrades to it is `q − 1`; `o_A(q − 1) = Ω_{v_A(q)}`. In `N` the column `q` is no longer topped, so it is a counted child of `r`.
- The value of `r`: with `X_n` the argument of `o_{A[n]}(r)`, `X_1` the argument of `o_{A.take x}(r)`, `V = v(r)`, `s′ = v_N(q)` and `sh = sh V s′`: `X_n = sh^{n−1}(X_1)` in every measured pair, in C1 and in C2. In Lean this is `seed_r_value_CV3` (`V3SeedPF.lean`) for C1; its hypothesis `CRel` comes from the order residuals (`AQS.seedVFResV3R5_of_R21`, field `pf.C1`, then `cRel_of`). There is no value theorem for C2.
- `base_c1`: with that value and `X_1 < sh(X_1)` (`c1_strict_holds`), the base of C1 follows from `BumpC1Star`, a statement about `A` and `A.take x` only: `X_M ≠ 0`, `X_M` is not a successor, and `fsD(X_M, k) ≤ sh^k(X_1)` (`X_M` the argument of `o_A(r)`). Measured: `fsD(X_M, k) < sh^k(X_1)` in C1 and C2 (42,636 pairs).
- The lower-bound engine cannot be used on the old chain. The calls that depend on `(v, q)` through `q − 1` (inside the subtree of the last counted child of `r`) have in `N` the values of `A.take x`, for every `n`; the lower bound fails at each of them for `k ≥ 2`. The new argument of `r` comes from the new counted child `q`.
- Shape of the old chain (`p7_cshape.py`, 80 sets capped at 6,000): `q − 1` is never a child of `r`. In C1 it lies 3 levels below `r` in 4,709 of 4,982 instances (shape: the last counted child `c` of `r`, its bump child, then `q − 1`; `q` has the column of `c`), 2 levels in 243, more in 30. The number of changed calls between `r` and `x` is 7 in 4,576 instances.
- False form: `fsD(X, k + 1) ≤ sh(fsD(X, k))` at `X = X_M` (`p6_cchain.py`: 2,385 failures in C1, 400 in C2; smallest `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)(2,1,1)` at `k = 0`). So an induction on `k` cannot go through `fsD` alone.
- Probes: `p5_cbase.py` (the base and the structure), `p6_cchain.py` (relations along the old chain), `p7_cshape.py` (shapes). Logs: `p5_cbase_4sets.log`, `p5_cbase_all_cap6000.log`, `p5_cbase_big_cap100000.log`, `p6_cchain_all_cap2000.log`, `p7_cshape_all_cap6000.log`.
