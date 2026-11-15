[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-c

the relation at the base `(o, r)` on class bump when `q` is not the last counted child of `r` (`BumpBase SubC`)

Status: 🚨 open

## Lemma

Class bump, sub-class C (`SubC A`): `x` is the bump child of `q = P_0(x)`, `r = P_2(x)`, and `q` is not the last counted child of `r`. Then for `N = A[k+2]`:

`fsD(o_A(r), k) < o_N(r)`, and `o_A(r) = ψ_{v(r)}(X)` with `X ≠ 0` not a successor.

From this, `hCntRoot2BumpC_of` proves `HCntRoot2` on the sub-class C (`HCntRoot2BumpC`), with `HDropV3`, `HFrameV3`, `T2BelowAtV3U2` and `Inv3V3` of every standard matrix.

Lean: `ALbB.BumpBase`, `ALbB.hCntRoot2Bump_of_base`, `ALbB.hCntRoot2BumpC_of` (`V3ALbBC.lean`); `ALbB.SubC`, `ALbB.HCntRoot2BumpC` (`V3ALbBMain.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- Measured (`p5_cbase.py`, `n = 2 … 5`): 0 failures of the three parts (strict lower bound, `X ≠ 0`, `X` not a successor), and of the upper bound `o_N(r) < o_A(r)`. The 80 sets below 100 MB capped at 6,000 each: 6,001 instances, 24,004 pairs `(A, n)` (`p5_cbase_all_cap6000.log`). The 6 sets above 100 MB, 100,000 sampled matrices each: 4,658 instances, 18,632 pairs (`p5_cbase_big_cap100000.log`).
- Two cases, as in the order side: C1 (`upg(x − 1) = none`) and C2 (`upg(x − 1) = some k`). Counts: C1 4,982 and C2 1,019 on the 80 sets; C1 4,657 and C2 1 on the 6 large sets.
- Structure, 0 exceptions on all instances above: `q` is an upgrade target and topped in `A`; the column that upgrades to it is `q − 1`; `o_A(q − 1) = Ω_{v_A(q)}`. In `N` the column `q` is no longer topped, so it is a counted child of `r`.
- The value of `r`: with `X_n` the argument of `o_{A[n]}(r)`, `X_1` the argument of `o_{A.take x}(r)`, `V = v(r)`, `s′ = v_N(q)` and `sh = sh V s′`: `X_n = sh^{n−1}(X_1)` in every measured pair, in C1 and in C2. In Lean this is `seed_r_value_CV3` (`V3SeedPF.lean`) for C1; it needs `CRel`, which the order side derives from the 17 residuals (`seedVFResV3R5_of_R21` in `V3AQSQRFree.lean`, field `pf.C1`, then `cRel_of`). There is no value theorem for C2.
- What is left for C1, free of `N`: `fsD(X_M, k) < sh^{k+1}(X_1)`, where `X_M` is the argument of `o_A(r)`. Measured: even `fsD(X_M, k) < sh^k(X_1)` holds, in C1 and C2 (42,636 pairs). `X_1 < sh(X_1)` is proved (`c1_strict_holds`, `V3C1Strict.lean`), so `fsD(X_M, k) ≤ sh^k(X_1)` is enough.
- The lower-bound engine cannot be used on the old chain. The calls that depend on `(v, q)` through `q − 1` (inside the subtree of the last counted child of `r`) have in `N` the values of `A.take x`, for every `n`; the lower bound fails at each of them for `k ≥ 2`. The new argument of `r` comes from the new counted child `q`.
- Candidate relation along the old chain of C1 (`p6_cchain.py`; 80 sets capped at 2,000; 1,915 instances; `k = 0 … 3`; old = value in `A`, new = value in `A.take x`, `f = sh` at `o` calls and `shf` at `v` calls): `fsD(old, k) ≤ f^k(new)` and `fsD(old, k) < f^{k+1}(new)` hold at every chain call (31,148 `o` calls, 23,120 `v` calls, 7,660 arguments of `r`), and every chain column is guarded (`v_A(i) > V`, 13,567). The upper bound `f^k(new) ≤ old` holds at the `v` calls and at the argument of `r`, and fails at 5,652 of the `o` calls: there the subscript itself is shifted above the old one, so the sandwich `RO` cannot be the carried relation.
- Route for C1 that is not carried out: the flow induction of the order side is stated for arbitrary predicates (`flow_sib2`, `flow_top2` in `V3FlowG2.lean`, with `SV` on the `v` values and `SA` on the arguments; the source is `q`, as in `c1_strict_of_rules`). With `SV d: fsD(v_A(d), k) ≤ shf^k(v_take(d))` and `SA d: fsD(arg_A(d), k) ≤ sh^k(arg_take(d))` the conclusion `SA r` is the missing inequality. The source holds by `fsD_lt_tqN'` (`V3ALbBTerm.lean`). The three rules (`hRU`, `hRC`, `hRB`) need frame lemmas for two valuations (`A` and `A.take x`), which do not exist: the existing rules (`V3FlowRulesG.lean`) speak of `A.take x` alone.
- False form: `fsD(X, k + 1) ≤ sh(fsD(X, k))` at `X = X_M` (`p6_cchain.py`: 2,385 failures in C1, 400 in C2; smallest `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)(2,1,1)` at `k = 0`). So the induction on `k` cannot go through `fsD` alone.
- In C2 the valuation of `A.take x` is not the right comparison: `v_take(q) ≠ v_N(q)` (400 of 400), because `x − 1` loses its upgrade in `A.take x`. Along the calls that change between `A` and `A.take x` the candidate relation fails (1,969 of 18,880 `o` calls) and 1,383 chain columns are not guarded. At the argument of `r` it holds (1,600 of 1,600).
- Probes: `p5_cbase.py` (the residual and the structure), `p6_cchain.py` (relations along the old chain). Logs: `p5_cbase_4sets.log`, `p5_cbase_all_cap6000.log`, `p5_cbase_big_cap100000.log`, `p6_cchain_all_cap2000.log`.
