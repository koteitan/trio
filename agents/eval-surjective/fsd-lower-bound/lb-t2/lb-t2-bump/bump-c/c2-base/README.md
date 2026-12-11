[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-base

case C2: the relation at the base `(o, r)` (`BumpBase SubC2`)

Status: 🚨 open

## Lemma

Class bump, sub-class C2 (`SubC2 A`): `x` is the bump child of `q = P_0(x)`, `r = P_2(x)`, `q` is not the last counted child of `r`, and `upg(x − 1) = some k`. Then for `N = A[k+2]`:

`fsD(o_A(r), k) < o_N(r)`, and `o_A(r) = ψ_{v(r)}(X)` with `X ≠ 0` not a successor.

Lean: `ALbB.SubC2` (`V3ALbBC1.lean`); `ALbB.BumpBase` (`V3ALbBC.lean`)

## Tree

No children. This lemma is a leaf.

## Points

- On the C2 grafts of 2026-11-20 (19,381 C2 matrices from `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path`; `agents/std-has-inv/probe_others_graft.py` with `../p5_cbase.py`; log `agents/std-has-inv/c2leaves_c2grafts.log`): the strict lower bound `fsD(o_A(r), k) < o_N(r)` for `n = 2 … 5`, `X_n = sh^{n−1}(X_1)` and the bounds of `X_M` in all 77,524 pairs: 0 failures.
- On the grafted family (2026-11-17, plan step 3; `agents/std-has-inv/probe_others_graft.py` with `../p5_cbase.py`, `surj_graft.log` in `agents/std-has-inv`): the base `fsD(o_A(r), k) < o_N(r)` at 5,814 matrices of the sub-class C for each `n = 2, …, 5`, and in C2 `X_n = sh^(n−1)(X_1)` at all 32 instances; 0 failures.
- Measured (`../p5_cbase.py`, `n = 2 … 5`): C2 has 1,019 instances on the 80 sets below 100 MB capped at 6,000 each and 1 instance on the 6 large sets (100,000 sampled matrices each); 4,080 pairs `(A, n)`, 0 failures of the strict lower bound, of the form of `o_A(r)` and of the upper bound.
- The value of `r` (same probe): `X_n = sh^{n−1}(X_1)` in all 4,080 pairs, with `X_n` the argument of `o_{A[n]}(r)`, `X_1` the argument of `o_{A.take x}(r)`, `sh = sh V s′`, `s′ = v_N(q)`. There is no Lean theorem for this in C2: `seed_r_value_CV3` needs `upg(x − 1) = none`. The order side treats C2 through `SeedFr`, `C2Kids6` and `T2C2RootRel4` without a value.
- `fsD(X_M, k) < sh^k(X_1)` holds in all 4,080 pairs (`X_M` the argument of `o_A(r)`).
- The valuation of `A.take x` is not the right comparison along the chain (`../p6_cchain.py`, 400 instances): `v_take(q) ≠ v_N(q)` in all of them, because `x − 1` loses its upgrade in `A.take x`. Along the calls that change between `A` and `A.take x`, the relation `fsD(old, k) ≤ sh^k(new)` fails at 1,969 of 18,880 `o` calls, and 1,383 changed columns are not high. At the argument of `r` it holds (1,600 of 1,600).
- Not examined further: no proof of the present form was attempted.
- **New C2 matrices (2026-12-11; `agents/std-has-inv/c2leaves_ext1.log`).** `p5_cbase` on the 7,193 C2 matrices of `ext1_c2_prefix.json` and `ext1_c2_gen2.json` of `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path`: every counter true (`X_n = sh^(n−1)(X_1)` and the base bounds at 28,772 pairs `(M, n)`).
