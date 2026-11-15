[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-upg

`HCntRoot2` when `x − 1` upgrades to `x`

Status: 🚨 open

## Lemma

Class upg: `x − 1` upgrades to `x` (`upg A (x − 1) = some x`), and `x` is not the bump child of `q = P_0(x)`. Then `q = P_2(x)` (the bad root), and the only base call is `(o, q)`. Claim: for `N = A[k + 2]`,

`fsD(o_A(q), k) < o_N(q) ≤ o_A(q)`,

and the calls above `(o, q)` form a chain with unchanged frames; hence `fsD(o_A(Rt), k) ≤ o_N(Rt)`.

Lean: not stated yet (work in progress in `Ytosk/lean/Ytosk/V3ALbU*.lean`, namespace `Ytosk.ALbU`)

## Tree

No children. This lemma is a leaf.

## Points

- Class predicate. `tmp/claude/t2base.py` assigns: bump if `col x = bump q`; else upg if `upg(x − 1) = x`; else cnt. Measured (`probe_cls.py`, 4 sets, at most 6,000 matrices each; 4,378 matrices of type 2): bump 772, upg 270, cnt 3,336; the flags "bump" and "`upg(x − 1) = x`" never hold together. `x` is counted at `q` in `A` exactly in the class cnt (`x` is a leaf, so it is topped; it is uncounted iff it is the bump child or the target of an upgrade). So the three classes are exhaustive when stated as: bump = `col x = bump q`; upg = `col x ≠ bump q` and `upg(x − 1) = some x`; cnt = `col x ≠ bump q` and `upg(x − 1) ≠ some x`.
- Structure of the class (`probe_cls.py`, `probe_base.py`, 270 instances, 0 exceptions): `q = P_0(x) = P_1(x) = P_2(x) = P_1(x − 1)`, `e2(q) = 0`, `q ≠ x − 1`, `P_0(x − 1) ≠ q`. The children of `q` end with `[…, c, x]`, where `c` is the last counted child of `q` in `A` and `x − 1` lies below `c`. `x` is not counted at `q` in `A`. This is the case "sv" of the order side (`V3T2SeedSV.lean`, `V3PSeedSVG.lean`, `V3SVFlow*.lean`).
- **False form: `(v, x − 1)` and `(o, x − 1)` are not bases.** `v_A(x − 1) = v(q) + ω` and `v_N(x − 1) = v(q) + 1` for every `n`. So `fsD(v_A(x − 1), k) = B + k ≤ v_N(x − 1)` fails for `k ≥ 2` (`B` is `v(q)` without its finite part). Measured at `n = 4` (`k = 2`): the lower bound at `(v, x − 1)` and at `(o, x − 1)` fails in 251 of 270 instances; it holds in all for `n = 2, 3` (the earlier measurement stopped at `n = 3`). Smallest counterexample: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`, `n = 4`: `v_A(6) = ω`, `fsD(ω, 2) = 2`, `v_N(6) = 1`. The relation of the engine does not hold on the calls between `x − 1` and `q`; the base is `(o, q)` alone.
- At `(o, q)` both bounds hold, the lower one strictly (`probe_cls.py`: 270 instances, `n = 2, 3, 4`; `probe_base.py`: `n = 2 … 5`).
- **Exact form of the new value** (`probe_base.py`, 270 instances, `n = 2 … 5`, 0 exceptions). Let `V = v(q)`, `σ = sh V (V + 1)`, `T = A.take x`, `X₁` the argument of `o_T(q)`, `X_A` the argument of `o_A(q)`, `E_k = fsD(X_A, k)`, `J` the number of trailing ones of `V`. Then
  - `o_{A[n]}(q) = ψ_V(σ^{n−1}(X₁))` for `n ≥ 2`. In Lean this is `seed_r_value_svV3` (`V3SeedPF.lean`), with `SVRel` from `sv_rw_ofV3` and `t2SVStrict_holds`;
  - `E_{J+1} = X₁`, and `E_{k+1} = σ(E_k)` for `k ≥ J + 1`. Hence `o_{A[n]}(q) = fsD(o_A(q), n + J)` exactly;
  - in `N`: `CL_N(q) = CL_A(q) ++ [x]`, the values of the earlier counted children are those of `T`, `v_N(x) = V + 1`, the argument of `o_N(x)` is `σ(X_{n−1})`, and the frame of `x` at `q` always triggers.
- So the base lower bound needs one statement about `A` and `T` only: `E_k ≤ σ^k(X₁)` for every `k` (residual `HUpgA`). With `σ^k(X₁) < σ^{k+1}(X₁)` (`t2SVStrict_holds`, `sh_lt_sh`) it gives `fsD(o_A(q), k) < o_{A[k+2]}(q)`.
- Upper bound at the base: the second field of `T2BelowResXU2` (`V3T2BelowNarrow.lean`) at the seed `p = r` (`T2Seed M r L r` holds by its first alternative, since `P_0(x) = r`): `Lhd z (σ.o r) (ρ.o r)`. It comes from the order residual `T2BelowAtV3U2` (`t2-below`).
- `lb_engine_gen` does not fit this class: it is tied to `DepX A x` (the calls that reach `o(x)`), and here `x` is not counted at `q`, so `DepX A x` contains only `(o, x)`. The chain above `(o, q)` needs the engine of `engine-on-call-set`.
- Probes in this directory: `probe_cls.py` (classes, bounds at `x − 1` and `q`), `probe_base.py` (the frame of `q` in `N`), `probe_res.py` (the residual `HUpgA` and its parts), `show1.py` (prints the values of one matrix).
