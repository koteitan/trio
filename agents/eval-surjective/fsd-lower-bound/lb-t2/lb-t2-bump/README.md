[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-bump

`HCntRoot2` when `x` is the bump child of `q = P_0(x)`

Status: 🚨 open

## Lemma

Class bump: `x` is the bump child of `q = P_0(x)` (`col A x = bump A q`). For a standard `A` this is the same as `q ≠ r`, where `r = P_2(x)` is the bad root, and then `P_0(q) = r`. Claim: `fsD(o_A(Rt), k) ≤ o_N(Rt)` for `N = A[k+2]` and the last root `Rt`.

The base call is `(o, r)`, not `(v, q)` or `(o, q)`: see the points.

Lean: not stated yet

## Tree

No children. This lemma is a leaf.

## Points

- Classes (`p1_forms.py`, `std_a` capped at 6,000 matrices): bump 66, upg 74, cnt 787; no matrix is both "bump" (`col x = bump q`) and "upg" (`upg(x − 1) = x`). The three classes are exhaustive by definition: bump if `col x = bump q`; otherwise upg if `upg(x − 1) = x`; otherwise cnt.
- In Lean the class bump is the case `q ≠ r` of the `t = 2` seed analysis: `t2_qn_struct` (`V3InvT2.lean`) proves, for a standard `A` with `q = P_0(x) ≠ r`, that `col x = bump q`, `q` is not a bump child of `P_0(q)`, row 2 of `P_0(q)` is 0, and `CL A q = []`; `par0_q_t2` (`V3T2SeedQNV.lean`) proves `P_0(q) = r`. Conversely `q = r` excludes `col x = bump q`, since row 1 of `x` is larger than row 1 of `r`.
- **False form: the relation at the planned bases `(v, q)` and `(o, q)`.** For `k ≥ 2` (`n ≥ 4`) the lower bound fails there in every measured instance (`p2_chain.py`, `std_a` capped at 6,000: 66 of 66 at `n = 4` and `n = 5`; `p3_low.py`, 4 sets capped at 6,000: 1,010 of 1,044 at `n ≤ 5`, and the remaining 34 fail at larger `n`, checked on one of them at `n = 6`). Reason: `v_A(q) = B + ω^(S+1)` and `v_N(q) = B + ω^S` for every `n`, while `fsD(v_A(q), k) = B + ω^S·k`. The earlier measurement used only `n = 2, 3`. Smallest shape: `(0,0,0)(1,1,1)(2,1,1)`, where `o_N(q) = ψ_ω(Ω_{ω·n})` and `fsD(o_A(q), k) = Ω_{ω·k}`.
- Sub-classes (`p3_low.py`; 4 sets `std_a`, `Cprime`, `ext1`, `expP`, capped at 6,000 each; `n = 2 … 5`; 1,044 instances). No instance has `q` as a bump child of `P_0(q)`.
  - **qn** (989): `q` is a counted child of `r`. The calls where the lower bound fails are `(v, q)` and `(o, q)` only. The lowest call from which both bounds hold upward is `(o, r)`; every changed call above it has exactly one changed dependency; the changed calls other than `(v, q)`, `(o, q)` are exactly the upward closure of `(o, r)`.
  - **C** (55): `q` is not counted at `r` in `A` (it is an upgrade target and topped); in `N` it is not topped, so it is counted at `r`. The lower bound fails at `(v, q)`, `(o, q)` and at 3 to 15 further calls (the columns that upgrade to `q` and the calls above them inside the subtree of `r`). The lowest call from which both bounds hold upward is again `(o, r)`.
  - The upper bound holds at every changed call (43,308 call instances).
- qn, the frame of `(o, r)` (`p4_b1.py`, same sets, 989 instances, 3,956 pairs `(A, n)`, 0 exceptions each): `o_A(q) = Ω_{v_A(q)}`; `o_A(r) = ψ_{v(r)}(pre + Ω_{v_A(q)})`; in `N` the frame of `r` is unchanged and `o_N(q) = ψ_{v_N(q)}(Y′)`; the frame of `r` triggers on the new side; the head of `Y′` is at least `Ω_{U_n}` with `U_j = fsD(v_A(q), j)` (equal in 3,408 pairs); the strict lower bound holds at `(o, r)`.
- qn in Lean: the value of `r` in every `A[n]` is already computed. `seed_r_value_qnV3` (`V3SeedPF.lean`): `o_{A[n]}(r) = ψ_V(B + Ω_{t_{n−1}})` with `V = v(r)`, `B` the state before `q`, `t_0 = t_1 = V + ω_T` (from `A.take x`, `qn_take_t1LV3`), `t_{j+1} = shf V s′ (t_j)`, `s′ = v_N(q) = V + ω^S` (`qnS`). `leaf_M_side`: `o_A(r) = ψ_V(B + Ω_{v_A(q)})`. Hypotheses: `QNRel` (from `qnRel_of`, which needs `HCanon` for the field `unc`), `StepCtx3`, `Good3` of the lower expansions.
- Term lemma for the lower bound at `(o, r)` (`test_tq.py`, brute force, sizes of `V`, `S`, `t_0` up to 4, 0 exceptions; a run with sizes 6, 6, 5 was started): for `s = V + ω^(S+1)`, `s′ = V + ω^S`, `V < t_0`, `t_{j+1} = shf V s′ (t_j)`: `fsD(s, k) < t_k` and `fsD(s, k) < t_{k+1}`. Parts: `V + ω^S·(j+1) ≤ shf V s′ (V + ω^S·j)` and `fsD(s, k) ≤ V + ω^S·k`.
- Upper bound at the base `(o, r)`: the second group of `T2BelowResXU2` (`V3T2BelowNarrow.lean`, the body of `T2BelowAtV3U2`): for the seed column `p` (`T2Seed`; here `p = r`), `Lhd z (σ.o p) (ρ.o p)`.
- The engine `lb_engine_gen` does not fit: nothing depends on `o(x)` (`x` is a bump child without children), so `DepX A x` is `{(o, x)}`. The chain is the set of calls that depend on `o(r)`.
- Probes: `p1_forms.py` (classes, values at `q`), `p2_chain.py` (bounds along the closure of `(v, q)`), `p3_low.py` (low set and true bases), `p4_b1.py` (frame of `r` in qn), `show.py` (values of one matrix and its expansions), `test_tq.py` (term lemma). Logs: `p3_low_4sets.log`, `p4_b1_4sets.log`.
