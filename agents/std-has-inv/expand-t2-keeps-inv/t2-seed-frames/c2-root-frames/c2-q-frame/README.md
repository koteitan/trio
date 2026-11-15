[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-q-frame

case C2: the frame of `q` at `r` in `M[n]` (`C2QFrameD`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `Good3` for the expansions `M[m]`, `1 ≤ m < n`, and `σ` a valuation of `N = M[n]` with `Good3`. Let `V = v_M(r)`, let the state list be `Lv = (o_N(c))_{c ∈ CL M r}` (the counted children of `r` before `q` in `N`), `X' = spArg(V, 0, Σ Lv)`, `s' = v_N(q) = qnS M ρ r L q`, and `o_N(q) = ψ_s'(Y)`. Then

1. `QPHs V Lv (o_N(q))`: if the frame rewrites (`X' < Y`; `Ω_V < ψ_s'(Y)` holds because `V < s'`) and `X' ≠ 0`, then `X'` and the split of `Y` at `Ω_{s'+1}` have one of the kinds `eq`, `pre`, `cut` (`PH3cKindG`),
2. for every level `u ≤ V`, every component `g` of `s'` at `u` is `≤ Ω_s'`, or `≤ X'`, or `≤` a component of `V` at `u`.

`C2QFrame` is the statement that the frame has `QPHs`, `QVSF` and `QFC`; `c2QFrame_of_D` proves it from `C2QFrameD`, `T2C2RootRel4` (`../../../c2-root-rel`) and `T2BelowAtV3U2`.

Lean: `C2QFrameD`, `C2QFrame`, `c2QFrame_of_D`, `hQf_of_D`, `C2QFrameW`, `c2QFrame_of_W`, `hQf_of_W`, `C2_qvalue`, `C2_qvalue_V` (`V3AC2Root.lean`, namespace `Ytosk.AC2`); used by `seedFr_QPF_C2`, `seedFr_QVF_C2`

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures. Field 1: 7,386 pairs (the 2,462 C2 matrices of the 86 sets, `n = 2, 3, 4`) and 6,002 pairs (3,001 generated C2 matrices, `n = 2, 3`), with `../../../c2-root-rel/probe_c2res.py` (logs `probe_c2res_86sets.log`, `probe_c2res_gen.log` there). Field 2: 14,877 pairs (4,959 C2 matrices, `n = 2, 3, 4`), at every level `u ≤ V` among the subscripts of `s'`, `V`, `X'` (`probe_qdom.py`, log `probe_qdom.log`).
- Proved (`c2QFrame_of_D`, green, axioms `propext`, `Classical.choice`, `Quot.sound`): `QVSF` and `QFC` of the frame from field 2, `T2C2RootRel4` and `T2BelowAtV3U2`. `QVSF` is field 2 at the level `u = V` (`comps V V = []`). In `FrameDom V X' s' (H s' Y)` the components of `s'` are handled by field 2. The components of `X'` are dominated in every `C` of the interval because `X'` is equal to, or `◁`, the state `X_M` of `r` in `M` (`T2C2RootRel4`) and `H(s', Y) < X_M`: when the frame rewrites `o_N(r) = ψ_V(H(s', Y))`, and `o_N(r) ◁ o_M(r) = ψ_V(X_M)` is the seed fact of `T2BelowAtV3U2`.
- An alternative residual, `C2QFrameW`: `QPHs`, `QFC`, and `QVSF` only when the frame does not rewrite with a nonzero high part of `Y`. `c2QFrame_of_W` proves `C2QFrame` from it and `T2VRASeedC` (`../../../t2-copy-frames/vra-seed-c`): when the frame rewrites with a nonzero high part, `QVSF` is `QVRAt` at the level `v(r)`, as in `t2SeedCDomR_of` for the case C1. In all 13,388 measured pairs the frame rewrites with a nonzero high part.
- Field 2 cannot be reduced to its first alternative: "every component of `s'` at the level `V` is `≤ Ω_s'`" is false in 3,346 of 4,959 measured matrices (`probe_qframe.log`). The cases qn and C1 have residuals of the same type (`T2SeedQNDomF` in `../../qn-dom-f`, `T2VRAQNDom` in `../../../t2-copy-frames/vra-qn-dom`, `T2SeedCDom`).
- In every measured pair the frame rewrites, `X' ≠ 0`, the kind is `cut` and the low part of `Y` is 0.
- Proved (`C2_qvalue`, `C2_qvalue_V`, green): the value of `q` in `N = M[n]` from the value of `r` in `P = M[n − 1]`. `v_N(q) = s' = qnS M ρ r L q = V + ω^E`, `v_P(r) = V`, and `o_N(q) = ψ_s'(step(s', 0, s', σ(X_P)))` with `σ = sh V s'` and `X_P` the argument of `o_P(r)` (the state of `r` in `P`; for `n = 2`, `P = M.take x`). The only counted child of `q` in `N` is the first copy `x' = r + L` of `r` (`C_qframe`), and `o_N(x') = ψ_s'(σ(X_P))` by the copy facts (`o_copy_root`, `copy_facts_gexp`). This is the part of `C_frameV3` that does not use the C1 condition `un`.
- Measured explicit form (`probe_qframe.py`, log `probe_qframe.log`; 4,959 C2 matrices, `n = 2, 3, 4`, 14,877 pairs, 0 failures). Let `σ = sh V s'`, `X_m` = the state of `r` in `M[m]` (`X_1` in `M.take x`), `Y_n` = the argument of `o_N(q)`. Then `s'` and `X'` do not depend on `n`; the argument of `o_N(x')` is `σ(X_{n−1})`; `Y_n = step(s', 0, s', σ(X_{n−1})) = σ(X_{n−1})`; the low part of `Y_n` at `Ω_{s'+1}` is 0; `X' < Y_n`; and `X_n = H(s', Y_n) = Y_n`. So `X_n = σ^{n−1}(X_1)`: the states of `r` are the same iterates as in the case C1, and the frame of `q` is the state `X'` with the child `ψ_s'(σ^{n−1}(X_1))`.
- Measured relation of the state before `q` to these iterates (same probe, `n = 2`, 4,959 matrices): `X_1 < X'`, `X' ◁ σ(X_1)` (strict, exact `◁`), and `σ(X_1) < X_M` (the state of `r` in `M`).
- The same frame in the case C1 (`x − 1` does not upgrade) is proved in `seed_frames_CV3` and `seed_frames_C3V3` from the explicit value `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))` with `seed_kind`, `SeedExt` and the residuals `CRel`, `T2SeedCBig`, `T2SeedCDom`. There the state before `q` is `X_1` itself, because the children of `r` have the same values in `M.take x` and in `N`. In C2 they differ (`x − 1` has its upgrade in `N` and not in `M.take x`), and the state before `q` is `X'`. `C_frameV3`, which gives the explicit value in C1, assumes the C1 condition `un`.
- Route for field 1, not carried out. The inputs of `seed_kind` (`V3PSeedOG.lean`) with `X'` in place of `X_1` were measured on the 4,959 matrices (`probe_qframe.log`, lines "route:"), all true: every summand of `X'` is `≥ Ω_{s'+1}`; `X' ∈ cutsNSG s' (σ(X'))` (and `σ(X') ≠ X'`); `SeedExt s' X' (σ^k(X_1))` holds for `k = 1, 2` by its third alternative (`X'` is a cut of the high part). `SeedExt s' X' X_1` is false (`X_1 < X'`), so `n = 2` is read off `SeedExt s' X' (σ(X_1))` directly and `n ≥ 3` goes through `seed_ext`, `seed_kind`. The recursive value `Y_n = step(s', 0, s', σ(X_{n−1}))` is proved (`C2_qvalue_V`). Still needed: the closed form `X_n = Y_n = σ^{n−1}(X_1)` (by induction on `n` as `seed_r_value_CV3`; it uses that the frame of `q` rewrites and that the low part of `Y_n` is 0), and the three measured facts about `X'`, which are statements about the values of the children `CL M r` in `N`.
- The other agent's residual `T2VRASeedCLast2` (`V3ACpFSeedCDom.lean`, `../../../t2-copy-frames/vra-seed-c`) is `QVRAt` at this same frame.
