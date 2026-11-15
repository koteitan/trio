[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-q-frame

case C2: the frame of `q` at `r` in `M[n]` (`C2QFrame`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `Good3` for the expansions `M[m]`, `1 ≤ m < n`, and `σ` a valuation of `N = M[n]` with `Good3`. Let `V = v_M(r)` and let the state list be `Lv = (o_N(c))_{c ∈ CL M r}` (the counted children of `r` before `q` in `N`). Then `QPHs V Lv (o_N(q))`, `QVSF V Lv (o_N(q))` and `QFC V Lv (o_N(q))`.

With `X' = spArg(V, 0, Σ Lv)` and `o_N(q) = ψ_s'(Y)`: `QVSF` says that every component of `s'` at the level `V` is `≤ Ω_s'` or `≤ X'`; if `X' < Y` (the frame rewrites; `Ω_V < ψ_s'(Y)` holds because `V < s'`), `QFC` says `FrameDom V X' s' (H s' Y)`, and `QPHs` says that `X'` and the split of `Y` at `Ω_{s'+1}` have one of the kinds `eq`, `pre`, `cut` (`PH3cKindG`).

Lean: `C2QFrame` (`V3AC2Root.lean`, namespace `Ytosk.AC2`); used by `seedFr_QPF_C2`, `seedFr_QVF_C2`

## Tree

No children. This lemma is a leaf.

## Points

- Measured with 0 failures: the 2,462 C2 matrices of the 86 sets, `n = 2, 3, 4` (7,386 pairs; `../probe_c2r.py`, `../../../c2-root-rel/probe_c2res.py`), and 3,001 generated C2 matrices, `n = 2, 3` (6,002 pairs; `../../../c2-root-rel/probe_c2res_gen.log`).
- In every measured pair the frame rewrites, `X' ≠ 0`, the kind is `cut` and the low part of `Y` is 0.
- Known in Lean about this frame: `s' = v_N(q) = qnS M ρ r L q = V + ω^E` (`vq_eq_gexp`), `CL N q = [x']` and `v_N(x') = v_N(q)` (`C_qframe`, `t2C2QKids_of_kids`), where `x' = r + L` is the first copy of `r`. So `Y = step(s', 0, s', y')` with `o_N(x') = ψ_s'(y')`.
- Measured explicit form (`probe_qframe.py`, log `probe_qframe.log`; 4,959 C2 matrices, `n = 2, 3, 4`, 14,877 pairs, 0 failures). Let `σ = sh V s'`, `X_m` = the state of `r` in `M[m]` (`X_1` in `M.take x`), `Y_n` = the argument of `o_N(q)`. Then `s'` and `X'` do not depend on `n`; the argument of `o_N(x')` is `σ(X_{n−1})`; `Y_n = step(s', 0, s', σ(X_{n−1})) = σ(X_{n−1})`; the low part of `Y_n` at `Ω_{s'+1}` is 0; `X' < Y_n`; and `X_n = H(s', Y_n) = Y_n`. So `X_n = σ^{n−1}(X_1)`: the states of `r` are the same iterates as in the case C1, and the frame of `q` is the state `X'` with the child `ψ_s'(σ^{n−1}(X_1))`.
- Measured relation of the state before `q` to these iterates (same probe, `n = 2`, 4,959 matrices): `X_1 < X'`, `X' ◁ σ(X_1)` (strict, exact `◁`), and `σ(X_1) < X_M` (the state of `r` in `M`).
- The same frame in the case C1 (`x − 1` does not upgrade) is proved in `seed_frames_CV3` and `seed_frames_C3V3` from the explicit value `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))` with `seed_kind`, `SeedExt` and the residuals `CRel`, `T2SeedCBig`, `T2SeedCDom`. There the state before `q` is `X_1` itself, because the children of `r` have the same values in `M.take x` and in `N`. In C2 they differ (`x − 1` has its upgrade in `N` and not in `M.take x`), and the state before `q` is `X'`. `C_frameV3`, which gives the explicit value in C1, assumes the C1 condition `un`.
- Route, not carried out: (1) the explicit value `Y_n = σ^{n−1}(X_1)` in C2 (the copy facts of the first copy block without `un`, by induction on `n` as `seed_r_value_CV3`); (2) the three fields for the state `X'` in place of `X_1`, from `X_1 < X' ◁ σ(X_1)`.
- `QVSF` here is a statement about `M` alone when the first alternative is used: the components of `qnS = V + ω^E` at the level `V`. The cases qn and C1 have the analogous residuals `T2SeedQNDomF` (`../../qn-dom-f`) and `T2SeedCDom`.
