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

- Measured with 0 failures: the 2,462 C2 matrices of the 86 sets, `n = 2, 3, 4` (7,386 pairs; `../probe_c2r.py`, `../../../c2-root-rel/probe_c2res.py`), and 1,028 + 869 generated C2 matrices, `n = 2, 3`.
- In every measured pair the frame rewrites, `X' ≠ 0`, the kind is `cut` and the low part of `Y` is 0.
- Known in Lean about this frame: `s' = v_N(q) = qnS M ρ r L q = V + ω^E` (`vq_eq_gexp`), `CL N q = [x']` and `v_N(x') = v_N(q)` (`C_qframe`, `t2C2QKids_of_kids`), where `x' = r + L` is the first copy of `r`. So `Y = step(s', 0, s', y')` with `o_N(x') = ψ_s'(y')`.
- The same frame in the case C1 (`x − 1` does not upgrade) is proved in `seed_frames_CV3` and `seed_frames_C3V3` from the explicit value `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))`, where `X_1` is the state of `r` in `M.take x` and `σ = sh V s'`, with `seed_kind`, `SeedExt` and the residuals `CRel`, `T2SeedCBig`, `T2SeedCDom`. In C2 that route does not apply as it is: the children of `r` have other values in `M.take x` than in `M` (`x − 1` loses its upgrade), so the states of `r` in `M[n − 1]` are not iterates of `σ` on one state. An analogue needs the state of `r` in `M[n − 1]`, `n − 1 ≥ 2`, which is `step(V, X', s', Y_{n−1})` by this very frame.
- `QVSF` here is a statement about `M` alone when the first alternative is used: the components of `qnS = V + ω^E` at the level `V`. The cases qn and C1 have the analogous residuals `T2SeedQNDomF` (`../../qn-dom-f`) and `T2SeedCDom`.
