[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-q-frame

C2 の場合: `M[n]` での `r` における `q` の枠（`C2QFrame`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、展開 `M[m]`（`1 ≤ m < n`）の `Good3`、`Good3` を満たす `N = M[n]` の付値 `σ`。`V = v_M(r)` とし、状態のリストを `Lv = (o_N(c))_{c ∈ CL M r}`（`N` で `q` より前にある `r` の数える子）とする。このとき `QPHs V Lv (o_N(q))`、`QVSF V Lv (o_N(q))`、`QFC V Lv (o_N(q))` が成り立つ。

`X' = spArg(V, 0, Σ Lv)`、`o_N(q) = ψ_s'(Y)` と書くと: `QVSF` は、段 `V` での `s'` のどの成分も `≤ Ω_s'` か `≤ X'` であること。`X' < Y`（枠が書き換える。`V < s'` なので `Ω_V < ψ_s'(Y)` は成り立つ）のとき、`QFC` は `FrameDom V X' s' (H s' Y)`、`QPHs` は `X'` と、`Y` を `Ω_{s'+1}` で分けたものとが `eq`・`pre`・`cut` のどれかの種類であること（`PH3cKindG`）。

Lean: `C2QFrame` (`V3AC2Root.lean`, 名前空間 `Ytosk.AC2`); `seedFr_QPF_C2`・`seedFr_QVF_C2` が使う

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定で失敗 0: 86 集合の C2 の行列 2,462 個、`n = 2, 3, 4`（7,386 組。`../probe_c2r.py`、`../../../c2-root-rel/probe_c2res.py`）、生成した C2 の行列 1,028 + 869 個、`n = 2, 3`。
- 測定したすべての組で、枠は書き換え、`X' ≠ 0`、種類は `cut`、`Y` の低い部分は 0。
- この枠について Lean で分かっていること: `s' = v_N(q) = qnS M ρ r L q = V + ω^E`（`vq_eq_gexp`）、`CL N q = [x']`、`v_N(x') = v_N(q)`（`C_qframe`、`t2C2QKids_of_kids`）。`x' = r + L` は `r` の最初の写し。だから `o_N(x') = ψ_s'(y')` として `Y = step(s', 0, s', y')`。
- C1（`x − 1` が上げない）の同じ枠は、`seed_frames_CV3`・`seed_frames_C3V3` で証明されている。明示的な値 `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))`（`X_1` は `M.take x` での `r` の状態、`σ = sh V s'`）と、`seed_kind`・`SeedExt`、残り `CRel`・`T2SeedCBig`・`T2SeedCDom` を使う。C2 ではこの道はそのままでは使えない: `r` の子の値が `M.take x` と `M` で違う（`x − 1` が上げを失う）ので、`M[n − 1]` での `r` の状態は 1 つの状態への `σ` の反復にならない。類似の証明には、`M[n − 1]`（`n − 1 ≥ 2`）での `r` の状態が要り、それはこの枠そのものにより `step(V, X', s', Y_{n−1})` である。
- ここでの `QVSF` は、第 1 の選択肢を使うなら `M` だけの主張である: `qnS = V + ω^E` の段 `V` での成分。qn と C1 の場合には、類似の残り `T2SeedQNDomF`（`../../qn-dom-f`）と `T2SeedCDom` がある。
