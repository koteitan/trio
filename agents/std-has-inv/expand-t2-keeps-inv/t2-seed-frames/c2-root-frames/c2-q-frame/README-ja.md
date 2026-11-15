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

- 測定で失敗 0: 86 集合の C2 の行列 2,462 個、`n = 2, 3, 4`（7,386 組。`../probe_c2r.py`、`../../../c2-root-rel/probe_c2res.py`）、生成した C2 の行列 3,001 個、`n = 2, 3`（6,002 組。`../../../c2-root-rel/probe_c2res_gen.log`）。
- 測定したすべての組で、枠は書き換え、`X' ≠ 0`、種類は `cut`、`Y` の低い部分は 0。
- この枠について Lean で分かっていること: `s' = v_N(q) = qnS M ρ r L q = V + ω^E`（`vq_eq_gexp`）、`CL N q = [x']`、`v_N(x') = v_N(q)`（`C_qframe`、`t2C2QKids_of_kids`）。`x' = r + L` は `r` の最初の写し。だから `o_N(x') = ψ_s'(y')` として `Y = step(s', 0, s', y')`。
- 明示的な形の測定（`probe_qframe.py`、ログ `probe_qframe.log`。C2 の行列 4,959 個、`n = 2, 3, 4`、14,877 組、失敗 0）。`σ = sh V s'`、`X_m` = `M[m]` での `r` の状態（`X_1` は `M.take x` でのもの）、`Y_n` = `o_N(q)` の引数とする。このとき `s'` と `X'` は `n` によらない。`o_N(x')` の引数は `σ(X_{n−1})`。`Y_n = step(s', 0, s', σ(X_{n−1})) = σ(X_{n−1})`。`Y_n` の `Ω_{s'+1}` での低い部分は 0。`X' < Y_n`。`X_n = H(s', Y_n) = Y_n`。だから `X_n = σ^{n−1}(X_1)`: `r` の状態は C1 の場合と同じ反復で、`q` の枠は状態 `X'` と子 `ψ_s'(σ^{n−1}(X_1))` からなる。
- `q` の前の状態とこの反復との関係の測定（同じ probe、`n = 2`、4,959 個）: `X_1 < X'`、`X' ◁ σ(X_1)`（真に `◁`、厳密な判定）、`σ(X_1) < X_M`（`M` での `r` の状態）。
- C1（`x − 1` が上げない）の同じ枠は、`seed_frames_CV3`・`seed_frames_C3V3` で証明されている。明示的な値 `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))` と、`seed_kind`・`SeedExt`、残り `CRel`・`T2SeedCBig`・`T2SeedCDom` を使う。C1 では `r` の子の値が `M.take x` と `N` で同じなので、`q` の前の状態は `X_1` そのものである。C2 では違い（`x − 1` は `N` では上げを持つが `M.take x` では持たない）、`q` の前の状態は `X'` になる。C1 で明示的な値を与える `C_frameV3` は、C1 の条件 `un` を仮定している。
- 道（実行していない）: (1) C2 での明示的な値 `Y_n = σ^{n−1}(X_1)`（`un` を使わない最初の写しのブロックの写しの事実。`seed_r_value_CV3` と同じく `n` についての帰納法）。(2) `X_1` の代わりに状態 `X'` についての 3 つの欄を、`X_1 < X' ◁ σ(X_1)` から。
- ここでの `QVSF` は、第 1 の選択肢を使うなら `M` だけの主張である: `qnS = V + ω^E` の段 `V` での成分。qn と C1 の場合には、類似の残り `T2SeedQNDomF`（`../../qn-dom-f`）と `T2SeedCDom` がある。
