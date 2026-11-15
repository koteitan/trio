[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-q-frame

C2 の場合: `M[n]` での `r` における `q` の枠（`C2QFrameM`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、展開 `M[m]`（`1 ≤ m < n`）の `Good3`、`Good3` を満たす `N = M[n]` の付値 `σ`。`V = v_M(r)`、`X' = spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))`（`N` での `q` の前の `r` の状態）、`X_M = spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))`（`o_M(r)` の引数）、`s' = v_N(q) = qnS M ρ r L q` とする。このとき

1. （KindM）`X'` と、`X_M` を `Ω_{s'+1}` で分けたものとが `eq`・`pre`・`cut` のどれかの種類である: `(hi, lo)` を `X_M` の分割として `PH3cKindG X' hi lo s'`。
2. （QDom）どの段 `u ≤ V` でも、段 `u` での `s'` のどの成分 `g` も、`≤ Ω_s'`、または `≤ X'`、または段 `u` での `V` のある成分以下である。

主張に `q` の値と写しは現れない。`C2QFrame` は、`q` の枠（状態のリスト `(o_N(c))_{c ∈ CL M r}`、子 `o_N(q) = ψ_s'(Y)`）が `QPHs`・`QVSF`・`QFC` を持つという主張で、`hQf_of_M` が `C2QFrameM`、`T2C2RootRel4`（`../../../c2-root-rel`）、`T2BelowAtV3U2` から証明する。

Lean: `C2QFrameM`, `c2QFrameD_of_M`, `hQf_of_M`, `C2QFrame`, `C2QFrameD`, `c2QFrame_of_D`, `hQf_of_D`, `C2QFrameW`, `c2QFrame_of_W`, `hQf_of_W`, `C2_qvalue`, `C2_qvalue_V` (`V3AC2Root.lean`, 名前空間 `Ytosk.AC2`); `seedFr_QPF_C2`・`seedFr_QVF_C2` が使う

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定で失敗 0。
  - KindM: 18,165 組（C2 の行列 6,055 個: 86 集合の 2,462 個と、生成した 3,593 個（`../../../c2-root-rel` の `gen_c2_s11`・`s12`・`s13` と `../../../c2-kids/probes` の `gen_up_*`）。`n = 2, 3, 4`）。`probe_qkind.py`、ログ `probe_qkind.log`。すべての組で、種類は `cut`、`X_M` の `Ω_{s'+1}` での低い部分は 0、`X' ≠ 0`、`X' < X_M`、`o_N(q)` の引数 `Y` は `≤ X_M`。
  - QDom: 14,877 組（C2 の行列 4,959 個、`n = 2, 3, 4`）と、第 3 世代の 2,882 組（1,441 個、`n = 2, 3`）。段は `s'`・`V`・`X'` の添字のうち `u ≤ V` のものすべて（`probe_qdom.py`、ログ `probe_qdom.log`・`probe_qdom_s13.log`）。
  - 強い形（枠そのものの `QPHs`・`QVSF`・`QFC`）: 86 集合の 7,386 組（`n = 2, 3, 4`）、生成した行列の 6,002 組と 2,882 組（`n = 2, 3`）。`../../../c2-root-rel/probe_c2res.py`（ログはそこの `probe_c2res_86sets.log`・`probe_c2res_gen.log`・`probe_c2res_gen_s13.log`）。
- 証明済み（`c2QFrameD_of_M`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）: `q` の枠の `QPHs` を、KindM と `T2BelowAtV3U2` から。`PH3cKindG` は、子の引数が下がっても保たれる（`ph3cKindG_squeeze`: `X' < Y ≤ X_M` ならば、組 `(X', X_M)` から組 `(X', Y)` へ）。`Y ≤ X_M`: 枠が書き換えるとき `o_N(r) = ψ_V(H(s', Y))` で、`T2BelowAtV3U2` の種の事実が `o_N(r) ◁ o_M(r) = ψ_V(X_M)` を与えるので、`Y ≤ H(s', Y) < X_M`。だから、すべての `M[n]` での `q` の枠の種類は `r` の 2 つの状態だけの主張になり、`q` の明示的な値（反復 `σ^{n−1}(X_1)`）は要らない。
- KindM は根の関係 `T2C2RootRel4`（`X' = X_M` または `X' ◁ X_M`）から出ず、それを与えもしない: 切り口は `◁` ではない（`V3T2CutDom.lean` の `cutsNS_dom` は `CutDom` しか与えない）。組 `(X', X_M)` についての 2 つの主張は別々の残りである（根の関係は `../../../c2-root-rel/c2-last-rw`）。
- KindM の出どころ（未証明）。`CL M r = Lc0 ++ [c0]` で、`Lc0` の上の値は一致するので、同じ `B` で `X' = step(V, B, o_N(c0))`、`X_M = step(V, B, o_M(c0))`。`M` と `N` の間で `q` より前の入力のうち変わるのは `v(q)` だけで（上げ `q − 1 → q` により `v(q − 1)` が読む）、変化は 1 本の呼び出しの鎖に沿って `o(c0)` に届く（`../../../c2-kids` の `ChainInv`。そこで運ぶ関係は `≤`）。KindM の証明は、この鎖に沿って `≤` の代わりに「段 `s'` での切り口」を運ぶことになる。
- 証明済み（`c2QFrame_of_D`、緑、同じ公理）: 枠の `QVSF` と `QFC` を、欄 2・`T2C2RootRel4`・`T2BelowAtV3U2` から。`QVSF` は段 `u = V` での欄 2（`comps V V = []`）。`FrameDom V X' s' (H s' Y)` のうち `s'` の成分は欄 2 で押さえる。`X'` の成分は、区間のどの `C` でも押さえられる。`X'` は `M` での `r` の状態 `X_M` と等しいか `◁` で（`T2C2RootRel4`）、`H(s', Y) < X_M` だからである: 枠が書き換えるとき `o_N(r) = ψ_V(H(s', Y))` で、`o_N(r) ◁ o_M(r) = ψ_V(X_M)` は `T2BelowAtV3U2` の種の事実である。
- 別の残りの形。`C2QFrameD`: 欄 2 と、枠そのものの `QPHs`（`C2QFrameM` から出る）。`C2QFrameW`: `QPHs`、`QFC`、および、枠が「`Y` の高い部分が 0 でない書き換え」をしないときだけの `QVSF`。`c2QFrame_of_W` が、これと `T2VRASeedC`（`../../../t2-copy-frames/vra-seed-c`）から `C2QFrame` を証明する: 枠が高い部分が 0 でない書き換えをするとき、`QVSF` は段 `v(r)` での `QVRAt` である（C1 の `t2SeedCDomR_of` と同じ）。測定した 13,388 組すべてで、枠は高い部分が 0 でない書き換えをする。
- 欄 2 は第 1 の選択肢だけには減らせない: 「段 `V` での `s'` のどの成分も `≤ Ω_s'`」は、測定した 4,959 個の行列のうち 3,346 個で偽（`probe_qframe.log`）。qn と C1 の場合にも同じ型の残りがある（`../../qn-dom-f` の `T2SeedQNDomF`、`../../../t2-copy-frames/vra-qn-dom` の `T2VRAQNDom`、`T2SeedCDom`）。
- 測定したすべての組で、`q` の枠は書き換え、`X' ≠ 0`、その種類は `cut`、`Y` の低い部分は 0。
- 証明済み（`C2_qvalue`・`C2_qvalue_V`、緑）: `N = M[n]` での `q` の値を、`P = M[n − 1]` での `r` の値から。`v_N(q) = s' = qnS M ρ r L q = V + ω^E`、`v_P(r) = V`、`o_N(q) = ψ_s'(step(s', 0, s', σ(X_P)))`。ここで `σ = sh V s'`、`X_P` は `o_P(r)` の引数（`P` での `r` の状態。`n = 2` のとき `P = M.take x`）。`N` での `q` の数える子は `r` の最初の写し `x' = r + L` だけで（`C_qframe`）、写しの事実により `o_N(x') = ψ_s'(σ(X_P))`（`o_copy_root`、`copy_facts_gexp`）。これは `C_frameV3` のうち C1 の条件 `un` を使わない部分である。
- 明示的な形の測定（`probe_qframe.py`、ログ `probe_qframe.log`。C2 の行列 4,959 個、`n = 2, 3, 4`、14,877 組、失敗 0）。`σ = sh V s'`、`X_m` = `M[m]` での `r` の状態（`X_1` は `M.take x` でのもの）、`Y_n` = `o_N(q)` の引数とする。このとき `s'` と `X'` は `n` によらない。`o_N(x')` の引数は `σ(X_{n−1})`。`Y_n = step(s', 0, s', σ(X_{n−1})) = σ(X_{n−1})`。`Y_n` の `Ω_{s'+1}` での低い部分は 0。`X' < Y_n`。`X_n = H(s', Y_n) = Y_n`。だから `X_n = σ^{n−1}(X_1)`: `r` の状態は C1 の場合と同じ反復で、`q` の枠は状態 `X'` と子 `ψ_s'(σ^{n−1}(X_1))` からなる。
- `q` の前の状態とこの反復との関係の測定（同じ probe、`n = 2`、4,959 個）: `X_1 < X'`、`X' ◁ σ(X_1)`（真に `◁`、厳密な判定）、`σ(X_1) < X_M`（`M` での `r` の状態）。
- C1（`x − 1` が上げない）の同じ枠は、`seed_frames_CV3`・`seed_frames_C3V3` で証明されている。明示的な値 `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))` と、`seed_kind`・`SeedExt`、残り `CRel`・`T2SeedCBig`・`T2SeedCDom` を使う。C1 では `r` の子の値が `M.take x` と `N` で同じなので、`q` の前の状態は `X_1` そのものである。C2 では違い（`x − 1` は `N` では上げを持つが `M.take x` では持たない）、`q` の前の状態は `X'` になる。C1 で明示的な値を与える `C_frameV3` は、C1 の条件 `un` を仮定している。
- 枠の `QPHs` への以前の道（明示的な値を通る。実行しておらず、欄 1 にはもう要らない。KindM が代わりになる）。`seed_kind`（`V3PSeedOG.lean`）の入力を、`X_1` の代わりに `X'` で測った（4,959 個、`probe_qframe.log` の「route:」の行）。すべて真: `X'` のどの加数も `≥ Ω_{s'+1}`。`X' ∈ cutsNSG s' (σ(X'))`（かつ `σ(X') ≠ X'`）。`SeedExt s' X' (σ^k(X_1))` は `k = 1, 2` で第 3 の選択肢により成り立つ（`X'` は高い部分の切り口）。`SeedExt s' X' X_1` は偽（`X_1 < X'`）なので、`n = 2` は `SeedExt s' X' (σ(X_1))` から直接読み、`n ≥ 3` は `seed_ext`・`seed_kind` を通す。再帰的な値 `Y_n = step(s', 0, s', σ(X_{n−1}))` は証明済み（`C2_qvalue_V`）。まだ必要なのは、閉じた形 `X_n = Y_n = σ^{n−1}(X_1)`（`seed_r_value_CV3` と同じく `n` についての帰納法。`q` の枠が書き換えることと、`Y_n` の低い部分が 0 であることを使う）と、`X'` についての測定済みの 3 つの事実で、後者は `N` での子 `CL M r` の値についての主張である。
- ほかの担当の残り `T2VRASeedCLast2`（`V3ACpFSeedCDom.lean`、`../../../t2-copy-frames/vra-seed-c`）は、この同じ枠での `QVRAt` である。
