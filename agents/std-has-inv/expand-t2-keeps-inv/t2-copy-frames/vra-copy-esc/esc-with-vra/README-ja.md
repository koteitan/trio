[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# esc-with-vra

`M[n − 1]` の `VSmallRAll` を仮定に加えた、写しの列の段についての主張（`T2VRACopyEsc4`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`N = M[n]`、`P = M[n − 1]`（`n ≥ 2`、どちらも `Good3`）で、`P` は `VSmallRAll` を満たすとする。`i ≥ r` を `P` の列とし、`N` での写しの列 `i + L` の枠（`CL N (i + L) = Lc ++ c :: R`、`o_N(c) = ψ_s(y)`）で、引き金が立ち、`y` の高い部分が 0 でないものを取る。`u` を `N` での `i + L` の段で `¬ v_N(i + L) < u` のもの、`g` を `s` の段 `u` の成分で `QVRAt` の 3 つの上界を外れるもの（`Ω_s < g`、`pre < g`、かつ `v_N(i + L)` の段 `u` のどの成分以下でもない）とする。このとき次のどちらかが成り立つ:

1. `u` は `P` での `i` の段であり、`i` が守られた列（`P` の行 1 で `r` の子孫）なら `u ≤ V` である。
2. `i` は守られた列で、`P` での `i` の段 `u′ > V` について `u = f(u′)` である（`f = shf V V′`、`V = v_P(r)`、`V′ = v_N(r + L)`）。

Lean: `T2VRACopyEsc4`, `t2VRACopyEsc4_of_3`, `copyFrame_VRA_high`, `vsmallRAll_expand_t2V3U4`, `hN_of_in4`, `hN_res6`, `inv3V3_resCpF4` (`V3ACpFEsc4.lean`); `comps_sh_fwd`, `qVRAt_sh_high` (`V3ACpFHigh.lean`); 途中の形 `T2VRACopyEsc3`, `t2VRACopyEsc3_of_2`, `vsmallRAll_expand_t2V3U3` (`V3ACpFCopyEsc3.lean`); 分割 `t2VRACopyEsc4_of_lev`, `hE4_of_lev` (`V3ACpFEscLev.lean`), `t2VRACopyEsc4_of_lev3`, `hE4_of_lev3`, `inv3V3_resCpF7` (`V3ACpFVpKG.lean`)

## ツリー

- 🚨 [copy-levels](copy-levels/README-ja.md) — 写しの列の段はどれも、元の列の段か、`V` より上の段の像か、`V′` である（`T2VRACopyLev3`）
- 🟡 [copy-level-vp](copy-level-vp/README-ja.md) — 守られた写しの列の段 `V′` で、枠は `VSmallRAll` の条件を満たす（`T2VRACopyVp`）

依存（子ではない）: [kag-prefix](../../kag-prefix/README-ja.md)

## ポイント

- 形は 3 つあり、順に弱くなる: `T2VRACopyEsc2`（最上位の定理の仮定 `hCopy`）、`T2VRACopyEsc3`（`VSmallRAll P` を仮定に加え、`u ≤ V` を守られた列だけで求める。`copyFrame_VRA` が読むのはこの形）、`T2VRACopyEsc4`（選択肢 2 を加えた形）。`t2VRACopyEsc3_of_2`・`t2VRACopyEsc4_of_3`。最後の形を使う側は `vsmallRAll_expand_t2V3U4` で、これからエンジンの入力 `hN` と不変条件が出る（`hN_of_in4`・`hN_res6`・`inv3V3_resCpF4`）。
- 選択肢 2 を認めてよいのは、項の補題が証明できたからである（`qVRAt_sh_high`、公理は `propext`・`Quot.sound`）: 標準形の `V < V′`、標準形の `a ≥ V`、標準形の段 `u′ > V` について、`QVRAt a Lv cv u′` から `QVRAt (f a) (sh Lv) (sh cv) (f u′)` が出る。枠の条件は要らない。`f(s) = V′ + sh(s − V)` の段 `f(u′) ≥ V′` の成分は、`s − V` の段 `u′` の成分の `sh` の像である（`comps_sh`。`V′` は段 `≥ V′` に成分を持たない）。`a` の段 `u′ > V` の成分は `a − V` の成分で、`sh(a − V)` の段 `f(u′)` の成分に移る（`comps_sh_fwd`）。`copyFrame_VRA_high` は、守られた写しの枠での同じ主張である。
  - この補題は `u′ = V` を扱えない: 添字が `V` の `a − V` の加数はシフトされず、その成分は段 `V′ = f(V)` では見えない。
  - 証明の前に、項で試した（`term_high.py`）: 標準形の項の無作為な組 300,000 個（部分項の大きさ 6 まで、とその和）、段 `u′` で `QVRAt` を満たす（組, 段）の対 59,398 個（うち `u′ = V` が 22,938 個）、そのうち `f(u′)` に成分があるもの 7,765 個で、失敗 0。
- 測定: 前提は成り立つことがない（親を参照: 1,107,221 成分で、外れるものは 0 個）。だから失敗 0、該当 0 件である。
- 結論の場合分けを `probe_esc4.py` で測った（100 MB 未満の 79 集合の上限つきの標本、集合ごとに型 `t = 2` の行列 600 個、`n = 2, 3`。`esc4_small_cap600.log`）。その段に `s` の成分がある（枠, 段）の対について:
  - 選択肢 1 が成り立つ: 守られた列で 45,548 対、守られない列で 12,246 対。
  - 選択肢 2 が成り立つ: 8,309 対（すべて守られた列）。
  - どちらも成り立たない: 2,450 対。すべて守られた列で `u = V′`（12,008 成分。外れるものは 0 個）。最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,0,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(1,1,1)`、`n = 2`、`M[1]` の列 5、`V = 0`、`V′ = 1`。
  - 守られない列では、写しの段はどれも元の列の段である。
- この主張は、成分に触れない段の対応（copy-levels: `N` での `i + L` の段 `u ≤ v_N(i + L)` はどれも、形 1 か、形 2 か、`V′` であり、`V′` のときは `V` が元の列の段である。標本の（枠, 段）の対 184,452 個で、成分のあるなしによらず例外 0）と `T2VRAK KG2T`（kag-prefix）から出る（Lean で証明済み、`t2VRACopyEsc4_of_lev3`・`hE4_of_lev3`）。3 つ目の場合には、段 `V` での `KG2T` が `N` の枠の段 `V′` での `QVRAt` を与え（`qVRAt_sh_Vp`、copy-level-vp）、これが `T2VRACopyEsc4` の前提と矛盾する。`inv3V3_resCpF7` は、葉 `FDInLow2`・`T2VRACDomT`・`T2VRASeedCLast2`・`T2VRACopyLev3` と `KG2T` での帰納法である。
