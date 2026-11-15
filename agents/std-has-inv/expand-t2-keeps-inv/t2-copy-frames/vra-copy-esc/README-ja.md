[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-copy-esc

写しの枠で 3 つの上界を外れる成分は、元の列の段にある（`T2VRACopyEsc2`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`N = M[n]`、`P = M[n − 1]`（`n ≥ 2`、どちらも `Good3`）、`i ≥ r` を `P` の列とし、`N` での写しの列 `i + L` の枠（`CL N (i + L) = Lc ++ c :: R`、`o_N(c) = ψ_s(y)`、`pre = spArg(v_N(i + L), 0, Σ_{d ∈ Lc} o_N(d))`）で、引き金が立ち、`y` の高い部分（`Ω_{s+1}` より上）が 0 でないとする。`u` を `N` での `i + L` の段で `¬ v_N(i + L) < u` のもの、`g` を `s` の段 `u` の成分で、`Ω_s < g`、`pre < g`、かつ `v_N(i + L)` の段 `u` のどの成分以下でもないものとする。

このとき `u` は `P` での `i` の段であり、`u ≤ v_P(r)` である。

Lean: `T2VRACopyEsc2` (`V3T2SmallV3U2.lean`), `t2VRACopyEsc2_of`。帰着: `T2VRACopyEsc3`, `vsmallRAll_expand_t2V3U3`, `t2VRACopyEsc2_of_vra`, `hCopy_of_esc3` (`V3ACpFCopyEsc3.lean`), `hCopy_res`, `hCopy_res2` (`V3ACpFChain.lean`)。弱い形: `T2VRACopyEsc4`, `qVRAt_sh_high` (`V3ACpFEsc4.lean`, `V3ACpFHigh.lean`)

## ツリー

- 🟡 [esc-with-vra](esc-with-vra/README-ja.md) — `M[n − 1]` の `VSmallRAll` を仮定に加えた、写しの列の段についての主張（`T2VRACopyEsc4`）

依存（子ではない）: [vra-qn-dom](../vra-qn-dom/README-ja.md)、[vra-seed-c](../vra-seed-c/README-ja.md)、[v-dom](../v-dom/README-ja.md)、[kag-prefix](../kag-prefix/README-ja.md)、[t2-below](../../t2-below/README-ja.md)、[sibling-v-le](../../sibling-v-le/README-ja.md)、[t2-seed-frames](../../t2-seed-frames/README-ja.md)、[c2-kids](../../c2-kids/README-ja.md)

## ポイント

- `T2VRACopyEsc` を弱めた形である（`t2VRACopyEsc2_of`）: `v_N(i + L)` の成分以下でない成分だけを求める。
- 使う側は `vsmallRAll_expand_t2V3U2`（`V3T2SmallV3U2.lean`）だけで、`N` の写しの枠で、`g` について `QVRAt` の 3 つの選択肢がどれも成り立たなかったあとに呼ぶ。結論は `copyFrame_VRA` に渡される: 「`u` は `P` での `i` の段」は `P` の枠の段 `u` での `QVRAt` を与える。「`u ≤ V`」を読むのは守られた列だけである（条件 `K` と移送のため）。
- 前提は成り立つことがない: 前提はこの枠と段での `QVRAt` の一場合の否定なので、`VSmallRAll N` と矛盾する（`t2VRACopyEsc2_of_vra`）。この主張は空虚に真であり、次と同値である: `N` の写しの枠では、元の列の `V` 以下の段でない段すべてで `QVRAt` が成り立つ。
  - `probe_esc.py` で、100 MB 未満の 79 集合の上限つきの標本を測った（集合ごとに型 `t = 2` の行列 600 個、`n = 2, 3`）: この主張の写しの枠と段の成分 1,107,221 個のうち、3 つの上界を外れるものは 0 個（`esc_small_cap600.log`）。
  - エージェント QN の接ぎ木の行列 4,793 個（`../../t2-seed-frames/qn-dom-f/graft3_matrices.txt`。展開の `VSmallRAll` が種の枠で破れる）: 写しの枠の成分 619,867 個のうち、外れるものは 0 個（`esc_graft3.log`）。これらの接ぎ木の第 2 世代（標準形 416 個、`gen2.py`・`graft_gen2_matrices.txt`）: 34,777 成分で、外れるものは 0 個（`esc_gen2.log`）。
  - 以前の測定（`T2VRACopyEsc` が破れる graft の 5 集合の全体、`tmp/claude/esc2_20261106.log`）: `T2VRACopyEsc` の場合 13,674 件、`T2VRACopyEsc2` の場合は 0 件。
- 今の形は、それだけでは証明できない。与えられるのは `P` の `Good3` で、`VSmallRAll P` はない。守られない写しの列では `N` の枠は `P` の枠そのものである。`P` の段 `u > V`（標本で 4,488 成分）では結論 `u ≤ V` が偽なので、前提を否定するしかなく、それには `VSmallRAll P` が要る。今の形の証明は `VSmallRAll (M[n − 1])` を作り直す、つまり `vsmallRAll_expand_t2V3U2` の帰納法を、そのほかの残りごとやり直すことになる。
- 帰着（Lean で証明済み、`hCopy_res`、公理は `propext`・`Classical.choice`・`Quot.sound`）: `translation_order_res30` の仮定 `hCopy` は、その仮定 `hBXU2`・`hSib3`・`hVF21`・`hK6`・`hQNd`・`hSC`・`hVD`・`hAGP` と、弱い残り `T2VRACopyEsc3`（esc-with-vra）から出る。`vsmallRAll_expand_t2V3U3` は弱い残りを使う側である（`n` についての帰納法の中で `VSmallRAll P` が手元にある）。これがすべての `n` で `VSmallRAll (M[n])` を与え、`T2VRACopyEsc2` の前提を否定する。`hCopy_res2` は `hSC` の代わりに vra-seed-c の新しい残りを取る。
- 弱い残りはそのままでも使える: `hN_of_in3`（`V3ACpFCopyT.lean`）は、`T2VRACopyEsc2` に戻らずに、`T2VRACopyEsc3`・`FDIn`・`KG2T` からエンジンの入力 `hN` を出す（[fd-shift](../fd-shift/README-ja.md) を参照）。
- この道では、さらに弱い残りで足りる: `T2VRACopyEsc4`（esc-with-vra）は、守られた列で、元の列の段 `u′ > V` についての段 `f(u′)` も認める。`QVRAt` が枠の条件なしで `u′` から `f(u′)` へ移るからである（`qVRAt_sh_high`、証明済み）。`hN_of_in4`・`hN_res6`・`inv3V3_resCpF4`（`V3ACpFEsc4.lean`）。`T2VRACopyEsc2` そのものは `T2VRACopyEsc4` からは出していない。それは展開の `VSmallRAll` から出て（`t2VRACopyEsc2_of_vra`）、展開の `VSmallRAll` は `vsmallRAll_expand_t2V3U4` が与える。
- 標本での（枠, 段, 成分）の組の分類（`probe_esc.py`）。段の種類: A = `P` での `i` の段 `u′ ≥ V` について `u = f(u′)`。B = `u` は `P` での `i` の段。

  | 段 | 列 | 成分の数 | 成分の出どころ |
  |---|---|---|---|
  | B、`u ≤ V` | 守られた列 | 918,247 | `sh` の像 814,343。`V′` の成分 102,340。そのほか 1,564 |
  | B、`u ≤ V` | 守られない列 | 129,859 | 元の成分 |
  | A、`u > V` | 守られた列 | 14,823 | 段 `u′` の成分の `sh` の像（すべて） |
  | A、`u > V` | 守られない列 | 39,804 | 元の成分 |
  | B、`u > V` | 守られない列 | 4,488 | 元の成分 |

  A・B のどちらでもない段は現れなかった。守られた列で、`V` より上の B の段も現れなかった。
