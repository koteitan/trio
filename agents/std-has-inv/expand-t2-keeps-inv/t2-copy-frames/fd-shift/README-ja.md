[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-shift

本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

展開の写しの枠 `(a, Lv, cv)` で、`pre = spArg(a, 0, ΣLv)` とする。`cv = ψ_s(y)`、`V < s`、引き金が立ち（`pre < y` かつ `Ω_a < ψ_s(y)`）、`FrameDom a pre s (H s y)` ならば、

`FrameDom (shf a) (sh pre) (shf s) (H (shf s) (sh y))`。ここで `sh = sh V V′`、`shf = shf V V′`。

Lean: `FDshAt` (`V3T2VSFC.lean`), `T2CopyK` (`V3RwClCopy.lean`), `qFCo_shK`, `FDCut.not_FDsh`。帰着（2026-11-18 から）: `frameDom_sh_rootW`, `t2CopyK_FDshAt_of_inW`, `hFD_of_inW`, `hFD_resW` (`V3TopFDW.lean`)。前の帰着: `t2CopyK_FDshAt_of_in`, `hFD_of_in` (`V3ACpFFDIn.lean`), `hFD_res` (`V3ACpFChain.lean`)。`hVD` を使わない形: `qVRAshK_KVRA6`, `t2VRAK_KVRA6_of_in`, `hN_of_in3`, `hN_res4`, `hN_res5` (`V3ACpFCopyT.lean`。途中の段は `V3ACpFNoVDom.lean`, `V3ACpFNoKA.lean`, `V3ACpFChain2.lean`), `inv3V3_resCpF`, `inv3V3_resCpF2`, `inv3V3_resCpF3` (`V3ACpFInv.lean`), `inv3V3_resCpF5`, `inv3V3_resCpF6` (`V3ACpFInv2.lean`)

## ツリー

- 🚨 [fd-inputs](fd-inputs/README-ja.md) — 書き換える写しの枠で、`V` より下の段の、降下の底で吸収される `V′` の加数の成分と、状態か `s` の `B + Ω_s` より上の成分を押さえる `V′` で失われた `V` の成分は、`f(a)` で押さえられる（`FDInWLow`）

依存（子ではない）: [kag-prefix](../kag-prefix/README-ja.md)、[t2-below](../../t2-below/README-ja.md)、[c2-kids](../../c2-kids/README-ja.md)、[c2-root-rel](../../c2-root-rel/README-ja.md)

## ポイント

- **`FrameDomW` のもとでの帰着を 2026-11-18 に証明した**（codex の作業 15。ここで確かめた。`V3TopFDW.lean`）: `hFD_resW` は、`T2CopyK FDInW`（言い直した子）と最上位の定理の仮定 `hBXU2`・`hC2R4`・`hAGP`（と定理 `hK6`）から `hFD` を出す。最上位の定理 `translation_order_res36`・`translation_surj_res46` は `hFD` の代わりに `T2CopyK FDInW` をとる。項の補題で変わったのは 1 点だけ: `frameDom_sh_rootW` は、`V` の成分 `e` の押さえを、`e` が `g ≤ B + Ω_s` でない `B` か `s` の成分 `g` を押さえるときだけ求める（`FDRootW`）。`FDInW` は接いだ族・`ext1x_t2`・`expP_t2_C`・`expP_t2` の全体で失敗 0（子を見よ）。
- **前の子 `FDIn` は接いだ族で偽**（2026-11-17。`FDInLow2` の第 2 欄の成分 480 個が破れ、第 1 欄は `VDomF` でこれも破れる）。一方、`FDshAt` そのもの（`FrameDomW` で直した形）は、族の書き換わる写しの枠 89,089 個で失敗 0（`agents/std-has-inv/probe_fdsh_graft.py`）。だから下の帰着は、置き換えるまで役に立たない。道の候補: `FrameDomW`（`C ≥ σB + Ω_{f(s)}` だけ）のもとで `frameDom_sh_root` が本当に読むものを見る。`f(s)` に残る `V′` の先頭部分の成分は、`a ≤ s` なら `f(a)` の成分である（`VDomP.retained_comps`、`V3VDomTail.lean`）。`v-dom` と同じ。
  - 測定（`agents/std-has-inv/probe_fdin_need.py`、`fdin_need_graft.log`）: `V′` で失われる `V` の成分が `f(a)` で押さえられない（書き換わる写しの枠, 段 `u ≤ V`）の組 254 個すべてで、失われる成分は `P` で要らない: それ以下の `B` か `s` の段 `u` の成分 `g` は、どれも `B + Ω_s` 以下（`P` の `FrameDomW` のどの `C` よりも下）か、`a` のほかの段 `u` の成分以下。だから `hRoot` は要る失われた成分にだけ求めればよく、そうすると族に実例はない。
- 欄と使う側。結論は 1 つである。使う側は `qFCo_shK`（`V3T2VSFC.lean`）だけで、`frameClosed_expand_t2KV3U`（`V3T2SmallV3U.lean`）が守られた写しの枠で呼ぶ。結果は `Inv3V3 (M[n])` の欄 `fc`（`FrameClosed`）である（`t2_small_of_framesV3U4`・`hN_of4`）。
- 帰着（Lean で証明済み、`hFD_res`、公理は `propext`・`Classical.choice`・`Quot.sound`）: `translation_order_res30` の仮定 `hFD` は、その仮定 `hBXU2`（t2-below）・`hK6`（c2-kids）・`hC2R4`（c2-root-rel）・`hAGP`（kag-prefix）と、新しい残り `T2CopyK FDIn`（fd-inputs）から出る。
  - 項の補題は `FDCopyRoot.frameDom_sh_root`（`V3FDCopyRoot.lean`、2026-10-20。V3 の鎖では使われていなかった）: 1 つの枠での `FDshAt` を、`VDomF V V′ a`、段 `u ≤ V` での `V` の成分の支配、`a = V` のときの段 `V` での条件 `KG`、`ψ_a(pre)` の標準形から出す。
  - `a = V` での `KG` は、段 `u = V` での `T2VRAK KAG2` から出る（`V = a` なのでその列の段である）。そこでは `KAG2` の第 3 の選択肢は空である（`a − V = 0`）。
  - `ψ_a(pre)` の標準形は `M[n − 1]` の `FrameOT`（`frameOT_expand_t2V3U`）で、`T2BelowAtV3U` と `T2SeedFrames QFO` が要る。最上位の定理の鎖はこれらを `hBXU2`・`hK6`・`hC2R4` から出す（`V3ACpFChain.lean` の `chain_hBXU`・`chain_hFO`）。
- `FDIn` があると、写しの枠を使う側が要るものは減る（Lean で証明済み: `V3ACpFNoVDom.lean`・`V3ACpFNoKA.lean`・`V3ACpFCopyT.lean`・`V3ACpFChain2.lean`）。エンジンの入力 `hN`（`T2SmallV3`: `M[n]` の欄 `VSmallF`・`FrameClosed`・`VSmallRAll`）は、写しの枠の 3 つの残り `T2CopyK FDIn`、`T2VRAK KG2T`（`KAG2` の第 2 欄を引き金のもとで求めたもの）、`T2VRACopyEsc3`（[esc-with-vra](../vra-copy-esc/esc-with-vra/README-ja.md)）と、種の残りから出る: `hN_of_in3`。`translation_order_res30` の仮定だけを使う形は `hN_res4`（`hSC` を使う）と `hN_res5`（vra-seed-c の残りを使う）。仮定 `hVD`（[v-dom](../v-dom/README-ja.md)）と `hAGP` の第 1 欄（[kag-prefix](../kag-prefix/README-ja.md)）は使わない。理由: 移送 `qVRAshK_KVRA3` が `VDomU` と `KAG2` の第 1 欄 `KA` を読むのは、`cv = ψ_s(y)`、`V < s`、`P` の枠の引き金が分かったあとだけである。そういう枠では `FDIn` の欄 1 が `VDomU` を、欄 2 が `KA` を与える（`t2VRAK_KVRA6_of_in`。`FDCopy.index_component_forward_or_old_root` による）。最上位の定理の鎖で `hFD`・`hCopy`・`hVD`・`hAGP` を使うのは `hN` だけである（`V3InvRes.lean` の `inv3V3_res`）。
- 残りを減らした一覧での帰納法（`V3ACpFInv.lean`）: `inv3V3_resCpF` は、`inv3V3_res30` の `hFD`・`hCopy`・`hVD`・`hAGP` を `FDIn`・`KG2T`・`T2VRACopyEsc3` に替えたものである。`inv3V3_resCpF2` はさらに `hSC` を vra-seed-c の残りに替え、`inv3V3_resCpF3` は `FDIn` の代わりに `FDInLow2` を取る。`inv3V3_resCpF4`（`V3ACpFEsc4.lean`）は `T2VRACopyEsc3` の代わりに `T2VRACopyEsc4` を取る。`inv3V3_resCpF4` での写しの枠の残りは `FDInLow2`・`KG2T`・`T2VRACopyEsc4` である。`inv3V3_resCpF5`（`V3ACpFInv2.lean`）は、fd-shift・vra-seed-c・vra-copy-esc の下の未証明の葉 `FDInLow2`・`T2VRACDomT`・`T2VRASeedCLast2`・`T2VRACopyLev`・`T2VRACopyVp2` と、`KG2T`、`translation_order_res30` の仮定 `hDI`・`hF`・`hAbsU`・`hSeeds`・`hQR`・`hQN`・`hBXU2`・`hSib3`・`hVF21`・`hK6`・`hC2R4`・`hQNd` で述べてある。`inv3V3_resCpF6` は `T2VRACDomT` の代わりに `C1Lit`・`C1LevT` を取る。`inv3V3_resCpF7`（`V3ACpFVpKG.lean`）は `T2VRACopyLev` と `T2VRACopyVp2` の代わりに `T2VRACopyLev3` を取る: 写しの列の段 `V′` は `KG2T` で済む。
- エージェント QN は、`Inv3V3` の欄 `VSmallRAll` と `FrameClosed` がある標準形で破れることを証明した。だから `translation_order_res30` の仮定は全体として矛盾している（`../vra-qn-dom/README-ja.md`、`AQN.Cex.res30_hyps_false`）。破れるのは qn の配置の種の枠 `(r, Lc, q)` である。`FDshAt` は `FrameDom` の 2 つの場合のあいだの含意なので、前提が破れるところでも真のままである。`FDIn` は `FrameDom` に触れず、そのエージェントの接ぎ木の行列で失敗 0 である（fd-inputs）。欄 `FrameClosed` を `FrameDom` の弱い形に替えるなら、項の補題 `frameDom_sh_root` をその形で証明し直す必要がある。その入力は `FDIn` の条件である。
- 任意の項についての主張（`FDsh`）は偽である（`FDCut.not_FDsh`）。展開に現れる枠でだけ求めている。
- `FDshAt` そのものは 86 集合で失敗 0 と測定されている（18,750,120 枠、`tmp/claude/hn86_20261106.log`）。
- `frameDom_of_kind` による道は、「`f(s)` の成分は、すべての段 `u ≤ f(a)` で、`0` か、`sh pre` 以下か、`Ω_{f(s)}` 以下か、`f(a)` の成分以下」（`N` の枠についてのその仮定 `hs`）という形では通らない。`probe_fd.py`（欄 SSA）で、100 MB 未満の 79 集合の上限つきの標本（集合ごとに型 `t = 2` の行列 600 個、71,373 枠）を測った: 2,204,987 成分のうち 150 個が破れ、すべてその列の段でない段である。最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,0)(7,3,1)(8,3,1)(9,1,0)(10,2,1)(11,2,1)(12,2,0)(8,3,0)(9,4,1)(10,4,1)(11,1,0)(4,1,1)`、`n = 2`、`M[1]` の列 15、子 16、段 `u = 0`。そこで `FrameDom` が成り立つのは、途中の項 `C` の成分も認めるからである。
- `T2CopyK` が与えるのは `M[n − 1]` の `Good3` で、`M[n]` の不変条件は与えない。`FDshAt` の証明は `M[n]` の `PH3cG` や `VSmallRAll` を読めない。
- `FDIn` は fd-inputs で項の補題によってさらに狭めた（`V3ACpFFDLow.lean`）: 残るのは段 `u < V` と、下降の底で吸収される `V′` の加数だけである（`FDInLow2`・`hIn_of_low2`）。
- 測定の道具: このディレクトリの `probe_fd.py`（欄 VDF・RT・KG・FOT・EDGE・SSA。結果は fd-inputs に書いた）。
