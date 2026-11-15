[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-shift

本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

展開の写しの枠 `(a, Lv, cv)` で、`pre = spArg(a, 0, ΣLv)` とする。`cv = ψ_s(y)`、`V < s`、引き金が立ち（`pre < y` かつ `Ω_a < ψ_s(y)`）、`FrameDom a pre s (H s y)` ならば、

`FrameDom (shf a) (sh pre) (shf s) (H (shf s) (sh y))`。ここで `sh = sh V V′`、`shf = shf V V′`。

Lean: `FDshAt` (`V3T2VSFC.lean`), `T2CopyK` (`V3RwClCopy.lean`), `qFCo_shK`, `FDCut.not_FDsh`。帰着: `t2CopyK_FDshAt_of_in`, `hFD_of_in` (`V3ACpFFDIn.lean`), `hFD_res` (`V3ACpFChain.lean`)

## ツリー

- 🚨 [fd-inputs](fd-inputs/README-ja.md) — 書き換える写しの枠で、`V′` と `V` の成分は `f(a)` で押さえられる（`FDIn`）

依存（子ではない）: [kag-prefix](../kag-prefix/README-ja.md)、[t2-below](../../t2-below/README-ja.md)、[c2-kids](../../c2-kids/README-ja.md)、[c2-root-rel](../../c2-root-rel/README-ja.md)

## ポイント

- 欄と使う側。結論は 1 つである。使う側は `qFCo_shK`（`V3T2VSFC.lean`）だけで、`frameClosed_expand_t2KV3U`（`V3T2SmallV3U.lean`）が守られた写しの枠で呼ぶ。結果は `Inv3V3 (M[n])` の欄 `fc`（`FrameClosed`）である（`t2_small_of_framesV3U4`・`hN_of4`）。
- 帰着（Lean で証明済み、`hFD_res`、公理は `propext`・`Classical.choice`・`Quot.sound`）: `translation_order_res30` の仮定 `hFD` は、その仮定 `hBXU2`（t2-below）・`hK6`（c2-kids）・`hC2R4`（c2-root-rel）・`hAGP`（kag-prefix）と、新しい残り `T2CopyK FDIn`（fd-inputs）から出る。
  - 項の補題は `FDCopyRoot.frameDom_sh_root`（`V3FDCopyRoot.lean`、2026-10-20。V3 の鎖では使われていなかった）: 1 つの枠での `FDshAt` を、`VDomF V V′ a`、段 `u ≤ V` での `V` の成分の支配、`a = V` のときの段 `V` での条件 `KG`、`ψ_a(pre)` の標準形から出す。
  - `a = V` での `KG` は、段 `u = V` での `T2VRAK KAG2` から出る（`V = a` なのでその列の段である）。そこでは `KAG2` の第 3 の選択肢は空である（`a − V = 0`）。
  - `ψ_a(pre)` の標準形は `M[n − 1]` の `FrameOT`（`frameOT_expand_t2V3U`）で、`T2BelowAtV3U` と `T2SeedFrames QFO` が要る。最上位の定理の鎖はこれらを `hBXU2`・`hK6`・`hC2R4` から出す（`V3ACpFChain.lean` の `chain_hBXU`・`chain_hFO`）。
- 任意の項についての主張（`FDsh`）は偽である（`FDCut.not_FDsh`）。展開に現れる枠でだけ求めている。
- `FDshAt` そのものは 86 集合で失敗 0 と測定されている（18,750,120 枠、`tmp/claude/hn86_20261106.log`）。
- `frameDom_of_kind` による道は、「`f(s)` の成分は、すべての段 `u ≤ f(a)` で、`0` か、`sh pre` 以下か、`Ω_{f(s)}` 以下か、`f(a)` の成分以下」（`N` の枠についてのその仮定 `hs`）という形では通らない。`probe_fd.py`（欄 SSA）で、100 MB 未満の 79 集合の上限つきの標本（集合ごとに型 `t = 2` の行列 600 個、71,373 枠）を測った: 2,204,987 成分のうち 150 個が破れ、すべてその列の段でない段である。最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,0)(7,3,1)(8,3,1)(9,1,0)(10,2,1)(11,2,1)(12,2,0)(8,3,0)(9,4,1)(10,4,1)(11,1,0)(4,1,1)`、`n = 2`、`M[1]` の列 15、子 16、段 `u = 0`。そこで `FrameDom` が成り立つのは、途中の項 `C` の成分も認めるからである。
- `T2CopyK` が与えるのは `M[n − 1]` の `Good3` で、`M[n]` の不変条件は与えない。`FDshAt` の証明は `M[n]` の `PH3cG` や `VSmallRAll` を読めない。
- 測定の道具: このディレクトリの `probe_fd.py`（欄 VDF・RT・KG・FOT・EDGE・SSA。結果は fd-inputs に書いた）。
