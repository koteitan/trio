[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# std-has-inv

標準形 `M`（`≠ SRO`、`≠ []`）は値の不変条件 `Inv3V3` を持ち、`eval(M[n]) < eval(M)`

状態: ❌ 偽（Lean で反例を示した）

## 補題

標準形 `M`（`M ≠ SRO`、`M ≠ []`）には `Inv3V3 M ρ rk` となる `ρ`・`rk` がある。本当の展開（`n ≥ 2`、最後の列 `≠ (0,0,0)`）では、`Inv3V3 (M[n]) σ rkN` かつ `root (M[n]) σ < root M ρ` となる `σ`・`rkN` がある。

`inv3V3_res30` は、前半を順序保存の残り 17 個から証明している。その 17 個が、この部分木の未証明の葉である。

Lean: `inv3V3_all`, `ExpOutV3`, `StepCtx3`, `ctx3` (`V3MainV3.lean`), `Inv3V3` (`WfExQ1.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## ツリー

- ✅ [base-has-inv](base-has-inv/README-ja.md) — `SRO[n]` は不変条件を持つ
- 🟡 [frame-holds](frame-holds/README-ja.md) — 最後の列の枠の欄と葉の条件が、すべての標準形で成り立つ（`HFrameV3`）
- 🟡 [drop-keeps-inv](drop-keeps-inv/README-ja.md) — 最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）
- 🟡 [expand-t0-keeps-inv](expand-t0-keeps-inv/README-ja.md) — 型 `t = 0` の展開は不変条件を保ち、値を下げる
- 🟡 [expand-t1-keeps-inv](expand-t1-keeps-inv/README-ja.md) — 型 `t = 1` の展開は不変条件を保ち、値を下げる
- 🟡 [expand-t2-keeps-inv](expand-t2-keeps-inv/README-ja.md) — 型 `t = 2` の展開は不変条件を保ち、値を下げる

## ポイント

- **補題の第 1 文は偽である**（2026-11-16。2026-11-15 のワークフローのエージェント QN が示し、取りまとめ役が確かめ直した）。`Ytosk.AQN.Cex.not_inv3V3`（`V3AQNCex.lean`）: 標準形の行列 `N` =
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,0)(4,3,1)(5,3,1)(6,1,0)(7,2,1)(8,2,0)(9,3,0)(4,3,1)`
  （33 列。`Std N` は SRO からの 152 回の展開を `decide` で計算。yaBMS でも標準形で SRO 未満）には、`Inv3V3` を満たす付値がない。破れる欄は `vra`（`VSmallRAll`、`not_vsmallRAll`）と `fc`（`FrameClosed`、`V3AQNCexFC.lean`）で、枠 `(4, 11)`、道の段 `0` で破れる。
  - 帰結: 17 個の順序の残りは同時には成り立たない（`Ytosk.AQN.Cex.res30_hyps_false`）。最上位の定理 `translation_order_res30` と `translation_surj_res39` の仮定は、すべて同時には満たせない。ツリーの 🟡 のうちこの補題に頼るものは、`Inv3V3` を直すまで、偽の主張からの含意である。
  - `N` は、場合 qn の標準形の 26 列の `M` の `M[2]` の接頭辞である。形は接ぎ木で、悪い根が `r` より上にある `t = 1` の展開が、`r` とその子の写しを `q` の bump の子の下に置く。86 集合にはこの形がない。接いだ行列の試験集合: `expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/graft3_matrices.txt`（標準形 4,793 個）。
  - 直す候補（エージェント QN の測定。接いだ行列の展開 32,000 個超で破れ 0。証明はしていない）: `VSmallRAll` の弱い形で `g ≤ pre` を `g ≤ pre + Ω_s` に替えたもの（`QVRAtW`、`V3AQNWeak.lean`）と、`C` を `pre + Ω_s ≤ C ≤ X` に制限した `FrameDom`。この上界を使う側（`V3RelRU.lean` の `relR_frameU`、`V3ShadowL.lean` の影の補題）が弱い形で足りるかは確かめていない。
  - 2 つの欄を読む宣言（2026-11-16、`draft_deps_vra.lean`、出力 `deps_vra.log`。ビルドの全宣言、root 997 個）: 射影 `vra` を値で使う宣言は 30 個、`fc` は 35 個。`VSmallRAll` を型に含む宣言は 78 個、`FrameClosed` は 299 個、`QVRAt` は 19 個、`FrameDom` は 30 個。`fc` を読むものに `V3Main.coreW`・`coreC` があり、`AQS.hK6_holds`（`c2-kids` の証明）は `coreW` を通るので、直したあとで確かめ直す必要がある。
  - エージェント Sib が、兄弟の比較を `Inv3V3` なしで述べ直した: `ASib.KW.hSibColV3_of_good_mono : HGood → HVMono → HSibColV3`（`V3ASibGood.lean`）、任意の不変条件についての `ASib.KW.hSibColV3_of_inv`（`V3ASibKW2.lean`）。これらは破れる欄に頼らない。
- 証明は `Std.exp` についての帰納法（`inv3V3_all`）。入力は `HDropV3`・`HFrameV3` と、`t = 0, 1, 2` の `ExpOutV3 t`。このディレクトリの子は、これらの入力と基底である。
- `M[0]`・`M[1]` と、最後の列が `(0,0,0)` の場合は `M` の接頭辞になる。これは `prefix_inv`（最後の列を除く補題と枠の補題から）で扱っている。
- 1 歩の入力は `StepCtx3 M ρ rk`（`Inv3V3` を持つ標準形 `M` と、その接頭辞の標準の付値）。1 歩の出力は `ExpOutV3 t`。
- `Inv3V3` の欄: `cons`、`good`（`Good3`: 値が標準形で、数える兄弟の `o` が減る）、`rank`、`vs`（`VSmallF`）、`fc`（`FrameClosed`）、`fo`（`FrameOT`）、`kd`、`td`、`ph`（`PH3cG`）、`fc3`、`vra`（`VSmallRAll`）、`adsx`、`aus`、`tp1`、`tplosx`、`tp1w`。
- 行列の構造だけの不変条件からは `Good3` は出ない。非標準形で破れる例がある。値の不変条件を帰納法で運ぶ必要がある。
- 以前の束 `Inv3V`・`Inv3V2` には偽の欄があった。欄を足す・変える前に、すべての集合で測る。伸ばした集合（1 列足したもの、形を接いだもの、展開した集合の `t = 2` の伸ばし）も含める。基本の集合で成り立ち、そこで偽だった欄が複数ある。
- 測定用の集合: `tmp/codex/inv3v3_inputs_sets_20261101.json` に 86 集合の一覧がある（SRO 未満の標準形 約 1970 万個）。`.pkl` は git に入れていない。
- 17 個の残りは、それぞれ、またはその以前の強い形が、これらの集合で失敗 0 と測定されている。そのうち 2 つは、集合の外の接いだ標準形で、そのままの形では偽である（`vra-qn-dom`、`qn-dom-f`。それぞれの README を見よ）。`c2-kids` は Lean で証明した。ほかは帰着済みか未証明（ツリーを見よ）。
