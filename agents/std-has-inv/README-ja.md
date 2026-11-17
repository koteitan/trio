[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# std-has-inv

標準形 `M`（`≠ SRO`、`≠ []`）は値の不変条件 `Inv3V3` を持ち、`eval(M[n]) < eval(M)`

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

標準形 `M`（`M ≠ SRO`、`M ≠ []`）には `Inv3V3 M ρ rk` となる `ρ`・`rk` がある。本当の展開（`n ≥ 2`、最後の列 `≠ (0,0,0)`）では、`Inv3V3 (M[n]) σ rkN` かつ `root (M[n]) σ < root M ρ` となる `σ`・`rkN` がある。

`inv3V3_res30` は、前半を順序保存の残り 17 個から証明している。その 17 個が、この部分木の未証明の葉である。

Lean: `inv3V3_all`, `ExpOutV3`, `StepCtx3`, `ctx3` (`V3MainV3.lean`), `Inv3V3` (`WfExQ1.lean`), `inv3V3_res30` (`V3InvRes.lean`)

## ツリー

- ✅ [base-has-inv](base-has-inv/README-ja.md) — `SRO[n]` は不変条件を持つ
- 🟡 [frame-holds](frame-holds/README-ja.md) — 段 `t = 1`、`q ≠ r` の枠の事実は、不変条件を持つすべての標準形で成り立つ（`HFrameV3`）
- 🟡 [drop-keeps-inv](drop-keeps-inv/README-ja.md) — 最後の列を除く補題の入力が、すべての標準形の最後の列で成り立つ（`HDropInputsV3`）
- 🟡 [expand-t0-keeps-inv](expand-t0-keeps-inv/README-ja.md) — 型 `t = 0` の展開は不変条件を保ち、値を下げる
- 🟡 [expand-t1-keeps-inv](expand-t1-keeps-inv/README-ja.md) — 型 `t = 1` の展開は不変条件を保ち、値を下げる
- 🟡 [expand-t2-keeps-inv](expand-t2-keeps-inv/README-ja.md) — 型 `t = 2` の展開は不変条件を保ち、値を下げる

## ポイント

- **2026-11-17 の状態: main の `Inv3V3` は直した形になった**（合流 `9859baef`）。欄 `vra` は自分の段で強く、その下では `g ≤ B + Ω_s`。欄 `fc` は `FrameDomW`（`FrameDom` を `C ≥ B + Ω_s` でだけ求める）。全体のビルドは緑で、最上位の定理の文は変わらない。下の反例 `N` が否定するのは前の強い欄だけで、`V3AQNCex.lean` と `V3AQNCexFC.lean` はそれを `VSmallRAllStrong` と `FrameClosedStrong` への反例として残している。直した不変条件への反例は知られていない: 接いだ行列の族ですべての欄が成り立つ（下のポイント）。同じ段で最上位の仮定を 2 つ変えた: `hVD` は、ただ 1 つの使う側が読む形 `VDomN` になった（`expand-t2-keeps-inv/t2-copy-frames/v-dom`）。`T2VRAQNDom` はもう仮定でない（`vra-qn-dom` は直した形で証明済み。最上位の定理は `translation_order_res31`・`translation_surj_res41`）。直した `hFD`（`FrameDomW` での `FDshAt`）は、接いだ族の書き換わる写しの枠 89,089 個で失敗 0（`probe_fdsh_graft.py`、`fdsh_graft.log`）。接いだ行列で偽だった種の束の欄 `qnDomF`（`T2SeedQNDomF`）は、`FrameDomW` のもとではいらない（`expand-t2-keeps-inv/t2-seed-frames/qn-dom-f`、証明済み。束 `SeedVFResV3R22`、最上位の定理 `translation_order_res32`・`translation_surj_res42`）。続けて欄 `pf.qr` と証明済みの `hK6` も除いた（`expand-t2-keeps-inv/t2-seed-frames/qr-no-switch`。最上位の定理 `translation_order_res33`・`translation_surj_res43`）。最上位の定理の仮定で、偽と分かっているものはない。
- **前の `Inv3V3` では、補題の第 1 文は偽だった**（2026-11-16。2026-11-15 のワークフローのエージェント QN が示し、取りまとめ役が確かめ直した）。`Ytosk.AQN.Cex.not_inv3V3`（`V3AQNCex.lean`）: 標準形の行列 `N` =
  `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,0)(4,3,1)(5,3,1)(6,1,0)(7,2,1)(8,2,0)(9,3,0)(4,3,1)`
  （33 列。`Std N` は SRO からの 152 回の展開を `decide` で計算。yaBMS でも標準形で SRO 未満）には、`Inv3V3` を満たす付値がない。破れる欄は `vra`（`VSmallRAll`、`not_vsmallRAll`）と `fc`（`FrameClosed`、`V3AQNCexFC.lean`）で、枠 `(4, 11)`、道の段 `0` で破れる。
  - 帰結: 17 個の順序の残りは同時には成り立たない（`Ytosk.AQN.Cex.res30_hyps_false`）。最上位の定理 `translation_order_res30` と `translation_surj_res39` の仮定は、すべて同時には満たせない。ツリーの 🟡 のうちこの補題に頼るものは、`Inv3V3` を直すまで、偽の主張からの含意である。
  - `N` は、場合 qn の標準形の 26 列の `M` の `M[2]` の接頭辞である。形は接ぎ木で、悪い根が `r` より上にある `t = 1` の展開が、`r` とその子の写しを `q` の bump の子の下に置く。86 集合にはこの形がない。接いだ行列の試験集合: `expand-t2-keeps-inv/t2-seed-frames/qn-dom-f/graft3_matrices.txt`（標準形 4,793 個）。
  - 直す候補（エージェント QN の測定。接いだ行列の展開 32,000 個超で破れ 0。証明はしていない）: `VSmallRAll` の弱い形で `g ≤ pre` を `g ≤ pre + Ω_s` に替えたもの（`QVRAtW`、`V3AQNWeak.lean`）と、`C` を `pre + Ω_s ≤ C ≤ X` に制限した `FrameDom`。この上界を使う側（`V3RelRU.lean` の `relR_frameU`、`V3ShadowL.lean` の影の補題）が弱い形で足りるかは確かめていない。
  - 2 つの欄を読む宣言（2026-11-16、`draft_deps_vra.lean`、出力 `deps_vra.log`。ビルドの全宣言、root 997 個）: 射影 `vra` を値で使う宣言は 30 個、`fc` は 35 個。`VSmallRAll` を型に含む宣言は 78 個、`FrameClosed` は 299 個、`QVRAt` は 19 個、`FrameDom` は 30 個。`fc` を読むものに `V3Main.coreW`・`coreC` があり、`AQS.hK6_holds`（`c2-kids` の証明）は `coreW` を通るので、直したあとで確かめ直す必要がある。
  - `vra` の修理（ブランチ `inv-repair`、作業ツリー `tmp/inv/wt`。Lean の作業は codex、確認は取りまとめ役）: `VSmallRAll` の一族（`VSmallRAll`・`VSmallRA`・`VSmallRS`・`VSmallRP`・`QVRAt`）の第 2 の選択肢は `g ≤ B ∨ (u ≠ a ∧ g ≤ app B Ω_s)`。自分の段では強く、それより下で弱い。使う側は `InvW.alt2_le_app` と `V3InvWTerm.lean` で「`g` は新しい状態より小さい」を出す。最上位のモジュールは文を変えずにビルドできる。全体のビルドで失敗するのは `V3ACpFCopyEsc3` だけ（修理中）。`V3AQNCex.lean` は古い強い欄（`VSmallRAllStrong`）の反例の記録になり、古い不変条件についての空虚さの定理（`not_inv3V3`・`res30_hyps_false`・`V3ASibVacuous.lean`）はそのブランチで除いた。
  - `fc` の修理: `vra` ほど直接ではない。`prel_tn_dom`（`V3NodeLhd.lean`）は、`c′ = ψ_{s′}(y′)` を新しい子として、`B + c′ < C ≤ H s y` のすべての `C` で `FrameDom a B s (H s y)` を使う。弱い形（`C ≥ B + Ω_s` だけ）では、`s′ < s` のとき範囲 `B + c′ < C < B + Ω_s` が残る。そこでは、`c′ ◁ ψ_s(y)` を `Ω_s` で使って得た `s` の成分 `w` を `C` で抑えている。反例の成分 `B + Ω_ω` はこの種類である。この範囲は落とすときに実際に起き、そこで要る抑えは成り立つ: `probe_fd_gap.py`（`fd_gap.log`、同じ 334,941 回の落とす操作）で、古い子が書き換わり新しい子が書き換わらない枠が 70,579 個、そのうち `s′ < s` が 21,605 個あり、そのすべてで `(B + c′, H s y]` での `FrameDom` と、弱い `FrameDom`（`C ≥ B + Ω_s`）が成り立つ。この範囲には `FrameDom` が要らない（紙の上。Lean はまだ）: `lt` は辞書式で `app (psi a b c) x = psi a b (app c x)` なので、`app B c′ < C ≤ app B Ω_s` なら `C = app B γ`、`c′ < γ ≤ Ω_s`（`B` についての帰納法）。すると `B` の成分は `C` の成分であり、`c′` の成分は、`γ ≤ Ω_s ≤ ψ_s(y)` での `c′ ◁ ψ_s(y)` によって `comps u γ ⊆ comps u C` で抑えられる。したがって `fc` は弱い形にでき、`B + Ω_s` より下の範囲はこの議論で埋まる。Lean（main）: `InvW.app_between`（`V3InvWTerm2.lean`）と `prel_tn_domW`（`V3InvWNode.lean`）。`prel_tn_domW` は、`FrameDom` の代わりに `FrameDomW`（`C ≥ app B Ω_s` でだけの `FrameDom`）を取る `prel_tn_dom` で、緑。ブランチ `inv-repair-fc`（作業ツリー `tmp/inv/wt2`）で済んだこと: `FrameClosed`・`TailCl`・`QFC` と fd-shift の主張（`FDsh`・`FDshAt`・`FDCopyAt`）は `FrameDomW` を使う。`prel_tn_dom`・`drop_child_lhdD`・`node_lhdD`・`lhdE_tt_sameS`（範囲は `H s y′ > B + Ω_s` より上）・`lhdE_frame_leaf`・`s1_core`・`frameDom_drop` は `FrameDomW` を取る。作る側には `FrameDom.toW` を付けた。そこで残っていること: 写しのずらしで `FrameDomW` を運ぶこと（`frameDom_sh_root`・`frameDom_sh_KAG`）。古い橋は強い形（`FDshAtStrong`）しか示さず、`V3TopT2B`・`WfT2R2` がまだそれを使う。考え: 下の点を `max(B, Ω_s)` の代わりに `app B Ω_s` にする。`sh` はそれを `app (sh B) Ω_{shf s}` に写す。
  - 落とす補題の結論 `PO` は、接いだ行列で成り立つ（`probe_po_graft.py`、`po_graft.log`）: `graft3_matrices.txt` の 4,793 個、その `M[2]`・`M[3]`、`M[2]` のすべての接頭辞で最後の列を落とす 334,941 回（13,334,743 列）のすべてで、`PO`（弱い選択肢つき、正確に判定）と `v_T(i) ≤ v_P(i)` が成り立つ。偽なのは運んでいる不変条件で、落とす関係ではない。
  - 欄 `vs`（`VSmallF`）は破れていない: 今の（強い）形で、接いだ行列の族 334,941 個のすべてで成り立つ（`probe_vsf_graft.py`、`vsf_graft.log`。成分 9,249,503 個）。自分の段 `u = v(k)` では `VSmallRAll` の一族の第 3 の選択肢が空になり、上界は `VSmallF` の場合になる。だから弱めるのは自分の段より下だけでよく、第 2 の選択肢は `g ≤ B ∨ (u ≠ a ∧ g ≤ app B Ω_s)` にする。
  - 直した 2 つの欄は、接いだ行列の族全体で成り立つ（`probe_newfields_graft.py`、`newfields_graft.log`。M、M[2]、M[3]、M[2] の接頭辞の 334,941 個、書き換わる枠 2,752,136 個）: 新しい `vra`（自分の段で強く、下で弱い）と新しい `fc`（`FrameDomW`）の失敗は 0。古い強い形はそれぞれ 54,203 個と 69,331 個の行列で破れる。`make_graft_family.py` は、集合を読む測定器のために、この族を `.pkl` に書く（相異なる行列 162,926 個。ファイルは `tmp/inv/` に置き、git には入れない）。
  - `HFrameV3` の使われる欄も、接いだ行列の族で成り立つ（`frame-holds/probe_fields.py` を `LIVEONLY=1` で 162,926 個に。`fields_graft.log`）: `adsx` 88,283 件、`aus` 11,713 件、`tplosx` 318,648 件、`tp1` 276,429 件、`leaf` 9,366 件で失敗 0。すべての欄: `tmp/wf/WfInvX/audit.py`（`Inv3V2` の各欄と構造の不変条件を Lean の形で）を 162,926 個に（`audit_graft.log`）。39 欄のうち破れるのは古い強い `fc`（失敗 69,331）と `vra`（72,861）だけで、`good`・`rank`・`vs`・`fo`・`kd`・`td`・`ph`・`fc3` と枠の欄は失敗 0。したがってこの族では、直した不変条件が成り立つ。落とす補題の 5 つの入力もそこで成り立つ（`drop-keeps-inv/probe_inputs.py` を `run_drop_inputs_graft.py` 経由で。`drop_inputs_graft.log`）: `hard` 346,358 件、`vst` 437,659 件、`ab` 8,421 件（うち 2,082 件は弱い選択肢で）、`ua` 33,234 件で失敗 0。まだ測っていないもの: 1 歩の残り（`expand-t0/t1/t2-keeps-inv` の未証明の葉）。
  - **残り `hVD`（`VDomU`、葉 `v-dom`）は、接いだ行列の族で偽である**。弱い形でも同じ: `probe_vdu_graft.py`（`vdu_graft.log`）で、`M[n − 1]`（`n = 2, 3`）の写しの枠の成分 2,645,323 個のうち 476 個で破れる。弱い形（`g ≤ sh B` の代わりに `g ≤ app (sh B) Ω_{s′}`）も同じ 476 個で破れる。最小の行列は 29 列の `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,1)(7,0,0)(8,1,1)(3,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,0,0)(12,1,1)(7,1,0)(3,2,1)`、`n = 2`、枠 `(5, 12)`（エージェント QN が先に見つけた）。直した不変条件はこの族で成り立つので、`hVD` を置き換えるまで、最上位の仮定はまた同時には満たせない。`VDomU` は、新しい `vra` の写しの枠での十分条件にすぎない（新しい `vra` はそこで成り立つ）。しかも写しの枠が書き換わらない所も含めて、すべての枠と段で求めている。
  - 計画のステップ 3 の最初の測定（2026-11-17。`probe_others_graft.py`、`others_graft.log`: `tmp/claude` と `tools` の probe `measure_rest86`・`measure_hn86`・`measure_esc2`・`measure_strict`・`measure_canon86`・`measure_noswitch4b`・`probe_t2vrak`・`measure_sibv` を、接いだ族の 162,926 個すべてで）。今の最上位の仮定に当たる数は、すべて失敗 0: `T2VRASeedC` 32,236 件、`T2VRACopyEsc` 10,680 件、`KAG2P`（`KA` 424,097 件、前の強い形の `KG` 421,148 件）、`T2VRAPre` 3,044,774 件、葉の条件 `TP1LeafG` 9,366 件と `TP1WLeafG` 8,126 件、`measure_strict` の種の欄（5,806 件と 7,738 件）、兄弟の比較（逆向きの組なし）。失敗のある数は、どれももう仮定でない前の形: `Seed` 3,886 と `QNDom` 1,943（種の枠での前の強い `QVRAt`、`T2VRAQNDom`）、`VDK` 1,017（前の `hVD`、`CopyVDomK`）、`VD` 25,338（`VDomF`）。同じ日の 2 回目: `T2BelowAtV3U2`（`expand-t2-keeps-inv/t2-below`: C1・C2・qn・qr・sv の場合の欄ごとの `probe_rel`、`probe_abs`、`probe_svfs`。`t2below_graft.log`）と、段 `t = 0`・`t = 1`（`t0-seeds/resid.py`、`t0-absorb/absorb.py`、`t1-qr-inputs/probe_qr.py`、`t1-qn-inputs/probe_upgr.py`。`t01_graft.log`: `t = 0` の段 9,932 個で S2 の場合 5,050 個・S3 の場合 425 個、`T0BumpMono` は列 592,488 個。`t = 1`、`q = r` の源 9,945 個で、`ua` は 2,728 件すべて強い形で成り立ち、`FStep` は 263,570 件すべてで証人がある。`QnUpgR` は 4,443 件）: 失敗 0。`T2C2RootRel4`（`c2-q-frame`）は前に C2 の接ぎ木で測った。だから接いだ族で、測った最上位の仮定はどれも破れない。
  - エージェント Sib が、兄弟の比較を `Inv3V3` なしで述べ直した: `ASib.KW.hSibColV3_of_good_mono : HGood → HVMono → HSibColV3`（`V3ASibGood.lean`）、任意の不変条件についての `ASib.KW.hSibColV3_of_inv`（`V3ASibKW2.lean`）。これらは破れる欄に頼らない。
- 証明は `Std.exp` についての帰納法（`inv3V3_all`）。入力は `HDropV3`・`HFrameV3` と、`t = 0, 1, 2` の `ExpOutV3 t`。このディレクトリの子は、これらの入力と基底である。
- `M[0]`・`M[1]` と、最後の列が `(0,0,0)` の場合は `M` の接頭辞になる。これは `prefix_inv`（最後の列を除く補題と枠の補題から）で扱っている。
- 1 歩の入力は `StepCtx3 M ρ rk`（`Inv3V3` を持つ標準形 `M` と、その接頭辞の標準の付値）。1 歩の出力は `ExpOutV3 t`。
- `Inv3V3` の欄: `cons`、`good`（`Good3`: 値が標準形で、数える兄弟の `o` が減る）、`rank`、`vs`（`VSmallF`）、`fc`（`FrameClosed`）、`fo`（`FrameOT`）、`kd`、`td`、`ph`（`PH3cG`）、`fc3`、`vra`（`VSmallRAll`）、`adsx`、`aus`、`tp1`、`tplosx`、`tp1w`。
- 行列の構造だけの不変条件からは `Good3` は出ない。非標準形で破れる例がある。値の不変条件を帰納法で運ぶ必要がある。
- 以前の束 `Inv3V`・`Inv3V2` には偽の欄があった。欄を足す・変える前に、すべての集合で測る。伸ばした集合（1 列足したもの、形を接いだもの、展開した集合の `t = 2` の伸ばし）も含める。基本の集合で成り立ち、そこで偽だった欄が複数ある。
- 測定用の集合: `tmp/codex/inv3v3_inputs_sets_20261101.json` に 86 集合の一覧がある（SRO 未満の標準形 約 1970 万個）。`.pkl` は git に入れていない。
- 17 個の残りは、それぞれ、またはその以前の強い形が、これらの集合で失敗 0 と測定されている。そのうち 2 つは、集合の外の接いだ標準形で、そのままの形では偽である（`vra-qn-dom`、`qn-dom-f`。それぞれの README を見よ）。`c2-kids` は Lean で証明した。ほかは帰着済みか未証明（ツリーを見よ）。
