[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t1-qn-inputs

`t = 1`、`q ≠ r` の局所入力（`HQNInputsV3`）

Status: 🟡 帰着済み（まだ開いている補題から Lean で証明済み）

## Lemma

型 `t = 1` で `P_0(x) ≠ r` の段で、`o_M(r) = ψ_{v(r)}(br)` となる `br` に対し、束 `QnInputsV3 M ρ rk r L d0 br` が成り立つ。`q ≠ r` のエンジンの 7 個の入力 `inn`、`vlt`、`before`、`kids`、`window`、`rest`、`step` である。

`hQN_of_res7` が、枠の補題 `HFrameV3` と、より狭い束 `HQNRes7V3` からこれを証明する。`HQNRes7V3` の欄は 2 つである:

- `upgR`（`QnUpgR`）。`D` の `v` の呼び出しでバンプ項が `o(r)` のものがあるときだけ求める: `o(P_0 r)` が `D` に入って `o(r)` に等しいなら、`r` は `P_0(r)` へ上げる。
- `bad`。種の段に悪い呼び出しがあるときだけ求める: 3 欄 `window`、`rest`、`carry`（欄 `vlt` は証明済み、`bad_vlt`）。

このディレクトリの子はこれらの欄である。種の段に悪い呼び出しがない行列では、残るのは `upgR` だけである。`upgR` は、標準形のすべての枠についての主張（`KeepUpg`、`qn-upg-parent` の子; `hQN_of_keep`）から出る。

Lean: `HQNInputsV3`、`QnInputsV3`（`V3T1V3.lean`）; `hQN_of_res`、`HQNResV3`、`QnWit`、`StepT1Carry`、`bad_before`、`climb`、`tpLoSXIn_of_wit`、`stepT1B_of_carry`（`V3AT1QnInn.lean`）; `hQN_of_res2`、`qn_setup`、`qn_chain_o_r`、`bad_seed`、`qn_glue`、`qn_chain_fm`、`carry_clean`（`V3AT1QnCarry.lean`）; `hQN_of_res3`、`hQN_of_res4`、`QnWitV`、`cand_e2`、`cand_before`、`qnWit_of_V`、`qnWitV_of_A`（`V3AT1QnWit.lean`）; `hQN_of_res6`、`HQNRes6V3`、`QnRes6V3`、`QnBadRes`、`QnUpgR`、`cand_kid_o`、`o_eq_parent`、`wcand_grand`、`wcand_unique`、`kids_of_upgR`、`upg_chain_bump`、`wit_core`、`qnWitV_of_upgR`、`rest_clean`（`V3AT1QnKids.lean`）; `qnInputs_of_res6`、`qnInputs_of_noCand`、`qnInputs_of_clean`、`expOut1_of_res6`（`V3AT1QnSrc.lean`）; 名前空間 `Ytosk.AT1`; `KeepUpg`、`HKeepUpg`、`HQNBadV3`、`qnUpgR_of_keep`、`hQN_of_keep`、`EqUpg`、`HEqUpg`、`qnUpgR_of_eq`、`hQN_of_eq`、`keep_of_eq`、`eq_of_keep`（`V3AT1QnKeep.lean`）; `bad_vlt_seed`、`bad_vlt`、`HQNRes7V3`、`HQNBad7V3`、`hQN_of_res7`、`hQN_of_keep7`、`hQN_of_eq7`（`V3AT1QnVlt.lean`）

## Tree

- 🟡 [qn-upg-parent](qn-upg-parent/README-ja.md) — `D` の `v` の呼び出しでバンプ項が `o(r)` のものがあり、`o(P_0 r)` が `D` に入って `o(r)` に等しいなら、`r` は `P_0(r)` へ上げる（`upgR`、`QnUpgR`）
- 🚨 [qn-bad-calls](qn-bad-calls/README-ja.md) — 種の段に悪い呼び出しがあるとき: 悪い呼び出しでの窓の項は `◁ A`（`window`）
- 🚨 [qn-closure-frames](qn-closure-frames/README-ja.md) — 種の段に悪い呼び出しがあるとき: `M[n]` で、悪い呼び出しの閉包の枠での 3 条件（`rest`、`ResT1Bv`）
- 🚨 [qn-carry](qn-carry/README-ja.md) — 種の段に悪い呼び出しがあるとき: `M[n]` での、運ぶ 8 欄と根の順序（`carry`、`StepT1Carry`）

依存（子ではない）: [frame-holds](../../frame-holds/README-ja.md)

## Points

- 記法。`x = r + L` は最後の列、`A = o(r) = ψ_μ(br)`、`μ = v(r)`、`seed = o_{M.take x}(r)`、`ζ_m = gamS μ br seed m`（`ζ_0 = seed`、`ζ_{m+1} = ψ_μ(br[ζ_m])`）。`V_i = v(P_1(i))`。`W_i = bumpW M ρ i` は `i` のバンプ項。`D` は `o(x)` に依存する呼び出しの集合（`DepX M x`）。
- 列 `i < x` が `ζ` での悪い呼び出し（`BadSet M x ρ r ζ i`）であるとは: `v(i) ∈ D`、`i` が悪い形（`BadShape1`: `P_0(i) = P_1(i) = m`、`i` に数える子がない、`i` は `m` の最後の数える子、`i` へ上げる列がない）、`i` の行 1・行 2 が 0 でない、`W_i = A`、`V_i` のある項 `q` が窓 `A[ζ] ≤ q < A` に入る。悪い呼び出しの閉包は `DepXB M (BadSet …)`。
- 7 欄と、それを使う場所（`V3QNCarrierV3.lean`、`WfQnA13`〜`WfQnA18` を読んだ結果）:

  | 欄 | 主張 | 使う場所 |
  |---|---|---|
  | `inn` | 各 `ζ_m` での `TPLoSXIn`: `D` の呼び出し `c` で、低い部分の比較が `ζ_m` で破れ、`TPLoSX` の証人 `i` があるなら、`c` は悪い呼び出しの閉包に入る | `WfQnH3.tplB_of_tpLoSX`（不変条件の欄 `tplosx` を閉包の外での比較に変える。`vlocal_t1_atXB` と `bump_naB` が使う） |
  | `vlt` | 悪い呼び出しで `V_i < A` | `WfQnA15.resT1B_of` → `WfQnA3.seed_bad_t1`（悪い葉での `◁` の種） |
  | `before` | 悪い呼び出しは `r` より前 | `WfQnA17.db_lt_r`、`hrB_of`、`hnest_of`（閉包は `r` より前、`o(r)` は閉包の外、悪い呼び出しは入れ子にならない） |
  | `kids` | 悪い呼び出しの、`D` に入るバンプの孫は `r` 以後 | `WfQnA17.hnest_of` |
  | `window` | 悪い呼び出しで、`V_i` の項 `q` が `A[ζ_m] ≤ q < A` なら `q ◁ A` | `WfQnA15.resT1B_of` → `seed_bad_t1` |
  | `rest` | `ResT1Bv`: `M[n]` の真の評価について、閉包の枠での 3 条件 | `WfQnA15.resT1B_of` → `WfQnA8.ResT1B` → `WfQnA3.engine_t1B` |
  | `step` | `StepT1B PnV3`: `M[n-1]` の `Inv3V3` と、評価が閉包の外で貼り合わせに等しいことから、`M[n]` の真の評価が `Inv3V3`（23 欄）を持つ | `WfQnA8.t1_chainB`（`n` に沿って運ぶ性質） |

- `V3AT1QnInn.lean` で証明済み（緑、公理は `propext`、`Classical.choice`、`Quot.sound`）:
  - `bad_before`: 欄 `before`。開いた仮定なし。`i = r` は `v(r) ∉ D`（`not_depX_v_r1`）で除く。`r < i` は、`r` より後の `D` の値の共終数が `Ω_{μ+1}`（`t1_cof0`）であるのに、`v(i) = V_i + A` の共終数は `A = ψ_μ(br)` の共終数 `ω` である（`cof br = Ω_{μ+1}` は `hcb_of_cof`）ことで除く。
  - `tpLoSXIn_of_wit`: 欄 `inn` を、`QnWit`（`TPLoSXIn` の証人 `i` 自身が悪い呼び出しである）、`before`、`kids` から出す。閉包の主張は補題 `climb` である: `x` は悪い呼び出し `i` の行 0 の真の子孫（`i < r ≤ k` で、`k` は `i` の孫）; 依存が `i` の部分木を出るのは `o(i) → o(P_0(i))` だけで、`o(i)` には `v(i)` からしか届かない。`i` に数える子がなく、`i` は親のバンプの子でなく、`i` は上げない（`i` の行 2 が 0 でない）からである。よって `i` の部分木の外の `D` の呼び出しはすべて閉包に入る。
  - `stepT1B_of_carry`: 欄 `step` を、`StepT1Carry`（`M[n]` での `CarryV3` の 8 欄と `RootP`）と `HFrameV3` から出す。`cons`、`good` は段の仮定、`rank` は `rk_gexp_t1`、`rootS` は `rootS_of_good`、枠の 8 欄と `tp1`、`tp1w` は、`M[n]` が標準形なので `HFrameV3` から出る（`frameAtN_of_glob`）。
  - `hQN_of_res`: `HFrameV3 → HQNResV3 → HQNInputsV3`。
- `V3AT1QnCarry.lean` で証明済み（緑、公理は同じ）: 種の段 `ζ_0` に悪い呼び出しがないときの欄 `carry`。
  - `qn_setup`: 古いエンジンの穴のデータ（`HoleData`）を段の文脈だけから作る（`WfQnH3.hole0`、`hcb_of_cof`、`base_seed`、`seedOK_of_lhd_top`）。
  - `qn_chain_o_r`: `M[n]` のどの評価も `o(r) = ζ_{n-1}`、`v(r) = v_M(r)`、`Good3` をみたす。段 `StepT1B` はこれらを与えないので、エンジン `t1_main_vlocSX3` を、この主張を運ぶ性質にしてもう一度走らせる。`o(r)` は閉包の外（`hrB_of`）なので、貼り合わせの値 `fsD(o(r), ζ_{n-2}) = ζ_{n-1}` に等しい。評価の一意性（`cons_unique`）で任意の評価に移す。
  - `bad_seed`: `ζ_m` での悪い呼び出しは `ζ_0` での悪い呼び出しである（添字が大きくなると窓 `[A[ζ], A)` は狭くなる: `fsD_mono_eta`、`gamS_mono`）。よって種に悪い呼び出しがなければ、閉包はどの段でも空で、`M[n]` の評価はすべての列で古いエンジンの貼り合わせ `glueZ` に等しい（`qn_glue`）。
  - `qn_chain_fm`: `M[n]` のどの評価も `FrameMapT1` をみたす（エンジンの 3 回目の実行。基底は `frameMapT1_takeG3` で、その 2 つの仮定は `q ≠ r` では空虚）。
  - `carry_clean`: 貼り合わせの上では古い生産者が使える（`expStep_frameClosed_t1S`、`expStep_frameOT_t1`、`expStep_bumpDec_t1`、`expStep_rootP_t1`、`G.expStep_ph3c_t1S`、`G.expStep_fc3_t1S`、`expStep_frameMapT1` と `vsmallRAll_of_mapT1`、`expStep_vsmallFS`）。9 個の連言は合同で評価に移る。`expStep_vsmallFS` の残り `VSFRes` は、`vsf_frameS` と `PassRootRes` から出る。`PassRootRes` は標準形では定理である（`passRootRes_of_S1`、`s1Std`）。この場合に残りはない。
  - `hQN_of_res2`: `HFrameV3 → HQNRes2V3 → HQNInputsV3`。
- `V3AT1QnWit.lean` で証明済み（緑、公理は同じ）: 証人の残り `QnWit` を局所的な形にしたもの。
  - `cand_e2`: 候補はバンプの列である（行 2 が 0 でない）。そうでなければ `i + 1` へ上げる葉で、バンプ項は `ω` になるが、`cof br = Ω_{μ+1}` である。`cand_before`: 候補は `r` より前にある（`bad_before` の証明は窓も悪い形も使っていない）。
  - `qnWit_of_V`: `QnWit` を `QnWitV`（「証人で `V_i < A`」）から出す。`WfQnA19.witness_bad` による。
  - `qnWitV_of_A`: `c = P_0(i)` のとき `QnWitV` は成り立つ: このとき `o(c)` の添字 `s` は `V_i` で、`o(c)` の引数に `Ω_{s+1}` 未満の部分がなく最後が `Ω_a` なので `s < a = A`（`last_ge_of_lo_z`）。残り `QnWitA` は、`P_0(i)` の真の祖先 `c` での `QnWitV` である。
  - `hQN_of_res4`: `HFrameV3 → HQNRes4V3 → HQNInputsV3`。
- `V3AT1QnKids.lean` で証明済み（緑、公理は同じ）: 欄 `inn` と `kids` を 1 つの残り `QnUpgR` から出す。種に悪い呼び出しがないときの欄 `rest`。
  - `cand_kid_o`: `i` のバンプ項が `o(r)` なら、`i` のバンプの子の最後の子 `k` は `o(k) = o(r)`。`o(r) = ψ_μ(br)` は `ω^·` の不動点（`seed_fix`。`br` の項はどれも `≥ Ω_{μ+1}`、`allGe_of_cof_big`）、`ω^·` は標準形の上で狭義単調（`omega_lt_omega`）、1 項である和はその最後の項に等しい。
  - `o_eq_parent`、`wcand_grand`、`wcand_unique`、`kids_of_upgR`、`upg_chain_bump`、`wit_core`、`qnWitV_of_upgR`: `qn-upg-parent` を見よ。
  - `rest_clean`: 種に悪い呼び出しがなければ閉包はどの段でも空なので、`rest` は空虚である。
  - `hQN_of_res6`: `HFrameV3 → HQNRes6V3 → HQNInputsV3`。
- `V3AT1QnSrc.lean` で証明済み（緑、公理は同じ）: 同じ主張を 1 つの源について述べたもの。`qnInputs_of_noCand`: `D` の `v` の呼び出しでバンプ項が `o(r)` のものがなければ、その源で `QnInputsV3` が `HFrameV3` だけから成り立つ。`qnInputs_of_clean`: 種に悪い呼び出しがなければ、`HFrameV3` と `QnUpgR` から。`expOut1_of_res6`: 段 `ExpOutV3 1` を `HFrameV3`、`HQRInputsStepV3`、`HQNRes6V3` から。
- `V3AT1QnKeep.lean` で証明済み（緑、公理は同じ）: `qnUpgR_of_keep`: `KeepUpg` から `QnUpgR`（`KeepUpg`: `i` の数える子 `c` が `o(c) = ψ_{v(i)}(y)`、`y ≠ 0`、`c` の前の状態が `y` より小さく、`y` に `Ω_{v(i)+1}` より小さい項がないなら、`c` は `i` へ上げる）。`hQN_of_keep`: `HFrameV3 → HKeepUpg → HQNBadV3 → HQNInputsV3`。`HQNBadV3` は欄 `bad` だけである。`qnUpgR_of_eq`、`hQN_of_eq`: 同じことを `EqUpg`（親と同じ `o` の値を持つ数える子は、親へ上げる）から。`keep_of_eq`、`eq_of_keep`: 最後の数える子では、`KeepUpg` の仮定と `EqUpg` の仮定は同じである。`KeepUpg` と `EqUpg` は `upgR` より強い。すべての枠での実測（例外 0）と、監査した不変条件を満たしながらこれらを破る標準形でない行列は、`qn-upg-parent/keep-upg` にある。
- `V3AT1QnVlt.lean` で証明済み（緑、公理は同じ）: 欄 `vlt`。開いた仮定なし（`bad_vlt`）。不変条件の欄 `tplosx` を、悪い呼び出し `i` の列 `m = P_0(i)` に使う: `o(i) = Ω_{v(i)}` で、`i` は `m` の最後の数える子なので、`o(m)` の引数は `Ω_a`（`a = v(i) = V_i + A`）で終わり、`Ω_{v(m)+1}` より小さい部分を持たない。`tplosx` の 1 番目の場合は `a[seed] > v(m)` を言うが、`V_i = v(m)` の窓の項 `q` から `a[seed] ≤ v(m)` が出るので成り立たない（`add_prefix`、`fsD_app`）。2 番目の場合は `a` がバンプ項 `A` であることを言うので、`V_i + A = A`、したがって `V_i < A`（`lt_of_add_absorb`）。`hQN_of_res7`: `HFrameV3 → HQNRes7V3 → HQNInputsV3`。`hQN_of_keep7`、`hQN_of_eq7`: 欄 `upgR` の代わりに `HKeepUpg` または `HEqUpg` を使う形。
- この実行より前の実測。86 集合すべて（空でない 83 集合、19,687,193 行列、`q ≠ r` の源 4,384,740 個、`n = 2, 3`; `tmp/codex/inv3v3_frame_qn_full_20261101.jsonl`、測定 `tmp/codex/inv3v3_frame_qn_audit_20261101.py`）で、どの欄も失敗 0: `before`、`kids`、`vlt`、`window` は悪い呼び出し 173,021 個ずつ; `inn` は証人の対 346,042 個; `rest` は第 1 条件 304,711 件、第 2 条件 676,252 件、第 3 条件 0 件（前件が成り立たない）; `step` は `M[n]` での `Inv3V3` の 23 欄それぞれ（例: `vs` 304,387,097、`vra` 227,180,790、`rootP` 8,769,480）。
- 悪い呼び出しは接ぎ木の 3 集合 `graftQ1`、`graftQ2`、`graftQ3` にしか現れない（397 + 18,496 + 154,128 = 173,021 件）。残りの空でない 80 集合には悪い呼び出しも証人の対もない。そこでは欄 `vlt`、`kids`、`window` は空虚で、`before`、`rest`、`step` は証明済み（`bad_before`、`rest_clean`、`carry_clean`）、`inn` は「証人の対が存在しない」という主張になる（残り `upgR` から出る）。
- 源の 3 つの場合と、この実行の上限つき標本での個数（源 119,521 個; `probe_wcand_cap6000.log`、`probe_vsf_cap6000.log`）:
  - `D` の `v` の呼び出しでバンプ項が `o(r)` のものがない: 源 102,837 個。`HQNInputsV3` は `HFrameV3` だけから出る。
  - そういう呼び出しがあり（高々 1 個）、種に悪い呼び出しがない: 源 13,251 個。残り `upgR` が要る。
  - 種に悪い呼び出しがある: 源 3,433 個、すべて `graftQ1`、`graftQ2`。`bad` の 3 欄も要る。
- この実行での実測（`probe_bad.py`、`probe_cand.py`、`probe_wit.py`; 記録 `*_cap6000.log`: 100 MB 未満の 79 集合それぞれの先頭 6,000 行列、352,927 行列、源 119,521 個）:
  - 候補とは、`v(i) ∈ D`、悪い形、`W_i = A` をみたす列 `i < x`（窓の条件なし）。候補は 10,133 個で、42 集合に現れる。どの候補でも: `i` の行 2 は 0 でない; `r = i + 2`; `i + 1` は `i` のバンプの子; `D` に入る `i` のバンプの孫は `r` だけ。
  - 悪い呼び出しは 5,620 個（すべて `graftQ1`、`graftQ2`）。どの悪い呼び出しでも: その行列の悪い呼び出しはそれ 1 個だけ; `V_i` は 1 項; 窓に入るのはちょうどその項; `V_i < A`; `V_i ◁ A`。
  - `QnWit`: 証人の対 11,240 個のすべてで、証人は悪い呼び出しである。`graftQ1`、`graftQ2`、`graftQ3` の全体（249,554 行列、`probe_wit_graftQ12_full.log`、`probe_wit_graftQ3_full.log`）: 証人の対 346,042 個（監査と同じ数）のすべてで、証人は悪い呼び出しで `V_i < A`。対の半分は `c = P_0(i)`、残りの半分は `c` が `P_0(i)` の真の祖先で `v(c) = v(P_0(i))`。
- 偽の形（実測、`probe_cand_cap6000.log`）:
  - 「すべての候補で `V_i < A`」は偽: 候補 10,133 個のうち 330 個。最小: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,0,0)(7,1,1)(8,1,1)(9,0,0)(10,1,1)(11,1,0)(12,1,0)(13,0,0)(10,0,0)(2,1,0)(3,2,1)(4,2,1)(5,0,0)(6,1,1)(7,1,0)(8,1,0)`、`i = 19`、`r = 21`。したがって `vlt` には窓の条件が要り、`QnWit` をすべての候補についての主張に替えることはできない。
  - 「すべての候補で、`V_i` の項 `q < A` はどれも `q ◁ A`」は偽: 11,786 項のうち 3,183 項。最小: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,0)`、`i = 6`、`r = 8`。
- 悪い呼び出しがない場合の確認（`probe_vsf.py`、`probe_vsf_cap6000.log`、同じ上限つき標本）: 種に悪い呼び出しのない源 116,088 個、ある源 3,433 個（すべて `graftQ1`、`graftQ2`）。変化した `D` の子での `VSmallF` の条件（古い残り `VSFRes`。前者の場合は今は証明済み）は、枠 301,194 + 16,496 件のすべてで成り立つ。
- 段 `StepT1B` が与えるのは閉包の外での貼り合わせとの一致だけで、`o_{M[n-1]}(r) = ζ_{n-2}` も、任意の評価の `Good3` も与えない。これらは、運ぶ性質を替えてエンジンをもう一度走らせて得た（`qn_chain_o_r`）。同じ手で、標準の評価についての他の事実も段に渡せる。
