[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t1-qn-inputs

`t = 1`、`q ≠ r` の局所入力（`HQNInputsV3`）

Status: 🟡 帰着済み（まだ開いている補題から Lean で証明済み）

## Lemma

型 `t = 1` で `P_0(x) ≠ r` の段で、`o_M(r) = ψ_{v(r)}(br)` となる `br` に対し、束 `QnInputsV3 M ρ rk r L d0 br` が成り立つ。`q ≠ r` のエンジンの 7 個の入力 `inn`、`vlt`、`before`、`kids`、`window`、`rest`、`step` である。

`hQN_of_res` が、枠の補題 `HFrameV3` と、より狭い束 `HQNResV3`（6 欄: `wit`、`vlt`、`kids`、`window`、`rest`、`carry`）からこれを証明する。このディレクトリの子は `HQNResV3` の欄である。

Lean: `HQNInputsV3`、`QnInputsV3`（`V3T1V3.lean`）; `hQN_of_res`、`HQNResV3`、`QnResV3`、`QnWit`、`StepT1Carry`、`bad_before`、`climb`、`tpLoSXIn_of_wit`、`stepT1B_of_carry`（`V3AT1QnInn.lean`、名前空間 `Ytosk.AT1`）

## Tree

- 🚨 [qn-bad-calls](qn-bad-calls/README-ja.md) — 悪い呼び出しでの事実: 比較が破れる所の証人は悪い呼び出しである、`V < A`、`D` に入るバンプの孫は `r` 以後、窓の項は `◁ A`（`wit`、`vlt`、`kids`、`window`）
- 🚨 [qn-closure-frames](qn-closure-frames/README-ja.md) — `M[n]` で、悪い呼び出しの閉包の枠での 3 条件（`rest`、`ResT1Bv`）
- 🚨 [qn-carry](qn-carry/README-ja.md) — `M[n]` での、運ぶ 8 欄と根の順序（`carry`、`StepT1Carry`）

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
- この実行より前の実測。86 集合すべて（空でない 83 集合、19,687,193 行列、`q ≠ r` の源 4,384,740 個、`n = 2, 3`; `tmp/codex/inv3v3_frame_qn_full_20261101.jsonl`、測定 `tmp/codex/inv3v3_frame_qn_audit_20261101.py`）で、どの欄も失敗 0: `before`、`kids`、`vlt`、`window` は悪い呼び出し 173,021 個ずつ; `inn` は証人の対 346,042 個; `rest` は第 1 条件 304,711 件、第 2 条件 676,252 件、第 3 条件 0 件（前件が成り立たない）; `step` は `M[n]` での `Inv3V3` の 23 欄それぞれ（例: `vs` 304,387,097、`vra` 227,180,790、`rootP` 8,769,480）。
- 悪い呼び出しは接ぎ木の 3 集合 `graftQ1`、`graftQ2`、`graftQ3` にしか現れない（397 + 18,496 + 154,128 = 173,021 件）。残りの空でない 80 集合には悪い呼び出しも証人の対もない。そこでは欄 `inn`、`vlt`、`before`、`kids`、`window`、`rest` は空虚で、中身があるのは `step` だけである。
- この実行での実測（`probe_bad.py`、`probe_cand.py`、`probe_wit.py`; 記録 `*_cap6000.log`: 100 MB 未満の 79 集合それぞれの先頭 6,000 行列、352,927 行列、源 119,521 個）:
  - 候補とは、`v(i) ∈ D`、悪い形、`W_i = A` をみたす列 `i < x`（窓の条件なし）。候補は 10,133 個で、42 集合に現れる。どの候補でも: `i` の行 2 は 0 でない; `r = i + 2`; `i + 1` は `i` のバンプの子; `D` に入る `i` のバンプの孫は `r` だけ。
  - 悪い呼び出しは 5,620 個（すべて `graftQ1`、`graftQ2`）。どの悪い呼び出しでも: その行列の悪い呼び出しはそれ 1 個だけ; `V_i` は 1 項; 窓に入るのはちょうどその項; `V_i < A`; `V_i ◁ A`。
  - `QnWit`: 証人の対 11,240 個のすべてで、証人は悪い呼び出しである。`graftQ1`、`graftQ2` の全体（33,904 行列、`probe_wit_graftQ12_full.log`）: 証人の対 37,786 個、失敗 0。
- 偽の形（実測、`probe_cand_cap6000.log`）:
  - 「すべての候補で `V_i < A`」は偽: 候補 10,133 個のうち 330 個。最小: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,0,0)(7,1,1)(8,1,1)(9,0,0)(10,1,1)(11,1,0)(12,1,0)(13,0,0)(10,0,0)(2,1,0)(3,2,1)(4,2,1)(5,0,0)(6,1,1)(7,1,0)(8,1,0)`、`i = 19`、`r = 21`。したがって `vlt` には窓の条件が要り、`QnWit` をすべての候補についての主張に替えることはできない。
  - 「すべての候補で、`V_i` の項 `q < A` はどれも `q ◁ A`」は偽: 11,786 項のうち 3,183 項。最小: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,0)`、`i = 6`、`r = 8`。
- 古いエンジンの貼り合わせ（`glueZ`、`D` の上では値 `fsD(·, ζ)`）が真の評価になるのは、悪い呼び出しがないときちょうどである。段 `StepT1B` が与えるのは閉包の外での貼り合わせとの一致だけで、`o_{M[n-1]}(r) = ζ_{n-2}` も鎖の穴のデータ（`HoleData`）も与えない。運ぶ欄の古い生産者（`ExpStepT1At`）はこれらを仮定に取る。
