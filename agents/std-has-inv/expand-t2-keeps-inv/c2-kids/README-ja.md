[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-kids

C2 の場合: `M[n]` での `r` の数える子の値（`C2Kids6`）

状態: ✅ 証明済み

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`、`CL M r = Lc0 ++ [c0]`、形 `C2Len1 M q c0` でないとき:

1. `c0 − 1` が `c0` へ上げるなら、すべての `d ∈ Lc0` で `o_N(d) = o_M(d)`
2. `c0` が `M` で数える子を持ち、`o_N(c0) = ψ_s(y)`、`y ≠ 0` なら、`o_M(c0) = ψ_s(yM)` で `y ≤ yM`

すべての `t = 2` の段で証明済み: `hK6_holds : T2AtV3 (fun M ρ => C2Kids6 M ρ)`。`translation_order_res30` の仮定 `hK6` とちょうど同じ型である。ツリーの未証明の補題は使っていない。第 2 欄は「`C2Len1` でない」「`c0` が数える子を持つ」という仮定なしで証明した（`t2C2Kids7_holds`）。

Lean: `C2Kids6`, `T2C2Kids6` (`V3C2Kids6.lean`), `C2Len1` (`V3C2Shape2.lean`), `depS_C2_gen`; 第 1 欄: `depS_C2_untopped`, `no_next_upg_child_e2`, `c2Kids6_field1_upg`, `C2Kids7`, `c2Kids6_of7` (`V3AQSC2KidsF1.lean`); 第 2 欄: `step_mono`, `ORel`, `frame_last_mono`, `oRel_of_no_cl`, `v_upg_eq_of_eqs`, `v_bump_mono_of_eqs`, `vRhs_N_eq`, `ChainK`, `ChainInv`, `c2_chain`, `t2C2Kids7_holds`, `c2Kids6_holds`, `hK6_holds` (`V3AQSC2Chain.lean`); `c0` での系: `c2_last_oRel`, `c2_last_v` (`V3AQSC2Cor.lean`)。名前空間は `Ytosk.AQS`。3 つのファイルは緑で、公理は `propext`・`Classical.choice`・`Quot.sound`。

## ツリー

子はない。この補題は葉である。

## ポイント

- 第 2 欄は単調性の主張で、変わる呼び出しが 1 本の鎖になるので成り立つ。`M` と `N` の間で `q` より前の値が変わるのは `v(q − 1)` を通してだけで、`v(q − 1)` は upgrade `q − 1 → q` で `v(q)` を読む。`v_N(q − 1) ≤ v_M(q − 1)` は既存の `C2_vw_le`。`c2_chain`（閉包 `DepS M (SC2 M q r)` の、`q` より前で順位が `rk(o, r)` 未満の呼び出しについての、順位の帰納法）が不変条件 `ChainInv` を示す:
  - 変わる `v` は topped の列にあり、大きくならない。2 種類ある: 次の列 `t` へ上げる葉 `t − 1`（`v(t − 1) = v(t)`、`v_upg_eq_of_eqs`）と、最後の子 `j` が bump の子で、変わる孫が `j` の最後の子である列（`v_bump_mono_of_eqs`）。topped の列は数える子を持たない（`cl_nil_of_topped`）ので、その `o` は両側で `ψ_v(0)` である。
  - `v` が変わらず `o` が変わる列は、変わる数える子をちょうど 1 つ持ち、それは最後の数える子である。そこで `frame_last_mono` が使える: `sp` の 1 段は最後の加数について単調（`step_mono`）。「`M` で引き金が立ち `N` で立たない」場合を除く必要はない: `add_le_H`（`SP.lean`）により `B′ + ψ_s(y′) ≤ B′ + ψ_s(y) ≤ H(s, y)`。
  - `o` の呼び出しで運ぶ関係は `ORel`: `o_N ≤ o_M`、かつ `o_N` の引数が 0 でなければ添字は `o_M` と同じで引数は `o_M` の引数以下。
- 位置の不変条件 `ChainK`: 変わる呼び出しの列の部分木は `t − 1` で終わり、`t − 1` は `t` へ上げ、`t = q` または `v(t)` は順位のより小さい変わる呼び出しである。これから上の 2 つの構造の事実が出る: 変わる子の部分木の次の列は次の兄弟 `t` で、topped の upgrade の行き先だから数えない。それより後の兄弟もすべてそうである（局所的な帰納法 `climb`）。行 2 が 1 の列の子はそのような行き先にならない（`no_next_upg_child_e2`）ので、bump の子の変わる孫はその最後の子で、bump の子は最後の子である（`last_child_path`）。
- 鎖は bump の子を通ることがあり、`q − 1` への道から離れることもある: 道の上の列 `t` が topped で upgrade の行き先で `v` が変わると、`v(t − 1)` が変わり、鎖は前の兄弟の部分木の中へ続く。86 集合では、鎖が bump の子を通るのは `c0` 自身のところだけである（`c0` が topped の 2,288 枠。そこでは第 2 欄に中身がない）。記録済みの枠と `probes/gen_up.py`・`gen_f2.py` で作った枠には、鎖が道から離れる枠がなく（`probes/chain_inv.log` の `#detour targets: 0`）、数える子を持つ `c0` の下の道に bump の子がある枠もない（`probes/spine.py`）。標準形の例（手で作った。標準形の判定は yaBMS。`P = (0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)`、`Q = (3,2,1)(4,2,1)(5,1,0)(4,2,1)`、行列は `P B Q`）: 道の上に bump の子がある例 `B = (3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,1)(6,3,1)(7,2,0)`。変化が前の兄弟へ続く例 `B = (3,2,1)(4,2,1)(5,1,0)(4,2,1)(4,2,0)(5,3,1)(6,3,0)(5,3,1)(6,3,1)(7,2,0)`。`probes/show_chg.py` が変わる呼び出しを表示する。
- 証明の前に測定した（`probes/chain_inv.py`、ログ `probes/chain_inv.log`）: 記録済みの C2 の枠 2,462 個と生成した 2,462 個（最後の数える子を持つもの 4,923 個、`n = 2, 3` で 9,846 組）、および上の 2 つのブロック `B` から手で作った枠 6 個で、`ChainK`・「変わる `v` は topped の列にあり大きくならない」・「変わる数える子はちょうど 1 つで最後」・`ORel` が、変わる呼び出しすべて（記録済みと生成した枠で 24,782 個、手作りの枠で 76 個）で成り立つ。
- `r` の最後の数える子 `c0` での系（ツリーの未証明の補題なし、`V3AQSC2Cor.lean`）: `c2_last_oRel`（`c0` での `ORel`）と `c2_last_v`（`v_N(c0) = v_M(c0)`、または `v_N(c0) ≤ v_M(c0)` で `c0` は topped・数える子なし）。`../c2-root-rel` の `C2LastShape`・`C2LastV`（`◁` で書かれ、そこでは `T2BelowAtV3U2` から証明されている）の `≤` 版である。
- `σ` は列 `i < x − 1`、`i ≠ q` で `M` の `v` の等式を満たす（`vRhs_N_eq`）。エンジンが `N` の構造から使うのは、これと `C_cl_eq`（`CL N i = CL M i`）と `C_dep_agree` だけである。
- 第 1 欄。`c0 − 1` が `c0` へ上げない場合: `depS_C2_gen`（閉包は `q の部分木 ∪ {順位 ≥ rk(o, r)} ∪ {c0 以降の列}` に収まる）。上げる場合: `c0` は upgrade の行き先で数える子だから topped でない。最後の子 `s1` があり、`s1` は bump の子でない。`c0` の子は直前の列からの upgrade の行き先にならない。よって閉包は `q の部分木 ∪ {順位 ≥ rk(o, r)} ∪ {s1 以降の列} ∪ {(o, c0)}` に収まる（`depS_C2_untopped`）。
- 86 集合には、`C2Len1` でない上げる場合の第 1 欄の実例がない: C2 の枠 2,462 個（`probes/c2_frames.json`、`tmp/codex/seedfo_C2_shapes_20261104` から集めた相異なる行列）のうち `upg(c0 − 1) = c0` は 2 個で、どちらも形 `C2Len1` である（`probes/f1_upg.py`）。この場合の第 1 欄の以前の「86 集合で失敗 0」は中身のない測定だった。`probes/gen_up.py` が標準形の実例を 72 個作る（`B = q のブロック ++ 乱択の尾`、`M′ = P ++ B ++ B ++ q のブロック`）。すべてで第 1 欄が成り立つ。
- 86 集合での第 2 欄: `c0` が数える子を持つ（第 2 欄に中身がある）のは、形 `C2Len1` の 170 枠と、ほかの 4 枠（道 `c0 → w1 → q − 1`）だけである。残りの 2,288 枠では `c0` が topped（`probes/spine.py`）。`probes/gen_f2.py` が道の長さ 2〜4 の枠をさらに 112 個作る。224 組すべてで第 2 欄が成り立つ。
- 記録済みの C2 の枠の構造（`c2_frames.json` の先頭 400 個、`probes/dbg.py`）: `q = (e0(r) + 1, e1(r) + 1, 1)`、`q` へ上げるのは `q − 1` だけ、`x` は `q` の bump の子（`t2_qn_struct`）、`x − 1` は `r` の真の祖先へ上げる。
- この方法（変わる呼び出しの鎖と `ORel`・`step_mono`・`ChainK`）は種の特別な形を使わない。「最後の葉の値が下がり、上の値は上がらない」型の主張で、閉包が 1 本の鎖になるものに使える候補である。
