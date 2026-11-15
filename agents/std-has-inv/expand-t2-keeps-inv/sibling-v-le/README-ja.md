[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# sibling-v-le

隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明されている）

## 補題

標準形 `N ≠ SRO` と付値 `τ`（`Cons`・`Rk`・`Good3`）について: `u < w` が `p` の子で、その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が `p` の数える子ではなく、`w` が「子を持つ bump の子」を持つとする。このとき `v(w) ≤ v(u)`。

`translation_order_res30` の順序の側のほかの 16 個の残りから、新しい残りなしで証明されている: `hSibColV3_of_others`（`V3ASibMonoN.lean`）。証明は、兄弟の比較 `SibColW M ρ` を `Inv3V3` の横に置いて `Std.exp` の帰納法で運ぶ。

Lean: `HSibColV3`, `SibColU3`, `sibColU_of_3` (`V3SibColLeaf.lean`), `decPSibM_of_sibCol` (`V3SibMerge.lean`); `v_lt_of_upg_under_bump`, `upg_leaf_under_bump`, `HSibColV4`, `hSibColV3_of_4` (`V3ASibInfl.lean`); `HSibR1`, `HSibR2`, `hSibColV3_iff_R` (`V3ASibSplit.lean`); `sibColW_take_x`, `sibColW_prefix`, `inv3V3_sib_all`, `hSibColV3_of_joint` (`V3ASibCarry.lean`); `loc_or_infl_drop`, `loc_or_infl_prefix`, `sib_before_copies`, `sibStepV3_of_U4` (`V3ASibStep.lean`); `sibBase_holds` (`V3ASibBase.lean`); `expOutV3S_2`, `hSibColV3_of_route` (`V3ASibLocal.lean`); `stepMonoV3_t2` (`V3ASibMono2.lean`); `stepMonoV3_t0`, `hSibColV3_of_route3` (`V3ASibMono0.lean`); `sibCopy_t0` (`V3ASibCopy0.lean`); `sibCopy_t2_step`, `sibColW_expand_t2` (`V3ASibCopy2.lean`); `v_stable_of_read`, `copy_vals_t1`, `sibColW_expand_t1`, `hSibColV3_of_route6` (`V3ASibCopy1.lean`); `stepMonoV3_t1_qr`, `hSibColV3_of_route7` (`V3ASibMono1.lean`); `stepMonoV3_t1_qn`, `stepMonoV3_t1`, `stepMonoSib1N_of_qn`, `hSibColV3_of_others` (`V3ASibMonoN.lean`)

## ツリー

- 🟡 [pair-before-copies](pair-before-copies/README-ja.md) — `P_0(x) ≠ P_1(x)` である型 `t = 1` の歩で、`M[n]` の写しより前の兄弟の組について `v_N(w) ≤ v_M(w)`（`StepMonoSib1N`）
- 🟡 [pair-in-copies](pair-in-copies/README-ja.md) — 型 `t = 1` の歩で、`M[n]` の写しに届く兄弟の組について `v_N(w) ≤ v_N(u)`（`SibCopyU1`）

依存（子ではない）: 順序の側のほかの残り。`hSibColV3_of_others` の仮定である: [frame-holds](../../frame-holds/README-ja.md)、[drop-keeps-inv](../../drop-keeps-inv/README-ja.md)、[t0-absorb](../../expand-t0-keeps-inv/t0-absorb/README-ja.md)、[t0-seeds](../../expand-t0-keeps-inv/t0-seeds/README-ja.md)、[t1-qr-inputs](../../expand-t1-keeps-inv/t1-qr-inputs/README-ja.md)、[t1-qn-inputs](../../expand-t1-keeps-inv/t1-qn-inputs/README-ja.md)、[t2-below](../t2-below/README-ja.md)、[t2-seed-frames](../t2-seed-frames/README-ja.md)、[c2-kids](../c2-kids/README-ja.md)、[c2-root-rel](../c2-root-rel/README-ja.md)、[t2-copy-frames](../t2-copy-frames/README-ja.md)

## ポイント

- 主張の型は「最後の葉の単調性」。すべての標準形についての主張である。使うのは型 `t = 2` の歩で、歩の行列 `M` と `M.take x`（`x` は最後の列）。使う補題は 3 つ: `seedVFResV3R20_of`（`DecPSibM` のため）、`seedVFResV3R8_of` と `seedVFResV3R2_of`（`CanonicalNeed` のため）。
- **増大の場合**（証明済み、`V3ASibInfl.lean`）: `w − 1` が `w` に上げられ、`u` が topped。このとき `z = w − 1` は `u` の最後の子 `j` の葉の子で、`j` は bump の子である（`BumpLeaf`。`upg_leaf_under_bump`）。`v(z) = v(w)`（`v_upg_eq`）で、`v(w) = v(z) < o(z) ≤ Σ o(j の子) ≤ ω^(…) ≤ E(u) ≤ ω^(E(u)) ≤ v(u)`。`E(u)` は `v(u)` の指数 `1 + Σ bump 項`（`v_lt_of_upg_under_bump`）。不等号は狭義で、2 つの部分木の比較は要らない。
- 増大の場合の外（`HSibColV4`）は、ちょうど 2 つの場合からなる（`hSibColV3_iff_R : HSibColV3 ↔ HSibR1 ∧ HSibR2`）。R1: `u` は `u − 1` から上げられて topped、`w − 1` は `w` に上げられない、`w` は数える子。`CanonHard3` が読むのはこの場合。R2: `w − 1` は `w` に上げられる、`w` は topped、`u` は topped でない。`c0` が topped でないときの `decPSibM_of_sibCol` の鎖の最初の組 `(c0, 次)` がこの場合。
- 以前に証明済み: `w` が bump の子を持たない場合と、`w` の bump の子がすべて葉の場合（`S1_std` と、`natT` との比較から）。
- 件数（`classes.py`。大きな 7 集合を除く 79 集合、各集合で最大 6,000 行列。`classes_cap6000.log`）: `SibColU3` の事例は 577,129 件。うち 572,949 件（99.28%）が増大の場合。残りは 4,180 件: R1 が 447、R2 が 3,733（うち 3,520 は集合 `graftU`）。破れは 0。一般の主張「同じ列の兄弟で `v`・`o` が増えない」は以前に 86 集合すべてで例外 0 と測定されている（`tmp/claude/measure_sibv.py`）。
- 小さな事例（`check_examples.py`: `bms -s` で標準形、場合と値は評価器で確認）。増大: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)`、`(p,u,w) = (0,1,4)`。`std_a`・`d3s`・`Cprime` の中で最小の `SibColU3` の事例。R1: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(3,0,0)`、`(0,4,7)`、`v(w) = v(u) = ω^ω`。R2: `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(2,1,0)(1,1,1)(2,1,1)(3,0,0)`、`(0,1,5)`、`v(w) = v(u) = ω^ω`。
- R1・R2 の構造（`resid4.py`、`resid4_cap6000.log`、同じ 79 集合）。R1 では `P_1(u) = P_1(w) = p`、`e2(p) = 0`、`e1(u) = e1(p) + 1`（447 件すべて。R2 では `w − 1` での `upg_spec` から同じことが出る。測定はしていない）。`E(u)`・`E(w)` は bump の部分 `BP(u)`・`BP(w)`（bump の子の部分木）から決まる。R1 では `u` の子は bump の子だけ。列のリストとして: 4,180 件のうち `BP(w) = BP(u)` が 342 件（そのうち `E(w) = E(u)` が 323、`E(w) < E(u)` が 19）。`BP(w)` が `BP(u)` の真の接頭辞であるものが 801 件。ある位置で `w` の側の列が小さくなって分かれるものが 3,037 件（73%）。`BP(w)` の方が大きいものはない。
- ここで見つかった偽の形・足りない形。
  - `E(w) < E(u)`（狭義）は R1・R2 で偽。等しい場合がある（323 件。上の R1・R2 の例）。
  - 「`BP(u)` と `BP(w)` の共通の接頭辞の上で、対応する位置の値は等しい」は偽。`BP(w)` が真の接頭辞である R1 の 101 件のうち 98 件（最小: 長さ 19、`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(6,2,0)(1,1,1)(2,1,1)(3,0,0)`、`(0,4,16)`）。短い方の終わりへの道の上の値が違う。
  - 補題「同じ文脈にある同じ列の並びは同じ値を持つ」で扱えるのは、多くても `BP(w) = BP(u)` の 342 件（8%）。最後の列を除く補題と合わせても、接頭辞の 801 件まで（合わせて 27%）。残りの 73% は違う部分木の比較が要る。これは文脈つきの順序保存そのものである。そのため 2 つの部分木を直接比べる道は進めなかった。
- **うまくいった道: `SibColW M ρ` を `Std.exp` の帰納法で運ぶ。** 以下はすべて Lean で証明済み（2026-11-15）。
  - 基 `SRO[n]`: すべての組が増大の場合（`sibBase_holds`）。
  - 接頭辞（`n ≤ 1`、最後の列が `(0,0,0)`）: `sibColW_take_x`、`sibColW_prefix`。`M.take x` の組 `(u, w)` について: `v′(w) ≤ v(w)`（最後の列を除く補題）、`v(w) ≤ v(u)`（`SibColW M`）、そして呼び出し `(v, u)` が変わる集合 `ChgX` に入らなければ `v′(u) = v(u)`。入る場合は `chg_struct` から「`w − 1` が `w` に上げられ、`u` が topped」が出る。これは `M.take x` での増大の場合である。
  - 展開 `N = M[n]`、`n ≥ 2`、`w < x` の組: `sib_before_copies`。その組は `M` の組である。`v_N(u) = v_M(u)` であるか、`N` の増大の場合である（`N` の接頭辞を `N.take x = M.take x` までたどる `loc_or_infl_prefix`、`M` からの `loc_or_infl_drop`）。したがって要るのは `v_N(w) ≤ v_M(w)` だけ（`StepMonoSibV3`）。
  - すべての `i < x` での `v_N(i) ≤ v_M(i)`: `t = 2`（`stepMonoV3_t2`、残り `T2BelowAtV3U2` から）、`t = 0`（`stepMonoV3_t0`、`t = 0` の残りから）、`t = 1`（`stepMonoV3_t1`）: 場合 `P_0(x) = P_1(x)` は `HQRInputsStepV3` から（`stepMonoV3_t1_qr`: 鎖は依存の集合の外での等しさを返し、`QrLocStepV3` は集合の上で `DQC` を与える）、場合 `P_0(x) ≠ P_1(x)` は `HQNInputsV3` から（`stepMonoV3_t1_qn`: エンジンの `n` の帰納法の中で、`N` の付値は依存の集合の外で `ρ` に等しく、集合の上で悪い呼び出しの閉包の外では `fsD (ρ.v g) ζ < ρ.v g` であり、閉包の上では `ρ` の `◁` 下にある。`V3ASibMonoN.lean` は鎖 `WfQnA8.t1_chainB` とその 6 つの包みを、この欄を残して繰り返す）。`t = 2` では、エンジンは根の比較の手前でこれを持っていて（`t2_assembleRootXU` の `hoff`・`hdl`）、根だけを残す。`V3ASibMono2.lean` は `t2_assembleRootXU`、それを呼ぶ 3 つの補題、`t2_rootV3U` を、結論を替えて繰り返している（写しはスクリプトで作った。証明は最後の歩まで同じ）。`t = 0` では `N` の値が具体的に書ける（`t0_vals`、`T0DFU0`）。
  - 展開、`x ≤ w` の組（写し）、`t = 0`: `sibCopy_t0`。写しは元と同じ列で、その中の `v` の値は具体的に書ける（`t0_vals`）: 写し `k < n − 1` では `M` の値、最後の写しでは `M.take x` の値。写しの列の下の組は、`M` の組か `M.take x` の組のシフトである（`children_copy0`）。写しの根の組では `v_N(w) ∈ {ρ.v r, ρ′.v r}`、`v_N(u) = ρ.v r`。
  - 展開、`x ≤ w` の組、`t = 2`: `sibCopy_t2_step`、`sibColW_expand_t2`。`P = M[n − 1]` として: `N` の `x < w` の組 `(u, w)` は、`P` の組を `L` だけシフトしたもので、`P` で同じ列、同じガードを持つ（`children_shift2`、`col_copy2`、`SibDec`、`le1_window`）。写しの事実（`copy_facts_gexp`）は、ガードつきの列で `v_N(i + L) = shf V V′ (v_P(i))`、ほかの列で `v_N(i + L) = v_P(i)` を与え、`shf` は狭義単調（`shf_lt_shf`）。`P` の比較は、`n = 2` では接頭辞の場合、`n ≥ 3` では帰納法の仮定。写しの根 `x` の行 2 は 0。
  - 展開、`x ≤ w` の組、`t = 1`: `sibCopy_t1_step`、`sibColW_expand_t1`（`M[n − 1]` の写しより前の組についての `StepMonoSib1` を仮定）。写しの列の値は `P` の値である: `σ(r + L + a) = ρP(r + a)`（`copy_vals_t1`。`cons_copy` と `agree_of_eqs` から）。ただし、写しが読む `r` 以前の列の `v` が `N` と `P` で同じであることを使う。これは、`P_1` として、または祖先の上げの先として読まれる列は、読む列を含むどの接頭辞でも `v` を保つこと（`v_stable_of_read`。`chg_struct` と `no_anc_upg` から）と、`P` が `N` の接頭辞であること（`gexp_take_prev`）から出る。`w` が写しの根である組はない（`M` の `SibDec`）。
  - 2 つの不変条件を合わせた帰納法: `inv3V3_sib_all`、`hSibColV3_of_joint`。これは、`M` とその真の接頭辞の兄弟の比較を局所的な入力としたエンジンの出力（`ExpOutV3S t`）を要る。`t = 0, 1` のエンジンは兄弟の比較を読まない。`t = 2`: `expOutV3S_2`（`V3ASibLocal.lean`）は、それを読む 3 つの補題を局所的な形で述べ直し（`seedVFResV3R20_ofL`、`seedVFResV3R8_ofL`、`seedVFResV3R2_ofL`）、`inv3V3_res30` の変換を 1 つの歩で繰り返す。
- 残っているもの: この補題の下には何もない。`hSibColV3_of_others` の仮定は、`translation_order_res30` の section 変数のうちほかの 16 個と同じもので、順番も同じである。`draft_axioms.lean` は（`example` 2 つで。最上位の定理は作っていない）`translation_order_res30` と `translation_surj_res30` が `hSib3` の位置に `hSibColV3_of_others …` を受け取ることを確かめている。したがって 17 個の残りの一覧は 16 個にできる。この補題が未証明なのは、その 16 個が未証明である分だけである。
- 以前の道「主張を展開で運ぶ」がうまくいかなかった理由と、直った理由: 「写しより前の組で値が変わる」。`v(u)` が変わるなら増大の場合になる。`v(w)` の変化は減少である。
- この道の測定（`route.py`、`route_cap3000.log`: 79 集合、各集合で最大 3,000 行列、`N = M[n]`、`n = 2, 3`、`P = M[n − 1]`。失敗 0）。すべての `i < x` で `v_N(i) ≤ v_M(i)` と `o_N(i) ≤ o_M(i)`（歩の数: `t = 0` が 87,918、`t = 1` が 180,306、`t = 2` が 119,666）。`w < x` の残りの組（`t = 0` が 858、`t = 1` が 2,268、`t = 2` が 910）: その組は `M` の組、`v_N(u) = v_M(u)`、`v_N(w) ≤ v_M(w)`（狭義は 170、1,080、162）。`w` が写しの根である組: `t = 0` だけ（1,410）。`u = w − L`、`v_N(w) = v_P(w − L)`、`v_P(u) ≤ v_N(u)`。写しの中の組（`t = 0` が 900、`t = 1` が 2,660、`t = 2` が 792）: `u ≥ x` で、`(u − L, w − L)` は `P` の組。Lean で述べた形の 2 つの残り（`resid_route.py`、`resid_route_cap3000.log`、同じ集合、193,945 歩）: `StepMonoV3`・`StepMonoSibV3`・`SibCopyU4` は失敗 0。
- うまくいかなかった道。
  - (1) `S1` を長さの帰納法で値に移すと循環する。
  - (2) 「同じ形の部分木は同じ値」は偽。最後の列の上げは次の列で決まる。
  - (3) `u` の部分木を消した、または 2 つ並べた第 3 の標準形を通して `w` の部分木と `u` の部分木を比べる道: その行列が標準形であることが使えない（`Std` は展開だけで定義されている）。
  - (4) 行列の長さについての帰納法: 主張は「`w` の bump の部分に最後の列がある組」に帰着する。これは歩の行列での主張そのものである。
- このディレクトリのファイル: `common.py`（import）、`classes.py`、`resid4.py`、`route.py`、`resid_route.py`（Lean で述べた形の 2 つの残り）、`check_examples.py`、`shape2.py`、`small_instances.py`、`t1_pairs.py`（`t = 1` での写しより前の組を場合で分けたもの）、ログ `*_cap*.log`、`draft_axioms.lean`（主な定理の公理を完全な名前で表示。`hSibColV3_of_others` の型と、最上位の 2 つの定理に対する確認も）。以前の測定: `tmp/claude/measure_sibv.py`、`tmp/claude/sibcolu3_shape.py`、`tmp/claude/sibcol_exp.py`。
