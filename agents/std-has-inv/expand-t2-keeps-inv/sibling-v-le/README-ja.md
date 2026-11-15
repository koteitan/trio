[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# sibling-v-le

隣り合う同じ列の兄弟 `u < w` で `v(w) ≤ v(u)`（`HSibColV3`）

状態: 🚨 未証明

## 補題

標準形 `N ≠ SRO` と付値 `τ`（`Cons`・`Rk`・`Good3`）について: `u < w` が `p` の子で、その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が `p` の数える子ではなく、`w` が「子を持つ bump の子」を持つとする。このとき `v(w) ≤ v(u)`。

残っている部分は `HSibColV4`。同じ主張に、仮定「(`w − 1` が `w` に上げられ、かつ `u` が topped) ではない」を足したもの。ちょうど 2 つの場合からなる（`hSibColV3_iff_R : HSibColV3 ↔ HSibR1 ∧ HSibR2`）:

- R1（`HSibR1`）: `u` は `u − 1` から上げられて topped、`w − 1` は `w` に上げられない、`w` は数える子。
- R2（`HSibR2`）: `w − 1` は `w` に上げられる、`w` は topped、`u` は topped でない。

Lean: `HSibColV3`, `SibColU3`, `sibColU_of_3` (`V3SibColLeaf.lean`), `decPSibM_of_sibCol` (`V3SibMerge.lean`); `v_lt_of_upg_under_bump`, `upg_leaf_under_bump`, `HSibColV4`, `hSibColV3_of_4` (`V3ASibInfl.lean`); `HSibR1`, `HSibR2`, `hSibColV3_of_R`, `hSibColV3_iff_R` (`V3ASibSplit.lean`); `sibColW_take_x`, `sibColW_prefix`, `inv3V3_sib_all`, `hSibColV3_of_joint` (`V3ASibCarry.lean`); `loc_or_infl_drop`, `loc_or_infl_prefix`, `sib_before_copies`, `StepMonoV3`, `SibCopyU4`, `sibStepV3_of_U4` (`V3ASibStep.lean`); `sibBase_holds`, `hSibColV3_of_mono_copyU4'` (`V3ASibBase.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 順序保存の側の未解決の核心の 1 つ。型は「最後の葉の単調性」（最後の列を除く補題 `drop_all_H` の一般化）。
- すべての標準形についての主張である。使うのは型 `t = 2` の歩で、歩の行列 `M` と `M.take x`（`x` は最後の列）。R1 は `CanonHard3` が読む場合（種 qn と C）。R2 は、`c0` が topped でないときの `decPSibM_of_sibCol` の鎖の最初の組 `(c0, 次)`。その鎖の後ろの列は `M.take x` で数える子でないので、`UAT` から前の列から上げられて topped であり、後ろの組は増大の場合になる（次の点。`DecPSibM` の仮定のこの読み方は Lean で確かめていない）。
- **証明済み（2026-11-15）: 増大の場合**。`w − 1` が `w` に上げられ、`u` が topped の場合。このとき `z = w − 1` は `u` の最後の子 `j` の葉の子で、`j` は bump の子である（`BumpLeaf`。`upg_leaf_under_bump`）。`v(z) = v(w)`（`v_upg_eq`）で、`v(w) = v(z) < o(z) ≤ Σ o(j の子) ≤ ω^(…) ≤ E(u) ≤ ω^(E(u)) ≤ v(u)`。`E(u)` は `v(u)` の指数 `1 + Σ bump 項`（`v_lt_of_upg_under_bump`）。不等号は狭義で、2 つの部分木の比較は要らない。`hSibColV3_of_4 : HSibColV4 → HSibColV3`。
- 以前に証明済み: `w` が bump の子を持たない場合と、`w` の bump の子がすべて葉の場合（`S1_std` と、`natT` との比較から）。
- 件数（`probes/classes.py`。大きな 7 集合を除く 79 集合、各集合で最大 6,000 行列。`probes/classes_cap6000.log`）: `SibColU3` の事例は 577,129 件。うち 572,949 件（99.28%）が増大の場合。残りは 4,180 件: R1 が 447、R2 が 3,733（うち 3,520 は集合 `graftU`）。破れは 0。一般の主張「同じ列の兄弟で `v`・`o` が増えない」は以前に 86 集合すべてで例外 0 と測定されている（`tmp/claude/measure_sibv.py`）。`HSibColV4`・`HSibR1`・`HSibR2` はその特別な場合である。
- 小さな事例（`probes/check_examples.py`: `bms -s` で標準形、場合と値は評価器で確認）。増大: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)`、`(p,u,w) = (0,1,4)`。`std_a`・`d3s`・`Cprime` の中で最小の `SibColU3` の事例。R1: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(3,0,0)`、`(0,4,7)`、`v(w) = v(u) = ω^ω`。R2: `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(2,1,0)(1,1,1)(2,1,1)(3,0,0)`、`(0,1,5)`、`v(w) = v(u) = ω^ω`。
- 残りの構造（`probes/resid4.py`、`probes/resid4_cap6000.log`、同じ 79 集合）。R1 では `P_1(u) = P_1(w) = p`、`e2(p) = 0`、`e1(u) = e1(p) + 1`（447 件すべて。R2 では `w − 1` での `upg_spec` から同じことが出る。測定はしていない）。`E(u)`・`E(w)` は bump の部分 `BP(u)`・`BP(w)`（bump の子の部分木）から決まる。bump の子の子の行 1 は `e1(p)` 以下。ただし最後の葉は例外になりうる（`BumpLeaf`）。R1 では `u` の子は bump の子だけ。列のリストとして: 4,180 件のうち `BP(w) = BP(u)` が 342 件（そのうち `E(w) = E(u)` が 323、`E(w) < E(u)` が 19）。`BP(w)` が `BP(u)` の真の接頭辞であるものが 801 件。ある位置で `w` の側の列が小さくなって分かれるものが 3,037 件（73%）。`BP(w)` の方が大きいものはない。
- ここで見つかった偽の形・足りない形。
  - `E(w) < E(u)`（狭義）は R1・R2 で偽。等しい場合がある（323 件。上の R1・R2 の例）。
  - 「`BP(u)` と `BP(w)` の共通の接頭辞の上で、対応する位置の値は等しい」は偽。`BP(w)` が真の接頭辞である R1 の 101 件のうち 98 件（最小: 長さ 19、`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(4,1,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(6,2,0)(1,1,1)(2,1,1)(3,0,0)`、`(0,4,16)`）。短い方の終わりへの道の上の値が違う。
  - 補題「同じ文脈にある同じ列の並びは同じ値を持つ」で扱えるのは、多くても `BP(w) = BP(u)` の 342 件（8%）。最後の列を除く補題と合わせても、接頭辞の 801 件まで（合わせて 27%）。残りの 73% は違う部分木の比較が要る。これは文脈つきの順序保存そのものである。
- **道: 兄弟の比較を `Std.exp` の帰納法で運ぶ**。`Inv3V3 M ρ rk` の横に `SibColW M ρ` を置く。Lean で証明済みのもの（2026-11-15）:
  - 基の場合 `SRO[n]`: すべての組が増大の場合（`sibBase_holds`）。
  - 接頭辞（`n ≤ 1`、最後の列が `(0,0,0)`）: `sibColW_take_x`、`sibColW_prefix`。`M.take x` の組 `(u, w)` について: `v′(w) ≤ v(w)`（最後の列を除く補題）、`v(w) ≤ v(u)`（`SibColW M`）、そして呼び出し `(v, u)` が変わる集合 `ChgX` に入らなければ `v′(u) = v(u)`。入る場合は `chg_struct` から「`w − 1` が `w` に上げられ、`u` が topped」が出る。これは `M.take x` での増大の場合である。
  - 展開 `N = M[n]`、`n ≥ 2`、`w < x` の組: `sib_before_copies`。その組は `M` の組である。`v_N(u) = v_M(u)` であるか、`N` の増大の場合である（`N` の接頭辞を `N.take x = M.take x` までたどる `loc_or_infl_prefix`、`M` からの `loc_or_infl_drop`）。したがって要るのは `v_N(w) ≤ v_M(w)` だけ: `StepMonoV3`（すべての `i < x` で `v_N(i) ≤ v_M(i)`）。
  - 2 つの不変条件を合わせた帰納法: `inv3V3_sib_all`、`hSibColV3_of_joint`、`hSibColV3_of_mono_copyU4'`。`HSibColV3` は `HDropV3`、`HFrameV3`、`StepMonoV3`、`SibCopyU4`（`M[n]` の `x ≤ w` の組。証明済みの場合の外）、`t = 0, 1, 2` の `ExpOutV3S t` から出る。
  - `ExpOutV3S t` は、エンジンの出力 `ExpOutV3 t` に、`M` とその真の接頭辞の兄弟の比較を局所的な入力として足したもの。今の `ExpOutV3 2` の証明は大域的な `HSibColV3` を取るが、使うのは歩の行列 `M` と `M.take x` だけである（`seedVFResV3R2_of`、`seedVFResV3R20_of`）。`ExpOutV3 2` を局所的な形に述べ直すまで、この道は「ほかの残りから `HSibColV3` を出す証明」としては循環している。
- 以前うまくいかなかった道 (3) が直る理由。「写しより前の組で値が変わる」: `v(u)` が変わるなら増大の場合になる。`v(w)` の変化は減少である（`StepMonoV3`）。
- この道で残っているもの。
  - `StepMonoV3`。エンジンは根の比較の中で `o` の版を示している（`root_N2` は `∀ i < r + L, σ.o i ≤ ρ.o i` を取る）。`v` の版は外に出ていない。
  - `SibCopyU4`。写しの事実（`CopyFacts`: ガードつきの列で `v_N(i + L) = shf V V′ (v_P(i))`、ほかの列では等しい。`P = M[n − 1]`）、`P` の兄弟の比較（`n` についての帰納法）、`shf` の単調性から出る見込み。`t = 2` では写しの根の行 2 は 0 なので、この補題の組で `w` が写しの根になるものはない。`t = 0` では隣り合う写しの根の組が現れる: `v_N(r + kL) = v_P(r + (k − 1)L) ≤ v_N(r + (k − 1)L)`（写し、次に最後の列を除く補題）。Lean では書いていない。
  - 局所的な形 `ExpOutV3S 2`。
- この道の測定（`probes/route.py`、`N = M[n]`、`n = 2, 3`、`P = M[n − 1]`。79 集合・各集合で最大 3,000 行列の実行は、これを書いた時点で終わっていない: `probes/route_cap3000.log` を見る）。調べる内容: すべての `i < x` で `v_N(i) ≤ v_M(i)` と `o_N(i) ≤ o_M(i)`。`w < x` の残りの組で: その組は `M` の組、`v_N(u) = v_M(u)`、`v_N(w) ≤ v_M(w)`。`x ≤ w` の組で: 写しの根の組は `u = w − L`、`v_N(w) = v_P(w − L)`、`v_P(u) ≤ v_N(u)`。写しの中の組は `u ≥ x` で、`P` の組のシフトである。
- うまくいかなかった道。
  - (1) `S1` を長さの帰納法で値に移すと循環する。
  - (2) 「同じ形の部分木は同じ値」は偽。最後の列の上げは次の列で決まる。
  - (3) `u` の部分木を消した、または 2 つ並べた第 3 の標準形を通して `w` の部分木と `u` の部分木を比べる道: その行列が標準形であることが使えない（`Std` は展開だけで定義されている）。また `w − 1` が `w` に上げられるとき、`u` の側の単調性は逆向きになる（増大の場合の外ではこの依存はない）。
  - (4) 行列の長さについての帰納法: 主張は「`w` の bump の部分に最後の列がある組」に帰着する。これは歩の行列での主張そのものである。
- 測定の道具: `probes/common.py`（import）、`classes.py`、`resid4.py`、`route.py`、`check_examples.py`、`shape2.py`、`small_instances.py`。以前のもの: `tmp/claude/measure_sibv.py`、`tmp/claude/sibcolu3_shape.py`、`tmp/claude/sibcol_exp.py`。
