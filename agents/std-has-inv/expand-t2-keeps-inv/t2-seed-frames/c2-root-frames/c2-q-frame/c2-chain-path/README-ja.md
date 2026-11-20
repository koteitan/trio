[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-path

C2 の場合: `c₀` から `q` までの `r` の子が bump の区画の鎖をなすか、`c₀` から `q − 1` への道が数える段だけ（`q − 1` 以外の行き先は数える子を持つ）で高い最後の加数での状態の上界が成り立つ（`C2ChainPathR10`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`N = M[n]` とその付値 `σ`（`Cons`、`Good3`）、`s′ = qnS = v_N(q)`、`a₀ = v_M(q)`、`CL_M(r) = pre ++ [c₀]`。次のどちらかが成り立つ:
- 兄弟の鎖（`SibChain M r c₀ q`）: `m ≥ 1` で `q = c₀ + 3m`、`u = c₀ + 3i`（`i < m`）はどれも区画: `children(u) = [u + 1]`、`col(u + 1) = bump(u)`、`children(u + 1) = [u + 2]`、`upg(u + 2) = u + 3`、`P_1(u) = r`、`u` の行 1 と行 2 は 0 でない（`SibBlock`）。`c₀` より後の区画は `r` の数えない子。
- または `C2ChainPathR9` の数える場合: `c₀ ≠ q − 1` で、`c₀` から `q − 1` への道は数える段だけ（`ChainPathC`）。各段 `a → b` に `tgt`（`b ≠ q − 1` なら `CL_M(b) ≠ []`）と `accHi`（`AccLePHi`: `y`、`y′` を `o_M(b)`、`o_N(b)` の引数、`acc` を `b` の前の `a` の状態、`y = P + t`、`y′ = P + t′`（単項）として、`t ≥ Ω_{v(b)+1}` かつ `acc < y` なら `acc ≤ P`）。`CL_M(c₀) ≠ []` のとき、`c₀` に対する `r` の一歩でも `AccLePHi`。（`C2ChainPathR9` は 1 本の bump の段 `BumpOne`、つまり鎖の `m = 1` の場合も許す。）

Lean: `C2ChainPathR10`、`SibChain`、`SibBlock`（`V3C2Sib.lean`）。`C2ChainPathR9`、`ChainPathC`、`BumpOne`（`V3C2BumpOne.lean`）。`CountSideR8`、`AccLePHi`（`V3C2AccLe.lean`）。名前空間 `Ytosk.AC2`。最上位の定理 `translation_order_res61`・`translation_surj_res71`（`V3C2Sib.lean`）の仮定 `hC2PathR10`。

## ツリー

子はない。この補題は葉である。

## ポイント

- **なぜこの形か（2026-11-20）。** codex の作業 34 の 2 枚の葉 `C2ChainShape`（道）と `C2ChainSides`（側の条件）を置き換える。`C2ChainSides` は偽だった: その欄 `ChainSide.counted` は、`c₀` が `a` の上にあり `b` が `q − 1` の上にあるすべての数える段 `a → b` で `CountSide` を求めていて、そこには bump の段 `a → j → c` の中間の列 `j` からの段 `j → c`（`c` は `j` の最後の数える子）も入る。そこでは欄 `level`（`s′ ≤ v_M(j)`）が偽で、C2 の 9 集合のそのような段 8,384 個すべてで偽（`probe_allcount.py`、`probe_allcount.log`）。最小の例: 標準形 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`、`n = 2`、`r = 8`、`q = 12`、`c₀ = 9`、道 `9 → 10 → 11 = q − 1`。`10` は `9` の bump の子で、`CL_M(10) = CL_N(10) = [11]`、`v_M(10) = ω·2 < s′ = Ω_ω`。よって最上位の定理 `res48`〜`res51` は偽の仮定を持っていた。使う側（`ChainPath.cut`）は導出に現れる段しか読まないので、言い直した葉は側の条件をその段に持たせる: `ChainPathS`、`ChainPathS.cut`、`C2ChainPathR`、`c2QCutB_of_pathR`（codex の作業 38、`V3C2PathSide.lean`。最上位の定理 `res52`・`res62`）。
- **証明した欄（2026-11-20、codex の作業 36・37・39。ここで確かめた。公理は `propext`、`Classical.choice`、`Quot.sound`）。**
  - `r` で、前の数える子は `o` が変わらず、`CL_M(r)` の `o_N` は増えない: `C2Kids`（`chain_hK hK6_holds`）が `CL_N(r) = CL_M(r) ++ [q]` と値の一致を与え、`CL_N(r)` の並びから出る（`rootSide_of_step`、`V3C2RootSide.lean`）。
  - 数える段で `v_M(a) = v_N(a)`、bump の段で `v(P_1(a))` は `M` と `N` で同じ: 鎖の不変条件 `c2_chain`、`C_dep_agree`、`cl_nil_of_topped` から（`count_v_same`、`chain_base_same`、`V3C2CountSide.lean`）。前の数える子のリストは同じ（`count_prefix_same`）。
  - 数える段で `s′ ≤ v_M(a)`: 道の上の bump の子でない列で `v_M(c₀) ≤ v_M(a)`（`anchor_le_nonbump`: `P_1(a) = r` なら `a` の行 2 は `0`、`upg(a) = c₀`、`v(a) = v(c₀)`。そうでなければ `P_1(a)` へ帰納法）、`v_M(q) ≤ v_M(c₀)`（`c0_v_ge_q`、兄弟に沿って `HSibColV3` で）、`qnS < v_M(q)`（`qn_vqlt`）から（`V3C2Level.lean`）。先に測った（`probe_level.py`、`probe_level.log`）: `c₀` でない数える段の元 `a` は `P_1(a) = r`（2,794）か、`P_1(a)` が道の上の数える段の元（1,646）で、bump の段の中間の列にはならない。16,266 組すべてで `v_M(q) = v_M(q − 1)`、`v_M(c₀) ≥ v_M(q)`。
- **測った**（`../probe_chainres.py` はちょうどこの導出を読む: 道を数える段と bump の段に分ける。ログ `../probe_chainres.log`（`n = 2`）、`../probe_chainres_n3.log`（`n = 2, 3`）。9 集合の C2 の行列 8,133 個、16,266 組）: どの組もこの形で、どの欄も失敗 0。数える段 12,322（引き金なし 8,210、引き金ありで低い部分 0 と切り取り 1,646、引き金ありで低い部分 0 でなく高い部分が等しい 2,466）。bump の段 8,384。`r` の一歩 16,266（引き金なし 13,100、`CutAN` 1,636、高い部分が等しい 1,530）。bump の段ではどれも和 `G` の頭は添字だけで変わる（`../probe_chainside.py`）ので、`omega_cut_switch_example` の切り替わりは起きない。
- 側の条件が要る理由: `V3C2Chain.lean` の切り取りの補題は、一歩が `M` と `N` で同じ分岐を取るときだけ `CutA` を運ぶ。`omega` を通す一般の運びは偽（`omega_cut_switch_example`）。
- **同じ日のあとで証明した欄（codex の作業 40〜43。ここで確かめた。公理は `propext`、`Classical.choice`、`Quot.sound` 以下）。**
  - 数える段の `earlier`: 前の数える子は `o` が変わらない（`chainK_after`: `c2_chain` の中の climb を補題にしたもの、と `count_earlier`。順位は導出に沿って運ぶ。`V3C2Earlier.lean`）。
  - bump の欄のリストの構造: `j` と `a` の子は `M` と `N` で同じで、前の子は値が変わらず、`j` の bump 項はその子の和の `omega`（`c2_children_same`、`bump_prefix_agree`、`bumpSide_of_retained`、`V3C2BumpList.lean`）。
  - 一歩の易しい場合: `q − 1` と数える子のない列では引数は `M` でも `N` でも `0` なので引き金は引かれない。引き金の 2 つめの条件は `v(b)` が同じなので一致する（`stepSide_endpoint`、`rootStepSide_of_nil`、`trigger_second_iff`、`V3C2StepSide.lean`）。
  - 残りの一歩の条件（比較 `acc < y` と低い・高い部分の分岐）を `RightEnd` と `AccLeP` から（`stepCore_of_right`、`rootStepCore_of_right`、`ChainPathS6.restore_cut`、`V3C2StepCore.lean`）。
- これらの残りのために測った（`probe_trigger.py`、`probe_trigger.log`。C2 の 9 集合、16,266 組、失敗 0）: 数える段の行き先は数える段の元か `q − 1` で、bump の段の元にはならない。`q − 1` では引数は `0`。引数が変わる数える段 4,440 個と根の一歩 7,882 個で、変わるのは最後の加数で、`t′` は `Ω_{s′}`（`t` が低いときだけ）か `t` と同じ添字、そして `acc < y` なら `acc ≤ P`。bump の段（`probe_bumpret.py`、`probe_bumpret.log`）: 8,384 個すべてで `a` と `j` の子は 1 つずつなので、`grandRet` の接頭辞は空で、`bumpRet` は `1` を吸収する。集合が兄弟の形を欠いているかもしれないが、`j` か `c` の部分木を複製しても（`graft_sib.py`、候補 8,362 個）標準形にはならなかった。
- **そのあと証明した欄（codex の作業 44〜46。ここで確かめた。公理は `propext`、`Classical.choice`、`Quot.sound` 以下）。**
  - `RightEnd`: 鎖は右端の切り取り `CutE`（`CutA` の構成子のうち捨てる残りが空のもの）を運び（`chain_base_end`、`counted_link_end`、`bump_link_end`、`ChainPathS6.restore_end_cut`）、行き先の条件 `tgt` とともに数える段の元の引数はより強い `CutERight` を持ち、そこから `RightEnd` が出る（`cutERight_step_of_side`、`ChainPathS7.restore_right`、`rightEnd_of_cutERight`、`V3C2RightEnd.lean`）。`CutE` だけでは足りない: `cutE_sub_obstacle` は `CutE` を満たし `RightEnd` を満たさない項の組（最後の加数の添字の切り取り）。
  - 最後の加数が低い（`t < Ω_{v(b)+1}`）ときの `AccLeP`: `o_M(b)` の標準性から `t < o_M(b)`（`low_last_lt_parent`）、`acc` の加数はどれも `o_M(b)` 以上（`acc_ge_last`）なので、`acc < P + t` なら `acc ≤ P`（`acc_le_prefix_of_last_bound`、`acc_le_prefix_low`、`V3C2AccLe.lean`）。高い `t` では項の事実だけでは足りない: `high_last_obstacle`（`acc = ψ_{v(b)}(y)`、`y = ψ_{v(b)+1}(Ω_{a₀})`）は標準性、`CutE`、`RightEnd`、`acc_ge_last` を満たし、`acc ≤ P` は偽。
- **帰着のあとで測った**（9 集合と `prefix_c2_new.json`: 9 集合の `M[2]`・`M[3]` の接頭辞から `../../../../c2-root-rel/prefix_c2.py` で取った C2 の行列 792 個、1,584 組。`../probe_chainres.py` のすべての欄はそこでも成り立つ、`probe_chainres_prefix.log`）:
  - 道は数える段だけ（1〜4 本）か、ちょうど 1 本の bump の段で、その 1 本は `c₀ → c₀ + 1 → c₀ + 2 = q − 1`、`children(c₀) = [c₀ + 1]`、`children(c₀ + 1) = [c₀ + 2]`（`M` でも `N` でも）、`P_1(c₀) = r`（`probe_level.py`、`probe_level.log`、`probe_level_prefix.log`）。よって bump の欄はこの 1 本でだけ要り、そこでは `Ω_{v_M(q)}`、`Ω_{s′}`、`v_M(r)` についての主張になる。
  - 最後の加数が高いとき、`acc < y` になるのは `acc = 0`（前の数える子がない）ときだけ（9 集合でリンク 1,648、根の一歩 1,638）。前の数える子があるとき（根の一歩 10）は `acc > P` で `acc < y` は偽（`probe_trigger.py`、`probe_trigger.log`、`probe_trigger_prefix.log`）。よって `AccLePHi` は「`t` が高く `acc ≠ 0` なら `y ≤ acc`」と言える。
- **1 本の bump の段で bump の値の欄を証明した（2026-11-20、17:02 に codex が使用上限に達したあとここで書いた。`V3C2BumpOne.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）。** `o_M(q − 1) = Ω_{a₀}`、`o_N(q − 1) = Ω_{s′}`（`chain_o_upg_next`）と、`w > 0` で `ω(Ω_w) = Ω_w`（`omega_Om_pos`）から: `c₀ + 1` の子の和は `Ω_{a₀}`（`N` では `Ω_{s′}`）なので、`grandRet` の接頭辞は空で、`grandOmega`・`bumpOmega` は新しい和の引数が `0` なので成り立つ（`omegaSide_Om`）。`1` と `v_M(r) < s′ < Ω_{s′} ≤ Ω_{a₀}` は `Ω_{s′}`・`Ω_{a₀}` に吸収されるので、`bumpRet` と `parentAdd` は空の接頭辞で成り立つ（`add_Om_absorb`、`retained_Om`。`P_1(c₀) = r` は `c2_anchor_facts`）。`bumpOne_path` は `BumpOne` から導出 `ChainPathS8` を作り、`hC2PathR8_of_R9` は `C2ChainPathR9` から葉 `C2ChainPathR8` を出す。
- **`C2ChainPathR9` は偽**（同じ日に `graft_c0dup.py` で見つけた。`c₀` の部分木を `c₀` の前に複製するもので、標準形の C2 の行列 3,516 個。`probe_chainres_c0dup.log`、`probe_sibchain.py`、`probe_sibchain.log`）。最小の例: 標準形 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)`（22 列、`n = 2, 3`）、`r = 11`、`q = 18`、`c₀ = 12`。`r` の子は `12, 15, 18` で、`15` は数えない子（`14` からの upgrade の行き先で topped）、`q − 1 = 17` は `c₀` でなく `15` の下にある。よって `c₀` から `q − 1` への道はなく、最上位の定理 `res48`〜`res70`（形 `C2ChainShape` とその言い直し）は偽の仮定を持っていた。これらの行列で `C2QCutA`・`C2QCutL` は成り立つ（`../probe_qcutl.py`）。変化は `17 → 16 → v(15)`（bump の項を通る）、upgrade `14 → 15` で `o(14) = Ω_{v(15)}` に入り、`c₀` まで上がる: C1 の `c1Lit_top` の場合 B の兄弟の鎖と同じ。
- **兄弟の鎖を測った**（`probe_sibchain.py`。9 集合、接頭辞の 2 世代、`graft_c0dup.json` の C2 の行列 12,298 個）: `c₀` が topped でないとき（7,876）は `q` は `r` の次の子で `q − 1` は `c₀` の下。`c₀` が topped のとき（`m = 1` が 4,418、`m = 2` が 3）は、`c₀` から `q` までの `r` の子は区画の鎖をなし、`SibChain` の欄がすべて成り立つ。
- **鎖に沿って証明した（2026-11-20、ここで書いた。`V3C2Sib.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）。** 区画で `v(u) = sf(v(r) + ω(1 + ω(o(u + 2))))`、`o(u + 2) = Ω_{v(u + 3)}`（upgrade）で、吸収から `v(u) = Ω_{v(u + 3)}`（`v_block`。`M` でも `N` でも。`M` の区画は `N` の区画: `sibBlock_N`）。区画についての帰納法で `v_M(c₀)`・`v_N(c₀)` は `v_M(q)`・`s′` に `Ω` を重ねたものなので `CutA s′ a₀ (v_M(c₀)) (v_N(c₀))`（`here` のあと `sub`。`sib_cut`）。`CL(c₀) = []` なので `o(c₀) = ψ_{v(c₀)}(0)`、根の一歩の引数は `0` で、`root_cut` から `C2QCutB`（`c2QCutB_of_sib`）。もう一方の場合は、前の帰着を同じ行列で使い（`pt_R8_of_R9` … `pt_R_of_R2`、ラッパーの点ごとの写し）、`c2QCutB_of_pathR` に渡す。最上位の定理 `translation_order_res61`・`translation_surj_res71`（`hCutB_of_R10`、`hVF21_of_R10`）。
- 残り: 形の場合分け（`c₀` が topped なら兄弟の鎖、そうでなければ数える段だけと `tgt` で `q − 1` は `c₀` の下。`c1-untop-path` の C2 版）と `AccLePHi`。`AccLePHi` の `acc ≠ 0` の場合は 872 回になり、すべて `acc ≥ y`（`probe_trigger_c0dup.log`）。
- [c1-untop-path](../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/c1-untop-path/README-ja.md)（C1、トップでない `c₀`）の C2 版であり、`N` での形も求める。
