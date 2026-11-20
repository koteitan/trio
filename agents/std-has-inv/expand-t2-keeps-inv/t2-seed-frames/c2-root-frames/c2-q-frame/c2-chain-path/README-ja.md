[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-path

C2 の場合: `c₀` から `q − 1` への道は `M` と `M[n]` で数える段と bump の段からなり、各段で `M` と `M[n]` の違いは右端にある（`C2ChainPathR6`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`N = M[n]` とその付値 `σ`（`Cons`、`Good3`）、`s′ = qnS = v_N(q)`、`a₀ = v_M(q)`。このとき `CL_M(r) = pre ++ [c₀]` で `c₀ ≠ q − 1` であり、`c₀` から `q − 1` への道の導出 `ChainPathS6 … (q − 1) c₀` があって、その段が側の条件を持つ:
- 数える段 `a → b`（`CountLink`: `b` は `M` と `N` で `a` の最後の数える子）で、`b ≠ q − 1` かつ `CL_M(b) ≠ []` のとき（`CountSideR6`）: `y`、`y′` を `o_M(b)`、`o_N(b)` の引数、`acc` を `b` の前の `a` の状態として、
  - `RightEnd`: `y = P + t`、`y′ = P + t′`、`t′ < t` は単項で、`t` と `t′` の添字が同じか、`t′ = Ω_{s′}` かつ `t < Ω_{v(b)+1}`。
  - `AccLeP`: `acc < y` なら `acc ≤ P`。
- bump の段 `a → c`（`BumpLink`: `M` と `N` で、`a` の最後の子 `j` は bump の子で、`c` は `j` の最後の子）と `BumpSideR2`: `grandRet`・`bumpRet`・`parentAdd`（`Retained`: 変わらない前の加数に変わる最後の加数を足すとき、頭の段が `s′` 以上の共通の接頭辞が残る）、`grandOmega`・`bumpOmega`（`OmegaSide`: 2 つの和の `omega` は頭の引数の低い側の分岐を切り替えない）。
- `r` で、`CL_M(c₀) ≠ []` のとき: `c₀` に対する `r` の一歩で `RightEnd` と `AccLeP`。

Lean: `C2ChainPathR6`、`ChainPathS6`、`CountSideR6`、`RightEnd`、`AccLeP`（`V3C2StepCore.lean`）。`BumpSideR2`（`V3C2BumpList.lean`）。`CountLink`、`BumpLink`、`Retained`、`OmegaSide`（`V3C2ChainAsm.lean`）。名前空間 `Ytosk.AC2`。最上位の定理 `translation_order_res57`・`translation_surj_res67`（`V3C2StepCore.lean`）の仮定 `hC2PathR6`。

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
- 残り: `RightEnd`（codex の作業 44: 切り取りの右端の形を鎖に沿って運ぶ）、`AccLeP`、bump の値の欄、そして道の形そのもの。`t` が低いときの `AccLeP` は `o_M(b)` の標準性から出るはず（そのとき `y` の最後の加数は `o_M(b)` 以下で、`acc` の加数はどれも `o_M(b)` 以上）。`t` が高いとき（1,646 段）の理由はまだ分からない。
- [c1-untop-path](../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/c1-untop-path/README-ja.md)（C1、トップでない `c₀`）の C2 版であり、`N` での形も求める。
