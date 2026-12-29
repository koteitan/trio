[← Back](../README.md) | [Chinese (Simplified)](Index-zh-Hans.md) | [Chinese (Traditional)](Index-zh-Hant.md) | [English](Index.md) | [Japanese](Index-ja.md) | [Korean](Index-ko.md)

# googology-lean の変換を基本列の各項まで広げる

[添字 omega+1 の区間分割](OmegaPartition-ja.md) | [全展開先の上界](Shield-ja.md) | [A(w+1) 以下でもう 1 手たどる](OmegaBundle-ja.md) | [階数の証明](../../../rank.md) | [接頭辞探索](Locate-ja.md) | [既に階数の分かる区間](Fan-ja.md)

`W_b = psi_b(0)`、`A(b) = psi_0(W_b)` と書く。添字 b は 0 以上 epsilon_0 未満の標準項とする。

[元の写像](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/TrioReach.lean) は A(b) を入力に取る。後続添字では、基本列の途中で定義域を外れる。そのため元の定義域に限った共終性には反例がある。

[IndexExtension.lean](IndexExtension.lean) の `Ytosk.Inverse.Index.Extension.convert?` は A(b) とその全ての基本列項を変換する。これを f と書く。入力は googology-lean の Term で、出力は Option Mat である。範囲外なら none を返す。この範囲は domain_iff と convert_iff で証明した。

| 入力 | f の出力 |
|---|---|
| 自然数 n | (000) を n 個 |
| A(0) = omega | (000)(100) |
| A(b), b > 0 | 元の exbToTrio と同じ行列 |
| A(b+1) の第 n 基本列項 | towerMatrix b n |

A(0) だけ元の出力を修正した。元の空行列の値は 0 なので omega には対応しない。[val_iff](IndexGoals.lean) と [run_iff](IndexTrace.lean) は元の出力が正しい条件を b > 0 と特定する。

## どの性質を証明したか

- [convert_val](IndexExtension.lean) により、成功時の行列は標準形で、ytosk の Val は入力に等しい。
- [reach と compare_rank](IndexOrder.lean) により、変換できる任意の 2 項の間で、1 回以上の有限展開による到達と階数の大小が双方向に対応する。
- [input と cofinal_at](IndexCofinal.lean) により、全ての A(b) で次の 2 条件が成立する。

```text
A(b) -> c       なら f(A(b)) ->+ f(c)
f(A(b)) -> M    なら ある c で A(b) -> c かつ f(c) ->* M
```

矢印は googology-lean の exbOT と bmsAllL 2 の展開を使う。+ は 1 回以上、* は 0 回以上を表す。2 条件から rank_at が階数保存の帰納法の 1 段を証明する。全域の Desc3 や EvalCof は使わない。

## 後続添字で何が起きるか

`T(b,n) = psi_0(psi_b^(n+1)(0))` とする。これは A(b+1) の基本列の第 n 項である。
行列側で f(A(b+1)) の第 n 展開を D(n) とする。ここで n は 0 から数え、ytosk ではコピー数 n+1 となる。

| b | 行列の順序 |
|---|---|
| 0 | f(T(0,n)) = D(n+1) |
| 後続 | f(T(b,n)) = D(n) |
| 正の極限 | f(T(b,n)) < D(n) < f(T(b,n+1)) |

正の極限の場合、D(n) の末尾には横に伸びる列がある。その後に A(b) の最後の加法単位から先頭列を除いた部分をもう一度置くと、f(T(b,n+1)) になる。[IndexReplay.lean](IndexReplay.lean) はこの複製が BM4 展開で実現できることを示す。

例えば b = omega の場合は次の順になる。

```text
f(T(b,0))   (000)(111)
D(0)        (000)(111)(210)
f(T(b,1))   (000)(111)(210)(111)
D(1)        (000)(111)(210)(310)
```

[IndexPair.lean](IndexPair.lean) は複製した目印の列が末端の添字を決め、親の和には重複して入らないことを示す。[tower_val](IndexTwin.lean) は全ての b と n について読み戻しを証明する。[tower_cofinal](IndexTower.lean) では、任意の D(k) に対して、いくらでも大きい n で f(T(b,n)) から D(k) に到達できる。

[interleave と value_eq](IndexLocal.lean) は正の全添字で、元の行列の展開先の ytosk 値と基本列が互いに共終であり、入力の階数が「展開先の値に 1 を足したものの上限」に等しいことを示す。展開先の行列の階数と ytosk 値との一致は別に証明する必要がある。

## 階数が一致する範囲

[IndexRank.lean](IndexRank.lean) の below は、変換できる項のうち T(omega,1) 以下の全てについて階数の一致と接頭辞探索の成功を証明する。特に有限添字の塔は全て含む。

reduction により、f の定義域全体での階数保存は、ちょうど次の 2 群での階数保存に帰着する。

- T(omega,n) で n >= 2
- T(b,n) で omega < b < epsilon_0 かつ n >= 1

n = 0 は A(b) そのものである。元の正の添字の階数は googology-lean の trioSource_rank_reduction で omega より上の後続添字の場合に帰着する。そこで [tower_rank](IndexTower.lean) を使う。任意に高い塔で階数が等しければ、その上限である A(b+1) の階数も一致する。

上の 2 群の証明と、任意の可算標準項に対する [接頭辞探索](Locate-ja.md) の全域証明は残っている。

## omega を添字に持つ塔の基本列

[omega_segment](OmegaDomain.lean) は f の定義域で A(omega+1) 以下の全ての入力について、接頭辞探索が f と同じ行列を返すことを証明する。さらに各入力で、基本列の各項と行列の各展開先の両方について探索が成功する。これが [Closed](LocateClosed.lean) で、上の到達と共終性の 2 条件を含む。

T(omega,n+1) の例を詳しく見る。U(x) = psi_omega(x) とすると、基本列の第 k 項は psi_0(U^(n+1)(W_k)) である。行列側の展開では、次のように番号が一つずれる。

| T(omega,2) での操作 | 行列 | 対応する基本列項 |
|---|---|---|
| 展開前 | (000)(111)(210)(310)(111) | |
| 接頭辞探索で得た第 0 項の像 | (000)(111)(210)(300) | 0 |
| bmsAllL 2 の第 0 展開 | (000)(111)(210)(310) | 1 |
| bmsAllL 2 の第 1 展開 | (000)(111)(210)(310)(110)(221)(320)(420) | 2 |

- [expand_top](OmegaTower.lean) は n+1 本の横列を含むブロックを、1 行目と 2 行目の値を 1 ずつ増やして複製することを示す。
- [eval_step](OmegaRead.lean) と [match_step](OmegaSteps.lean) により、k+1 コピーを作ると最後のコピーの添字が k+1 になり、全体の値が第 k+1 基本列項に等しくなる。[no_match](OmegaSteps.lean) は第 k 基本列項との不一致を示す。
- [first_hit](OmegaHit.lean) は 1 コピーの最後の列 (n+2,1,0) を (n+2,0,0) に替えると第 0 項になることを示す。これで全ての自然数 k に対して [child](OmegaClosed.lean) が基本列項の行列を与える。
- [bound](OmegaPrefix.lean) はコピー途中の全ての接頭辞の値が完成後の値より小さいことを示す。これを使って [positive と closed](OmegaClosed.lean) が残りの探索を保証する。

[rank_at](OmegaSteps.lean) により、固定した n でいくらでも大きいコピー数について行列の階数と値が一致すれば T(omega,n+1) の階数が一致する。さらにそのような n がいくらでも大きく取れれば、successor_rank により A(omega+1) の階数も一致する。ここで仮定したコピー後の行列の階数は未証明である。

## さらに一度展開するとき

T(omega,n+2) の第 k+1 基本列項を S とする。n と k は任意の自然数である。S の第 j 基本列項の像を C(j)、S の像の bmsAllL 2 による第 j 展開を D(j) とする。

[second と middle](OmegaWindow.lean) で次を証明した。

- C(0) は T(omega,n+2) の第 k 基本列項の像に等しい。
- C(j+1) は D(j+1) の末尾に一列だけ足した行列で、D(j+2) の真の接頭辞である。
- したがって D(j+1) < C(j+1) < D(j+2) となる。ここで小さい行列には大きい行列から有限回の展開で到達できる。

例えば n = k = 0 なら S の像は (000)(111)(210)(310) である。

| 行列 | 列の並び |
|---|---|
| D(0) | (000)(111)(210) |
| D(1) | (000)(111)(210)(300)(411)(510) |
| C(1) | (000)(111)(210)(300)(411)(510)(600) |
| D(2) | (000)(111)(210)(300)(411)(510)(600)(711)(810) |

[between](OmegaActual.lean) では、S の第 j 項と第 j+1 項の間に D(j+1) の値が入ることを示した。[trail_bound](OmegaTrail.lean) は D(j) の全ての真の接頭辞が D(j) より小さい値を持つことを示す。[second_hit と sub_closed](OmegaSeek.lean) により、全ての C(j) と D(j) で接頭辞探索が成功する。D(j) の方は、その行列の ytosk 値を入力にしたときの結果である。

[rank_of_cofinal](LocateRank.lean) と [sub_rank](OmegaRank.lean) により、いくらでも大きい j について C(j+1) と D(j+1) の少なくとも片方で行列の階数と値が一致すれば、S でも一致する。j によってどちらを使うかを変えてよい。この条件を満たすことが、二段目の階数の証明に残っている。

## 拡張した定義域での共終性の限界

[search と convert_run](IndexSearch.lean) は b < epsilon_0 の全域で、f が行列 M を返すなら、接頭辞探索も列数に応じた予算で M を返すことを示す。さらに source_closed により、A(b) の基本列項と f(A(b)) の展開先は全て接頭辞探索で扱える。

一方、共終性の証人を f の定義域から選ぶ場合は、[cofinal_iff と step_closed_iff](IndexGapDomain.lean) により、次の三条件が同値である。

1. 入力は自然数または A(b) である。
2. 入力の基本列項が全て f の定義域に入る。
3. f の定義域に限った共終性がその入力で成り立つ。

T(b,n+1) より小さい定義域の項には最大元 T(b,n) がある。ところが f(T(b,n+1)) は一度の展開で f(T(b,n)) より大きな行列に移れる。この行列に届く証人は定義域の中にない。escapes は定義域を外れる基本列項の存在を、misses は像に入らない展開先の存在を示す。例えば上で調べた T(omega,2) では、そのような項も行列も接頭辞探索で扱える。

[checked](IndexChecked.lean) に googology-lean の TransGoals 形式で結果をまとめた。単射性は証明済み。1 手の保存、可換性、全射性、定義域に限った全点での共終性には反例がある。階数の等しさは未解決で、rank_goal_iff が上記の 2 群に帰着することを示す。

## 後続添字の塔の基本列

[SuccReach.lean](SuccReach.lean) の child は、全ての b < epsilon_0 と自然数 n, j について、T(b+1,n+1) の第 j 基本列項の逆像 C(j) を返す。D(j) は T(b+1,n+1) の像の bmsAllL 2 での第 j 展開とする。コピー数は j+1 である。

    D(j) < C(j) < D(j+1)

child_val が ytosk の Val との一致を、child_between が上式の両側の有限回の到達を証明する。従って基本列項の像へ下れる（child_step）。また全ての展開先 D(j) に対して、同じ j の C(j) から D(j) へ下れる（child_cofinal）。この共終性では、先の f の定義域をさらに広げた。

### 作り方

[最初の展開](SuccContext.lean) D(0) は T(b+1,n) の像である。D(j+1) の先頭から D(j) の長さより 1 列多く取ったものを H(j) とする。

- b が 0 または後続順序数なら C(j) = H(j) となる。[simple_hit](SuccTip.lean) により接頭辞探索でも得られる。
- b が正の極限順序数なら H(j) の値は目標より真に小さい。[tip_iff](SuccExact.lean) が 1 列だけ足す方法の成立条件を厳密に与える。C(j) は H(j) の末尾に b の最後の目印をもう一度付けたものとなる。[tagged_roots](SuccLimit.lean) と [tagged_standard](SuccReach.lean) がこの作り方と標準性を保証する。接頭辞探索による C(j) の再現はこの場合に未証明である。

例えば n = 0, j = 0 なら次のようになる。

| b | D(0) | C(0) | D(1) |
|---|---|---|---|
| 0 | (000)(110) | (000)(110)(200) | (000)(110)(200)(310) |
| omega | (000)(111)(210)(320) | (000)(111)(210)(320)(410)(111) | (000)(111)(210)(320)(410)(520) |

[raw_between](SuccActual.lean) は行列の値と googology-lean の基本列を直接比較する。no_match によりどんな i と j でも D(i) の値は第 j 基本列項と異なる。全ての D(j) と H(j) は、それぞれの値を入力にしたとき接頭辞探索で得られる（[copy_hit と tip_hit](SuccInterval.lean)）。

### 階数への帰着

[value_eq](SuccRank.lean) が次を証明する。

    P(T(b+1,n+1)) = sup_j (value(D(j)) + 1)
    B(f(T(b+1,n+1))) = sup_j (B(D(j)) + 1)

ここで value は ytosk で読み取った項を順序数で解釈したもの。rank_iff は左右の階数の一致と、右辺の 2 列が互いに共終になることの同値性を示す。[rank_two](SuccInterval.lean) により、いくらでも大きな n について、いくらでも大きな j で D(j) と H(j) のどちらかの階数と値が一致すれば、元の変換の A(b+2) での階数保存が従う。

## 基本列をもう一段たどる

[NextConvert.lean](NextConvert.lean) の `Ytosk.Inverse.Index.NextLayer.convert?` を g と書く。
入力は項そのもの。どの項の基本列に現れたか、何番目の項かを指定する必要はない。

- f で成功する入力では同じ行列を返す（extends_first）。
- f の定義域にある 0 以外の任意の a について、a の第 0 項を含む全ての基本列項を変換できる（step）。
- [Graph.val と Graph.reach](NextGraph.lean) により、g の全域で ytosk の Val が入力と一致し、有限回の展開による到達を保存、反映する。Graph.compare_rank で階数の大小も対応する。
- f の定義域の全ての a で、f(a) のどの展開先にも、そこへ下れる g(b) がある。b は a の基本列項に選べる（cofinal_at）。ここで証人 b に使う定義域は g のもの。

以下では a = T(b,n+1) とし、a の第 i 基本列項を c(i)、f(a) の bmsAllL 2 での第 j 展開を D(j) と書く。D(j) のコピー数は j+1。

| b | g での変換方法 |
|---|---|
| 0 | A(1) 未満の全項を既存の証明済み区間で変換する |
| 後続 | [SuccDecode](SuccDecode.lean) が添字、塔の高さ、基本列の番号を復元する。全ての i で D(i) < g(c(i)) < D(i+1) |
| 最後の加法単位が omega^t で t が正の極限 | [BandStep](BandStep.lean) と [BandZero](BandZero.lean) が全ての i の接頭辞探索の成功を証明する |
| 最後の加法単位が omega^(t+1) | [LinkSteps](LinkSteps.lean) により g(c(j+1)) = D(j)。[LinkFirst](LinkFirst.lean) が第 0 項を計算し、f(T(b,n)) < g(c(0)) < D(0) を証明する |

極限添字の判定は [BandCases](BandCases.lean) による。
[NextDecode](NextDecode.lean) の number は b の最後の指数をたどって基本列番号を復元する。
[NextConvert](NextConvert.lean) の convert_iff は成功する入力と出力を [NextGraph](NextGraph.lean) の Graph で特徴づける。
[both](NextCofinal.lean) によって両側の任意の展開先以上にある対応対が取れる。

### 最後の指数が後続の場合の第 0 項

b = a + omega^(t+1) のとき、b の第 0 基本列項は a になる。
[LinkFirst.matrixAt](LinkFirst.lean) は b の行列に続く n+1 列のうち、最後の列の第 2 成分を 1 下げる。
a が正なら a の最後の加法単位の目印をその後ろにもう一度付ける。
n = 0 での例を示す。

| b | g(c(0)) |
|---|---|
| omega | (000)(111)(200) |
| omega + omega | (000)(111)(210)(321)(410)(111) |

### g の定義域に限った共終性

[accepted_iff](NextDomain.lean) により、g の定義域は A(1) 未満の全項と、元の A(b) から基本列を 0 回、1 回、2 回たどった全項の和集合である。
[cofinal_iff と step_closed_iff](NextBoundary.lean) は、g で変換できる x について次の三つが同値と示す。

- x は f の定義域にあるか、A(1) 未満である。
- x の全ての基本列項が g で変換できる。
- g(x) のどの展開先にも、そこへ下れる g(y) がある。y は x の基本列項である。

それ以外の各点 x では [Point.prev](NextGap.lean) が g の定義域内で x の直前の項を与える。
[Point.live](NextLive.lean) によると g(x) の最終列は (000) 以外なので、その直前の項の像を真に超える展開先を取れる。
この展開先は g の像に入らない。これは定義域を g に限ったときの反例である。

### 展開先を使った階数計算

[IndexDescent](IndexDescent.lean) は f の定義域全体で、コピー数 0 も含めた全展開の値の標準性、親からの真の降下、コピー数に関する広義単調性を証明する。空でない出力では行列を展開して読み取った値の列と入力の基本列が互いに共終である。

[IndexSup](IndexSup.lean) は上記の二つの上限の式を空でない全ての f(a) に一般化した。
[NextRank](NextRank.lean) の rank_of_children は、g で変換できる a の基本列項の階数保存から a の階数保存を導く。
rank_of_points は f の定義域を超えて今回追加した Point の階数保存を仮定する。[NextChecked](NextChecked.lean) の rank_goal_iff により、g の全域の階数保存は、[Fan の区間](Fan-ja.md) を超える Point での階数保存と同値である。ここが未証明である。
同ファイルの checked は googology-lean の TransGoals 形式で単射性の証明、1 手の保存、可換性、全射性、定義域内の全点での共終性への反例をまとめている。
