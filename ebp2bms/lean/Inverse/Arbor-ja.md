[← Back](../README.md) | [Chinese (Simplified)](Arbor-zh-Hans.md) | [Chinese (Traditional)](Arbor-zh-Hant.md) | [English](Arbor.md) | [Japanese](Arbor-ja.md) | [Korean](Arbor-ko.md)

# 000 111 210 210 110 221 320 までの階数保存

[前の区間](Arch-ja.md) | [今回解決した条件](Canopy-ja.md) | [区間全体の定理](ArborFinal.lean) | [次の区間](OmegaPartition-ja.md)

[Canopy](Canopy-ja.md) の最後に残っていた条件 `Tails` を [ArborTop.lean](ArborTop.lean) で証明した。
これにより、下表の各行で、左の行列以下の**すべての標準行列**と、右の項以下の**すべての可算標準項**との対応が得られた。
w は omega、W_i = psi_i(0)、U(x) = psi_w(x) とする。

| 行列の上端 | 項の上端 | 証明 |
|---|---|---|
| 000 111 210 200 200 | psi_0(U(W_w + 2)) | [ArchCut](ArchCut.lean) |
| 000 111 210 210 | psi_0(U(W_w + W_1)) | [ArborCut](ArborCut.lean) |
| 000 111 210 210 110 221 320 | psi_0(U(W_w + W_1) + psi_1(U(W_2))) | [ArborFinal](ArborFinal.lean) |

## 変換と階数

Lean では `Inverse.ArborFinal` を import し、`Ytosk.Inverse.Canopy.Larger` を使う。
以下はすべて [ArborFinal.lean](ArborFinal.lean) にある。全域についての仮定 `Desc3` と `EvalCof` は使わない。

| 名前 | 内容 |
|---|---|
| `formula`、`run_top` | 上端の項の式とその変換結果 |
| `segment_domain`、`run_iff` | 区間用の逆写像 `segment.run?` の定義域と、ytosk の `Val` による出力の特徴付け |
| `rank_all` | 各行列の評価値が標準項で、その順序数は行列自身の階数に等しい |
| `rank_val` | 変換結果を googology-lean の `bmsAllL 2` に埋め込んだときの階数は入力の `Term.val` に等しい |
| `succeeds`、`search_iff` | SRO から始める `search` は十分な探索回数で成功し、区間用の逆写像と一致する |
| `locate_iff_rank` | 接頭辞探索 `Locate.run` が候補行列を返すことと階数の一致が同値になる。入力か候補の少なくとも一方が区間内ならよい |
| `cofinal` | 出力行列の任意の一段の展開先に対して、入力の一段の展開先を選び、その変換結果から行列側の展開先に有限回で到達できる。0 回も許す |
| `onto` | 区間内の各標準行列に接頭辞探索での原像がある |

同じ番号の一段展開どうしが常に一致するという主張は含めていない。[最後の引数が 1 になる例](CanopyExact.lean) では評価値が隣り合う基本列項の間に入る。
前回の和の直接変換 `Canopy.run?` についても、[direct_rank と direct_locate](ArborCut.lean) で階数保存と接頭辞探索との一致を示した。区間全体を扱う入口は `Canopy.Larger.segment.run?` である。

## Tails の証明

各 M_i は空でない標準行列で、展開木の証明と値 x_i が与えられているとする。lift2 は全列の第 1 成分に 2 を足す操作とする。

    P = 000 (111 210 lift2(M_1)) ... (111 210 lift2(M_k))
    A = U(W_w + x_1) + ... + U(W_w + x_k)

psi_0(A) は標準項とする。R = U(W_w) と置く。n >= 0 のとき、次の 2 行の差が重要になる。

| 行列 | ytosk の値 |
|---|---|
| P (111 210)^(n+1) | psi_0(A + R*n + U(W_1)) |
| P (111 210)^(n+1) 111 | psi_0(A + R*(n+1)) |

末尾の 111 は、直前の 210 の寄与を変える。これを使って、ブロックの中身が消える場合も基本列に対応する行列を作れる。
以前の [Arch](Arch-ja.md) は M_i がすべて 000 の場合を扱っていた。

1. [ArborBase](ArborBase.lean) と [ArborPath](ArborPath.lean) で、前置部分を任意のブロック列に広げ、コピーと列の評価を証明した。
2. [ArborFocus](ArborFocus.lean) の `blocks_end` は、最後の M_i が後続数か極限数かで場合分けする。後続数で中身が消えるときは上表の 2 行目を使う。極限数では M_i 自身の基本列を使う。[ArborResolve](ArborResolve.lean) がこれらを内部の展開に適用する。
3. [ArborRows](ArborRows.lean) と [ArborDiagonal](ArborDiagonal.lean) で、P までの証明から、P に 111 210 を任意の正の回数つないだ行列までの証明を作った。
4. [ArborTop](ArborTop.lean) の `complete` は行列の到達関係に沿った整礎帰納法を使う。P は尾を付けた行列より小さいので、前項で必要な P の証明は帰納法の仮定から得られる。これで `Tails` が従う。
5. [ArborNext](ArborNext.lean) の `large_solved` は、条件を満たす大きな前置部分に 110 221 320 を付けた場合を扱う。これを 000 111 210 210 に適用して最後の行まで広げた。

## 残る区間

[arbor_partition](ArborFinal.lean) により、[OmegaPartition](OmegaPartition-ja.md) の最初の区間で残る部分を次の範囲に絞った。

    000 111 210 210 110 221 320 より上
    000 111 210 310 まで

その上端の値は psi_0(U(U(W_1))) である。これより上の区間も残っており、SRO 未満の全域での階数保存は未証明である。
