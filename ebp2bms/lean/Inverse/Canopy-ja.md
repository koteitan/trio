[← Back](../README.md) | [Chinese (Simplified)](Canopy-zh-Hans.md) | [Chinese (Traditional)](Canopy-zh-Hant.md) | [English](Canopy.md) | [Japanese](Canopy-ja.md) | [Korean](Canopy-ko.md)

# ytosk の逆写像を和に広げる

[前の区間](Arch-ja.md) | [逆写像](CanopyOrder.lean) | [定義域と例](CanopyChecked.lean) | [階数保存に残る条件](CanopyReduction.lean)

w は omega、W_i = psi_i(0)、U(x) = psi_w(x) と書く。
Lean の入口は `Ytosk.Inverse.Canopy.run?`。入力は googology-lean の `Term`、出力は `Option Mat`。

## 入力と出力

[domain](CanopyChecked.lean) により、可算標準項で変換が成功するのは、次のいずれかを満たすときに限る。

- [Arch](ArchCut.lean) で証明済みの C = psi_0(U(W_w + 2)) 以下の項。
- 次の形の項。各 x_i は標準項とする。

      psi_0(U(W_w + x_1) + ... + U(W_w + x_k))
      k >= 1,  C >= x_1 >= ... >= x_k > 0

二つ目の形では、先頭に 000 を置く。各 x_i を Arch で変換し、全列の第 1 成分に 2 を足して 111 210 の後につなぐ。
二つの方法が使えるときの答えは一致する（[extends_old, extends_new](CanopyOrder.lean)）。

| x のリスト | 出力 |
|---|---|
| 2 | 000 111 210 200 200 |
| 3 | 000 111 210 200 200 200 |
| 2, 1 | 000 111 210 200 200 111 210 200 |
| w | 000 111 210 200 300 |

[run_sound](CanopyOrder.lean) は出力が標準行列で、ytosk の Val で元の項に戻ることを示す。
変換できた任意の 2 項の間では、正の有限回の展開で到達できることが変換の前後で同値になる。
[reach](CanopyOrder.lean) は trio、[bms_reach](CanopyChecked.lean) は googology-lean の bmsAllL 2 に対する定理である。

## 同じ番号の基本列項とはずれる例

    P = 000 111 210 200 200
    A = P 111 210 200
    t = U(W_w + 2)
    R = U(W_w)
    a = psi_0(t + U(W_w + 1))

ここでは n は行列のコピー数で、ψ の基本列も 0 から数える。
最後の 200 が消えると、最後に残った 111 210 は内部の 111 210 と違う値を持つ。

| n | expand A n | ytosk の評価値 | a[n] |
|---|---|---|---|
| 0 | P | psi_0(t) | psi_0(t) |
| 1 | P 111 210 | psi_0(t + U(W_1)) | psi_0(t + R) |
| 2 | P 111 210 111 210 | psi_0(t + R + U(W_1)) | psi_0(t + R + R) |

[branch_between](CanopyStep.lean) から、この例では任意の n >= 1 で次が成り立つ。

    a[n-1] < evaluate (expand A n) < a[n]

[interleave](CanopySup.lean) は、変換に成功した非空行列すべてについて、両側の展開先の値が互いに共終であることを示す。
ここで bmsAllL 2 の第 i 項はコピー数 i+1 に当たる。
[value_sup](CanopySup.lean) により、入力項の順序数は、これらの行列を評価して得た順序数にそれぞれ 1 を足したものの上限に等しい。

## 基本列の項自体を変換するとどうなるか

上の例の末尾 1 を変えた場合についても、前置部分の長さによらず次が成り立つ。

- 末尾が 1 のとき、コピー数 n >= 1 では上の厳密な不等式になる（[last_one](CanopyExact.lean)）。
- 末尾が y+1 で y > 0 のとき、どの n >= 0 でも a[n] を変換した行列と expand A n が一致する（[successor_commutes](CanopyExact.lean)）。
- 末尾が 1 より大きいときは、極限数の場合も含め、すべての正の番号の基本列項と行列の展開先が変換の対応に入る（[images](CanopyBridge.lean)）。

最後の場合、基本列項 a[n] の変換結果を B(n) と書く。
[sandwich](CanopyBridge.lean) により、任意の k >= 0 に対して k < i < j が存在し、次のように到達できる。各矢印は trio で正の有限回の展開を表す。

    B(j+1)  -->  expand A i  -->  B(k+1)

ここでは行列そのものの到達関係を比較しており、階数保存の仮定は使わない。

## 階数保存の残り

上の上限で用いたのは、展開先の行列を ytosk で読んだ値である。
行列自身の階数との一致は C までの全区間で証明済みで、C より上ではまだ一般に示せていない。

[rank_iff](CanopyReduction.lean) は、000 111 210 210 以下の全標準行列の階数保存と、次の条件 Tails が同値であることを示す。

- 000 111 210 200 200 より大きく 000 111 210 210 より小さい標準行列のうち、`trunk S` に 111 210 を 1 回以上つないだものを考える。
- S は `Good S` を満たす。つまり各ブロックの中身は非空で展開木の証明があり、全体の対応項も標準項である。
- この形の各行列について、そこからの展開木全体が `Certified` であることが残る。末尾の 111 210 の評価だけでは足りない。

この上端までの全区間と、今回 `run?` が扱える入力の集合は異なる。
