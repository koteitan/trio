[← Back](../README.md) | [Chinese (Simplified)](Lift-zh-Hans.md) | [Chinese (Traditional)](Lift-zh-Hant.md) | [English](Lift.md) | [Japanese](Lift-ja.md) | [Korean](Lift-ko.md)

# psi_0(W_w + psi_0(W_w)) 以下の逆写像

[変換と証明](Lift.lean) | [区間に共通する性質](Interface.lean) | [前の区間](Stack-ja.md)

`H = psi_0(W_w)` とする。`Ytosk.Inverse.Lift.segment.convert` は
`psi_0(W_w + H)` 以下の可算標準項と、辞書順で `(000)(111)(100)(211)` 以下の標準行列との全単射。
上端と空行列を含む。[Ytosk.Val](../../../Ytosk/lean/Ytosk/Val.lean) をそのまま使う。

## 変換の規則

`x <= H` で、項 x に対応する行列を M とする。
`psi_0(W_w + x)` に対応する行列は、M の第1行の各成分に 1 を足し、先頭に2列 `(000)(111)` を付けたものになる（`run_wrap`）。

| x | M | psi_0(W_w + x) に対応する行列 |
|---|---|---|
| 0 | 空 | (000)(111) |
| w | (000)(100) | (000)(111)(100)(200) |
| psi_0(W_1) | (000)(110) | (000)(111)(100)(210) |
| H | (000)(111) | (000)(111)(100)(211) |

```lean
import Inverse.Lift
open Ytosk.Inverse.Lift Googology.Notation.ExBuchholz

#eval segment.run? (.psi .nil (.cons Term.tw .nil (.psi .nil Term.tW)))
-- some [(0, 0, 0), (1, 1, 1), (1, 0, 0), (2, 1, 0)]
```

`run?` は和を含む区間内の全標準項を扱う。区間外または非標準なら `none` を返す。
前の区間の変換結果と一致することは `extends_stack` で証明した。

## BMS の階数

[googology-lean の階数](https://github.com/koteitan/googology-lean/blob/main/Googology/Rank.lean) は、1回の展開で進める先の階数から決まる順序数。
[3行 BMS](https://github.com/koteitan/googology-lean/blob/main/Googology/Trans/BMS/common/AllL.lean) では、空行列が停止状態になる。

```text
rank([]) = 0
rank(M)  = sup { rank(M[n]) + 1 | n = 0, 1, 2, ... }   (M が空でないとき)
```

ここで `M[n]` は `bmsAllL 2` の添字 n による展開。ytosk の BM4 でのコピー数は n+1。
BM4 はコピー数 0 も許す。両者の階数の一致は [bm4_rank](../Inverse.lean) で証明済み。

- `Cut.rank_injective` は SRO 未満の標準行列すべてについて、階数が同じなら行列も同じことを示す。
- `Lift.run_iff_rank` は、可算標準項 a と SRO 未満の標準行列 M の少なくとも一方が今回の区間に入るとき、次の同値を示す。

```text
segment.run? a = some M  <=>  rank(M) = Term.val(a)
```

両方が区間外のとき、左辺は常に偽なので、この同値は主張していない。

## 共終性と残る問題

`goals` では、単射性・全射性・共終性・階数保存を追加の仮定なしに証明した。
1回の展開の保存と展開との可換性には [以前と同じ反例](../README-ja.md) がある。
全3行行列を行き先とする `goalsAll` では、さらに全射性に反例がある。

`rank_inverse_iff_above` は、SRO 未満全体で階数を保つ逆写像が全単射になるための必要十分条件を示す。
対象は今回の上端より辞書順で大きく、かつ末尾がゼロ列でない SRO 未満の標準行列 M。
その評価値 v(M) が標準項で、任意の自然数 k に対して次を満たすコピー数 n が存在することが未証明。

```text
n >= k + 2
v(M)[k] <= v(expand M n) < v(M)
```
