[← Back](../README.md) | [Chinese (Simplified)](Grove-zh-Hans.md) | [Chinese (Traditional)](Grove-zh-Hant.md) | [English](Grove.md) | [Japanese](Grove-ja.md) | [Korean](Grove-ko.md)

# 000 111 210 200 111 210 までの逆写像と階数保存

[全域で残る入力項](Width-ja.md) | [A(w+1) 以下でもう 1 手たどる](OmegaBundle-ja.md) | [前の区間](Weak-ja.md) | [区間の定理](GroveCap.lean) | [項を分けて変換する関数](GroveConvert.lean) | [全域の課題](Forest.lean)

行列の 1 列を 3 桁で書く。w は omega、W_i は psi_i(0)、U(x) は psi_w(x) とする。

    F = 000 111 210 200
    t = U(W_w + 1)
    D = F 111 210
    c = psi_0(t + U(W_1))

[Diagonal.run_iff](GroveCap.lean) により、区間用の逆写像は、D 以下の標準行列を、ytosk の Val に従って 0 以上 c 以下の標準項に対応させる。両端を含む。
同じファイルの rank_val で、出力行列の bmsAllL 2 での階数と入力項の Term.val の一致を示した。
locate_iff_rank は入力項が c 以下か候補行列が D 以下なら、接頭辞探索がその行列を返すことと階数の一致が同値であることを示す。

## 入力を分けて変換する

入力が次の形のときは、各 x_i を別々に変換できる。

    psi_0(t + U(x_1) + ... + U(x_k))

各 x_i は W_1 未満とする。[valid_iff](GroveConvert.lean) により、上の項が標準形になる必要十分条件は次の二つ。

1. 全ての x_i が標準項で、x_i < c である。
2. x_1 >= ... >= x_k である。同じ値が続いてもよい。

[convert?](GroveConvert.lean) はこの条件を調べる。満たすなら F から始め、各 x_i について 111 を 1 列置き、x_i の逆像の全ての列の第 1 成分を 2 増やして続ける。

```lean
import Inverse.GroveConvert
open Ytosk Ytosk.T Ytosk.Inverse.Grove.Diagonal

#eval convert? [one,z]
-- some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0),(1,1,1)]
#eval convert? [z,one]
-- none
```

convert_spec は区間用の逆写像との一致、convert_rank は階数保存、Valid.search は接頭辞探索との一致を与える。
[組み立ての証明](GroveAssembly.lean) では、小さい行列を何度でもコピーできることを使って、出力全体が標準行列になることを示した。

## 上端での展開

M[n] は BM4 のコピー数 n での展開を表す。

| M | 値 |
|---|---|
| F | psi_0(t) |
| F 110 221 320 300 220 | psi_0(t + W_2) |
| F 111 | psi_0(t + W_w) |
| F の後ろに 111 を n 個 | psi_0(t + W_w * n) |
| F 111 200 | psi_0(t + U(1)) |
| D | c |

- [GroveTower](GroveTower.lean) では 220 の展開で、深さだけが増える 4 列のコピーを扱う。b(0) = 0、b(n+1) = psi_1(t + b(n)) とすると、第 n 展開の値は psi_0(t + b(n)) である。[GroveCut](GroveCut.lean) の line_run はこの行列を接頭辞探索で得る。
- [GroveHigh](GroveHigh.lean) では 111 の展開で、深さと添字が共に増える。第 n+2 展開の値は psi_0(t + psi_(n+1)(t)) である。第 0 展開は空行列、第 1 展開は F である。
- [GroveMarkers](GroveMarkers.lean) の expansion と fs_eq により、F 111 200 の第 n 展開は F に 111 を n 個付けたもので、値は基本列の第 n 項に一致する。
- [GroveCap](GroveCap.lean) の iter_tree は D[n+1] の値が a(n) であることを示す。ここで a(0) = psi_0(t + W_w)、a(n+1) = psi_0(t + U(a(n))) である。iter_run は a(n) の逆像が D[n+1] となることを示す。

## 全域に残る条件

[GroveStandard](GroveStandard.lean) の Peak.rule は先頭を F に固定せず、条件を満たす先頭部分の後ろに 110 221 320 300 220 を付ける場合を扱う。
[Diagonal.complete_above](GroveCap.lean) により、全域の目標 Forest.Complete は次の命題と同値である。

    全ての標準行列 B について、B より小さい行列の証明があり、
    Weak.Blocks.Pending Peak.rule B かつ rank D < rank B ならば、
    evaluate B が標準項となり、rank B = BMRank.value (evaluate B) が成り立つ。

この最後の一般命題は未証明である。
