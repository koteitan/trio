[← Back](../README.md) | [Chinese (Simplified)](Arch-zh-Hans.md) | [Chinese (Traditional)](Arch-zh-Hant.md) | [English](Arch.md) | [Japanese](Arch-ja.md) | [Korean](Arch-ko.md)

# 000 111 210 200 200 までの逆写像と階数保存

[前の区間](Grove-ja.md) | [添字 omega+1 までに残る区間](OmegaPartition-ja.md) | [Lean の定理](ArchCut.lean)

w は omega、W_i = psi_i(0)、U(x) = psi_w(x) と書く。
上端は次の行列と項である。

    M = 000 111 210 200 200
    C = psi_0(U(W_w + 2))

[Arch.run_iff](ArchCut.lean) は、M 以下の全標準行列と C 以下の全可算標準項の間で、区間用の逆写像 segment.run? が ytosk の Val に一致することを示す。
同じファイルの rank_val で、出力行列の bmsAllL 2 による階数が入力項の Term.val に等しいことを示した。
locate_iff_rank は、入力項が C 以下か候補行列が M 以下なら、SRO からの接頭辞探索がその行列を返すことと階数の一致が同値であることを示す。

## 上端を二度展開する

    t = U(W_w + 1)
    R = U(W_w)
    L(h,m) = 000 (111 210 200)^h (111 210)^m

ここで ^h は列の組を h 回並べる意味である。
[child と descend](ArchLine.lean) より、M[h] = L(h,0)、L(h+1,0)[m] = L(h,m) となる。
[ArchTop](ArchTop.lean) で次の対応を証明した。h >= 1、m >= 0 とする。

| 行列 | ytosk の値 | 定理 |
|---|---|---|
| L(h,0) | psi_0(t*h) | triples_tree |
| L(h,m+1) | psi_0(t*h + R*m + U(W_1)) | line_tree |
| L(h,m+1) 111 | psi_0(t*h + R*(m+1)) | tail_tree |

h = 0 の下二行は [FanTop](FanTop.lean) で扱った。
末尾の 111 の効果は直前の列に依存する。L(h,0) では W_w が和に加わる。L(h,m+1) では直前の 210 が上げられて U(W_1) が R に変わり、末尾の 111 自身は和に加わらない。
[seedArg](ArchDiagonal.lean) はこの区別を使って 210 の展開に対応する基本列の初項を定める。

[arch_partition](ArchCut.lean) により A(w+1) 未満の証明に残る最初の区間の下端を M に引き上げられる。M より上の一般の場合は未証明である。
