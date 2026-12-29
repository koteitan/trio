[← Back](../README.md) | [Chinese (Simplified)](Inlay-zh-Hans.md) | [Chinese (Traditional)](Inlay-zh-Hant.md) | [English](Inlay.md) | [Japanese](Inlay-ja.md) | [Korean](Inlay-ko.md)

# 000 111 210 210 110 221 320 300 411 510 510 210 310 400 までの階数保存

[前の区間](Arbor-ja.md) | [区間全体の定理](InlayCut.lean) | [残る区間の分割](OmegaPartition-ja.md)

行列の各列を 3 桁で書き、列の連結を空白で表す。次の表の各行で、左の行列以下の全標準行列と、右の項以下の全可算標準項が対応する。

    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    P = 000 111 210 210
    Q = P 110 221 320 300 411 510 510

| 行列の上端 | 項の上端 |
|---|---|
| P | C |
| P 110 221 320（前回） | psi_0(A + psi_1(U(W_2))) |
| Q | psi_0(A + psi_1(B)) |
| Q 210 | psi_0(A + psi_1(B + W_1)) |
| Q 210 310 | psi_0(A + psi_1(B + psi_1(W_1))) |
| Q 210 310 400（今回） | psi_0(A + psi_1(B + psi_1(psi_1(1)))) |

## 上端での展開

最後の行の行列を R、対応する項を t とする。[expand_roof と eval_expand](InlayCut.lean) は、すべての自然数 n について次の 2 式を証明する。

    R[n] = Q 210 (310 を n 個)
    evaluate(R[n]) = t[n] = psi_0(A + psi_1(B + psi_1(W_1 * n)))

たとえば R[0] は Q 210、R[1] は Q 210 310、R[2] は Q 210 310 310 となる。
この添字ごとの一致を証明したのは上端 R である。区間全体については、以下の共終性を使う。

## 変換の性質

`Inverse.InlayCut` を import し、`Ytosk.Inverse.Inlay.Bound` の定理を使う。
全域での降下性や共終性の仮定は要らない。

| 定理 | 内容 |
|---|---|
| `rank_all`、`rank_val` | 各行列の階数と評価値の表す順序数が一致する。逆変換の出力を googology-lean の `bmsAllL 2` に埋め込んでも入力の階数を保つ |
| `run_iff`、`extends_segment` | 区間内での逆変換を ytosk の `Val` で特徴付ける。以前の区間での出力は変わらない |
| `search_iff`、`agrees` | SRO からの探索は十分な回数で成功し、その後も同じ行列を返す |
| `locate_iff_rank` | 入力項か候補行列の少なくとも一方が区間内なら、接頭辞探索がその候補を返すことと階数の一致が同値になる |
| `onto`、`cofinal` | 各行列に原像がある。出力行列の任意の一段の展開先へ、入力項の一段の展開先を選んで変換した行列から 0 回以上の展開で到達できる |

## 証明の組み立て

1. [InlayStep](InlayStep.lean) では P を 3 段持ち上げた 300 411 510 510 を扱う。引数が C より小さいときは前の区間の証明を使える。C 自身はその基本列を通して扱う。
2. [InlayClose](InlayClose.lean) の `Front.close` は、証明済みの行列を 2 段持ち上げて末尾に追加する。[InlayLimit](InlayLimit.lean) の `diagonal` は、その追加を反復して得る基本列から上端の対応を導く。
3. [InlayBranch](InlayBranch.lean) の `add_all` は、210 の下で、すでに読める部分に任意の証明済み行列を 3 段持ち上げて追加する。後続数なら直前の行列を含むブロックを複製する。極限なら引数の基本列項を使い、行列の展開先を上から覆う。
4. [InlayRun](InlayRun.lean) の `extend` は 310 を一つ追加した後にも同じ構成を使えることを示す。[InlayEnd](InlayEnd.lean) の `all_rows` と `end_closed` が、任意個の 310 とその極限を扱う。

## 残る範囲

[inlay_partition](InlayCut.lean) により、[最初の区間 First](OmegaPartition-ja.md) では R より上から 000 111 210 310 までの部分が残る。後者の値は psi_0(U(U(W_1))) である。さらに上の区間と、SRO 未満の全域での階数保存も未証明である。
