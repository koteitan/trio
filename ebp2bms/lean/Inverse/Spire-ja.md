[← Back](../README.md) | [Chinese (Simplified)](Spire-zh-Hans.md) | [Chinese (Traditional)](Spire-zh-Hant.md) | [English](Spire.md) | [Japanese](Spire-ja.md) | [Korean](Spire-ko.md)

# 000 111 210 210 110 221 320 300 411 510 510 210 320 430 までの階数保存

[前回の区間](Inlay-ja.md) | [階数と逆変換](SpireCut.lean) | [残る区間の分割](OmegaPartition-ja.md)

前回と同じく、3 桁で 1 列を表す。次の略記を使う。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 行列の上端 | 対応する項 | 証明 |
|---|---|---|
| Q 210 310 400 | V(psi_1(psi_1(1))) | [前回](InlayCut.lean) |
| Q 210 320 | V(psi_1(W_2)) | [SpirePair](SpirePair.lean) |
| Q 210 320 430 | V(psi_1(W_3)) | [SpireTriple](SpireTriple.lean) |

最後の行の上端を含め、それ以下の全標準行列で階数保存を証明した。
対応する項以下の全可算標準項について、SRO からの探索と接頭辞探索の正しさ、全射性、共終性も得られる。
Lean では `Inverse.SpireCut` を import し、`Ytosk.Inverse.Spire.Bound` を使う。
主な定理は `rank_all`、`rank_val`、`search_iff`、`locate_iff_rank`、`onto`、`cofinal` である。

## 二つの上端での展開

| n | (Q 210 320)[n] | (Q 210 320 430)[n] |
|---|---|---|
| 0 | Q | Q 210 |
| 1 | Q 210 | Q 210 320 |
| 2 | Q 210 310 | Q 210 320 420 |
| 3 | Q 210 310 410 | Q 210 320 420 520 |

左では 210 から始めて第 2 成分が 1 の列を n 個並べる。右では 210 の後ろに 320 から始めて第 2 成分が 2 の列を n 個並べる。どちらも第 1 成分を 1 ずつ増やす。

左の列では **n+1 回分のコピー**が項の第 n 基本列項に対応する。右の列では **n 回分のコピー**が第 n 基本列項に対応する。
[eval_child](SpirePair.lean) と [step_eval](SpireTriple.lean) が、すべての自然数 n について次の等式を証明する。

    evaluate((Q 210 320)[n+1])   = V(psi_1(W_2))[n]
    evaluate((Q 210 320 430)[n]) = V(psi_1(W_3))[n]

## 任意の有限添字を扱う一般定理

[forest_rank](SpireCut.lean) は、具体的な上端とは独立に使える。行列 M と項 x に対して次の三条件を置く。

1. `Levels.Word 3 M x` が成り立つ。これは深さ 3 から始まる正の有限添字の森を表す。葉には、変換の正しさが証明済みの可算項の行列も、深さの分だけ持ち上げて置ける。
2. D = Q 210 M が標準行列である。
3. V(psi_1(x)) が標準項である。

このとき D の評価値は V(psi_1(x)) であり、その示す順序数は D の階数に等しい。さらに D 以下の全標準行列でも階数を保存する。添字の大きさや入れ子の深さに一律の上限は置かない。

証明の中心は [finite_indices](SpireGeneral.lean) である。項の順序の整礎性 `wf_OT` を使う。[SpirePath](SpirePath.lean) で末尾の項をたどり、[SpireFactor](SpireFactor.lean) で複製の始点と終点を特定する。複製が先頭の 210 まで戻ると、同じ深さに複数の項が並ぶ。[SpireStage](SpireStage.lean) の `copies` がこの場合を扱う。

今回の上端では、列をそのまま読むと内側に psi_1(psi_2(W_3)) が現れ、条件 3 を満たさない。[triple_pre](SpireTriple.lean) は [Levels.normal](LevelNormal.lean) を使って psi_1(W_3) に標準化する。展開先には上の一般定理を適用できる。

## 残る範囲

[spire_partition](SpireCut.lean) により、[First](OmegaPartition-ja.md) で残るのは Q 210 320 430 より上から 000 111 210 310 までである。SRO 未満全域の証明には、さらに上の区間も必要になる。
