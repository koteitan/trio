[← Back](../README.md) | [Chinese (Simplified)](Mountain-zh-Hans.md) | [Chinese (Traditional)](Mountain-zh-Hant.md) | [English](Mountain.md) | [Japanese](Mountain-ja.md) | [Korean](Mountain-ko.md)

# 第3成分が 1 の列が続く場合

[証明の方針](../../../rank.md) | [前の区間](Normal-ja.md) | [計算例](ParadeExamples.lean)

w は最小の無限順序数、W_a = psi_a(0) とする。P は (000)(111) を表す。
以下の各上端まで、0 と上端を含む区間の逆写像、階数の一致、共終性、探索の正しさが Lean で証明済みである。
全域での降下性や共終性を仮定していない。

| 上端 | 行列 | 逆写像 |
|---|---|---|
| psi_0(W_w + W_2) | P (110)(221)(220) | [Badge.segment](BadgeCut.lean) |
| psi_0(W_w + W_w) | P (111) | [Mountain.segment](MountainCut.lean) |
| psi_0(psi_w(1)) | P (200) | [Parade.segment](ParadeCut.lean) |

[ParadeCut.lean](ParadeCut.lean) の run_iff は計算結果を ytosk の Val で特徴づける。
rank_val は googology-lean の bmsAllL 2 の階数が Term.val に等しいことを示す。
search_iff は SRO からの探索に十分な回数を与えると同じ結果が得られることを示す。

## 末尾の印を展開する

M(k) を (000) の後に (111) が k 個続く行列とする。P (200) の第 k 展開が M(k) である。
[Parade.run_line](ParadeCut.lean) は psi_0(W_w * k) の逆像が M(k) であることを任意の自然数 k について示す。
k = 0 では (000) になる。

例えば M(3) をコピー数 3 で展開すると次の行列になる。

```text
(000)(111)(111) (110)(221)(221) (220)(331)(331)
```

[Tags.lean](Tags.lean) では、有限添字の親の直下にある (221) や (331) のような印を扱う。
同じ深さに並ぶ k 個の印の寄与は W_w * k になる。
[Flights.lean](Flights.lean) の expand_band は親と印の複製を計算し、trail_run はその正規化を追う。
上の例の値は psi_0(W_w * 2 + psi_2(W_w * 2)) である。

## 基本列との比較

最後の印を展開しても、対応する項の基本列そのものが得られるとは限らない。
上の例で最後の (331) を両方除いた次の行列を考える。

```text
(000)(111)(111) (110)(221)(221) (220)
```

この行列の値は psi_0(W_w * 2 + W_2) で、M(3) に対応する項の基本列の第 2 項に一致する。
行列の側では、コピー数 2 の展開を接頭辞に持ち、コピー数 3 の展開の接頭辞になっている。

[MountainWall.lean](MountainWall.lean) の between_trail と trail_piece は、一般の深さとコピー数でこの中間の行列を作る。
Wall.up は親での正規化を経ても基本列との対応が保たれることを示す。
[MountainRoot.lean](MountainRoot.lean) の Wall.solve は中間の行列を使って行列側と項側の両方で共終性を示す。
その結果、途中の全ての標準行列も帰納法で扱える。

全域の証明に残る場合は [Gaps.complete_above_parade](ParadeGaps.lean) にまとめた。
