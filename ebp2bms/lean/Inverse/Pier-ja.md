[← Back](../README.md) | [Chinese (Simplified)](Pier-zh-Hans.md) | [Chinese (Traditional)](Pier-zh-Hant.md) | [English](Pier.md) | [Japanese](Pier-ja.md) | [Korean](Pier-ko.md)

# (000)(111)(210) を含む区間

[階数の証明](../../../rank.md) | [前の区間](Mountain-ja.md) | [計算例](PierExamples.lean)

W_a = psi_a(0)、b = psi_w(W_1)、P = (000)(111)(210) とする。
次の二つの区間で、両端を含めて逆変換と階数保存を Lean で証明した。

| 区間 | 上端の逆像 | 逆変換 |
|---|---|---|
| 0 から psi_0(b) | P | [Beacon.segment.run?](BeaconCut.lean) |
| 0 から psi_0(b + psi_1(b)) | P (110)(221)(310) | [PierCut.segment.run?](PierCut.lean) |

どちらも run_iff で ytosk の Val との同値、rank_val で googology-lean の bmsAllL 2 の階数と Term.val の一致、search_iff で SRO からの探索との同値を示す。これらの定理は区間外での降下性や共終性を仮定しない。

## 末尾 (210) の展開

t(0) = 0、t(n+1) = psi_0(psi_w(t(n))) とする。
[Beacon.run_tower](BeaconCut.lean) は t(n) の逆像が P の第 n 展開であることを示す。

| n | P の第 n 展開 |
|---|---|
| 0 | 空行列 |
| 1 | (000)(111) |
| 2 | (000)(111)(200)(311) |
| 3 | (000)(111)(200)(311)(400)(511) |

[Beacon.step](Beacon.lean) は、この表の次の行を作る操作を一般化している。
前の行の全列の第1成分に 2 を足し、先頭に (000)(111) を置く。
項の側では psi_0(b) の基本列の第 n 項が t(n+1) になる。
したがって、展開の番号と基本列の番号には 1 のずれがある。

## 前に別の行列がある場合

[PierTree.lean](PierTree.lean) では P を [Pier.Start](Pier.lean) を満たす任意の接頭辞に置き換えた。
[Gaps.High.pier](PierGaps.lean) はこれを (000)(111)(211) で始まる High の全ての接頭辞に適用する。

全域については [Gaps.complete_above_pier](PierGaps.lean) の三つの仮定が残る。
とくに末尾 (110)(221)(320) を展開すると (110)(221)(310)(421) のように印の下に再び印が現れる。この場合は上の表の漸化式をそのまま使えない。
