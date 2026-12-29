[← Back](../README.md) | [Chinese (Simplified)](Pier-zh-Hans.md) | [Chinese (Traditional)](Pier-zh-Hant.md) | [English](Pier.md) | [Japanese](Pier-ja.md) | [Korean](Pier-ko.md)

# 包含 (000)(111)(210) 的區間

[秩的證明](../../../rank.md) | [上一區間](Mountain-zh-Hant.md) | [計算實例](PierExamples.lean)

設 W_a = psi_a(0)，b = psi_w(W_1)，P = (000)(111)(210)。
對以下兩個區間（含兩端），在 Lean 中證明瞭逆轉換與秩保持性。

| 區間 | 上端點的原像 | 逆轉換 |
|---|---|---|
| 從 0 到 psi_0(b) | P | [Beacon.segment.run?](BeaconCut.lean) |
| 從 0 到 psi_0(b + psi_1(b)) | P (110)(221)(310) | [PierCut.segment.run?](PierCut.lean) |

對這兩個區間，run_iff 給出與 ytosk 的 Val 的等價性，rank_val 給出 googology-lean 的 bmsAllL 2 的秩與 Term.val 的一致性，search_iff 給出與從 SRO 開始的搜索的等價性。這些定理均不假設區間外的下降性或共尾性。

## 展開末尾的 (210)

設 t(0) = 0，t(n+1) = psi_0(psi_w(t(n)))。
[Beacon.run_tower](BeaconCut.lean) 表明 t(n) 的原像為 P 的第 n 次展開。

| n | P 的第 n 次展開 |
|---|---|
| 0 | 空矩陣 |
| 1 | (000)(111) |
| 2 | (000)(111)(200)(311) |
| 3 | (000)(111)(200)(311)(400)(511) |

[Beacon.step](Beacon.lean) 將由該表一行構造下一行的操作一般化。
將上一行所有列的第一個分量加 2，在開頭放置 (000)(111)。
在項的一側，psi_0(b) 的基本序列的第 n 項為 t(n+1)。
因此，展開編號和基本序列編號相差 1。

## 前面還有其他矩陣的情形

在 [PierTree.lean](PierTree.lean) 中，將 P 替換為滿足 [Pier.Start](Pier.lean) 的任意前綴。
[Gaps.High.pier](PierGaps.lean) 將此結論應用到以 (000)(111)(211) 開始的 High 的所有前綴。

對於全域，仍余 [Gaps.complete_above_pier](PierGaps.lean) 的三個假設。
特別地，展開末尾的 (110)(221)(320) 時，會像 (110)(221)(310)(421) 那樣在標記下方再次出現標記。此時不能直接使用上表的遞推式。
