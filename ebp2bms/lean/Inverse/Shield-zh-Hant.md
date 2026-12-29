[← Back](../README.md) | [Chinese (Simplified)](Shield-zh-Hans.md) | [Chinese (Traditional)](Shield-zh-Hant.md) | [English](Shield.md) | [Japanese](Shield-ja.md) | [Korean](Shield-ko.md)

# 包含原 exbToTrio 的區間上的上界

[下標 omega+1 的區間劃分](OmegaPartition-zh-Hant.md) | [按下標轉換](Index-zh-Hant.md) | [與全域證明的關係](Width-zh-Hant.md) | [區間定理](IndexLocalize.lean)

設 w 為 omega，W_x = psi_x(0)，A(x) = psi_0(W_x)。googology-lean 原來的轉換在 0 < x < epsilon_0 時將 A(x) 轉換為標準矩陣。這裡考察其輸出以及從輸出展開任意多次所得的**全部矩陣**。

## 用矩陣判定區間

使用矩陣第一個分量確定的父子關係。若父列和子列的第三個分量都為 1，就給該子列加上標記。給已標記列的所有後代也加上標記。

- 已標記列的子列的第二個分量必須為 0。稱這一條件為 Pure。
- 再要求從已標記列沿父子邊向下最多可走 n 步。稱這一條件為 Layer n。

對標準矩陣，下表的三欄條件在每一行都相互等價。矩陣按字典序比較。把 M 本身也算作展開零次的結果。

| 矩陣的條件 | M 的範圍 | 從 M 展開任意次所得矩陣的 ytosk 值 |
|---|---|---|
| Pure | M < 000 111 211 300 410 | 均小於 A(epsilon_0) |
| Layer n | M < 000 111 211 300 400 ... (3+n,0,0) | 均小於 A(u(n+3)) |

u(0) = 0，u(k+1) = w^u(k)。n = 0 時矩陣側的上端點為 000 111 211 300。上端點本身的值等於右欄的上端點。

- [pure_iff 和 all_original](IndexShield.lean) 刻畫 Pure，並表明從原映射的所有輸出展開仍保持 Pure。
- [subscript 和 interval_iff](IndexSubscripts.lean) 表明各列下標 v 都是小於 epsilon_0 的標準項，並給出求值結果的上界。已標記列的子列及其後代的第二個分量全為 0，因此經由銜接部分進入 v 的項僅由 0、和、w 的冪組成。
- [layer_iff 和 original_line](IndexLevels.lean) 刻畫 Layer n。其上端點等於原 exbToTrio 對 A(u(n+3)) 返回的矩陣。
- [below_index 和 separates](IndexLevelsRank.lean) 表明，若滿足 Layer n，則各列的 v 小於 u(n+3)，且求值結果在表中所示範圍內。

這些是無條件的上界。尚未證明右欄的所有標準項都恰好作為值出現一次。

## 如何用於秩保持性

在 [Width 的剩餘命題](Width-zh-Hant.md)中，將輸入項 a 限於小於 A(epsilon_0) 的範圍，將矩陣 M 限於 Pure。只需在此範圍內證明命題，由 [ranks](IndexLocalize.lean) 即可推出對原來所有正下標的 TrioRankAt。

實現這一限制的是 [candidate_iff](IndexInitial.lean)。在對小於 M 的矩陣已完成證明時，與 M 同秩的項 a 小於 A(epsilon_0) 當且僅當 M 滿足 Pure。特別地，若 M 滿足 Pure，就可在上表第二行取到使範圍包含 M 的有限 n。將 M 的全部展開結果的秩替換為求值結果，可知 M 的秩不超過 A(u(n+3))。

[closure](IndexLocalize.lean) 所證明的等價性針對的是匯集整個區間的求值、下降性與共尾性的 Earlier top。對於僅在原映射的輸出點上保持秩，它給出充分條件。由於 x = 0 時原輸出為空矩陣，故[擴展映射](Index-zh-Hant.md)仍採用原來的修正。
