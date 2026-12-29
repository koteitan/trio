[← Back](../README.md) | [Chinese (Simplified)](Levels-zh-Hans.md) | [Chinese (Traditional)](Levels-zh-Hant.md) | [English](Levels.md) | [Japanese](Levels-ja.md) | [Korean](Levels-ko.md)

# 有限下標的嵌套與秩保持性

[首次分支](Branches-zh-Hant.md) | [秩的定義](../../../rank.md) | [Lean 示例](RidgeExamples.lean)

這裡 W_a = psi_a(0)，w 為最小的無窮序數，P = (000)(111)。
將改變末尾參數 x 得到的項記為 V(x) = psi_0(W_w + psi_1(x))。

## 已證明逆映射的區間

| 上端點 | 矩陣 | 逆映射 |
|---|---|---|
| V(W_1) | P (110)(210) | [Low.segment](LowCut.lean) |
| V(W_2) | P (110)(220) | [Woods.segment](WoodCut.lean) |
| V(W_3) | P (110)(220)(330) | [Levels.segment](LevelCut.lean) |

對每一行從 0 到上端點（含）的整個區間，都已證明到標準矩陣的雙射性、共尾性和秩保持性。
單射性使用 ytosk 從矩陣求值的唯一性。滿射性與秩保持性使用各點之下的下降性與共尾性。
矩陣的秩為 googology-lean 的 bmsAllL 2 的秩。未假設全域的 Desc3 或 EvalCof。
單步展開的保持性與可交換性存在[反例](../README-zh-Hant.md)。

利用 [LevelCut.lean](LevelCut.lean) 的 Levels.run_iff 和 Levels.run_iff_rank，
既可通過求值關係也可通過秩判定區間內 segment.run? 是否返回 M。
由 Levels.search_iff，從 SRO 開始的搜索也會在有限預算下返回同一矩陣。
在區間外，segment.run? 返回 none 並不能說明該處是否存在對應。

## 從矩陣讀回項

[Woods.lean](Woods.lean) 處理下標 1，[Levels.lean](Levels.lean) 處理任意正有限下標。
按以下規則構造 Word(d,M,t)。shift 使每一列的第一個分量增加 d。

- 若已證明矩陣 A 及其所有展開結果的求值正確，且 A 的值為 x，則 Word(d,shift(d,A),x)。
- 若 Word(d+1,L,x) 和 Word(d,R,y) 成立且 i > 0，則 Word(d,(d,i,0) ++ L ++ R,psi_i(x) + y)。

[LevelPath.lean](LevelPath.lean) 的 read 在更大的矩陣中讀取這一組列。
第一行的父列決定子列的範圍。沿第二行的父列方向，值恰減 1，
因此第三個分量為 0 且未發生下標變更的位置的下標為 i。

根據 [LevelResolve.lean](LevelResolve.lean) 的 correct，
若有 Word(1,M,t) 且 P ++ M 和 psi_0(W_w + t) 均為標準形，則 P ++ M 的值和秩都與該項一致。
一般形式中可將 P 替換為滿足 Graft.Seed 條件的矩陣。
[LevelRange.lean](LevelRange.lean) 的 exhaust 表明，大於 P 且不超過這種形式的矩陣的單根標準矩陣可用相同規則表示。

## 複製起點與基本序列

在 [LevelSpan.lean](LevelSpan.lean) 中，當末列為 (d,r+2,0) 時，
將從第二行的父列 (k,r+1,0) 到末列之前的部分記為 C，其前的部分記為 B。
將項中對應於 C 的部分記為 H。這是以末尾為變量的一元表達式。

- 矩陣的 n 副本展開是在 B 後接 n 個 C。第 j 個副本從 j = 0 起算，給第一個分量加 j*(d-k)。
- 每個副本應用一次 H。Span.iterate 表明 n 個副本表示 H^n(0)。
- 根據 Span.diagonal，H(W_(r+2)) 的基本序列的第 n 項為 H^(n+1)(0)。
  外層表達式保持這一基本序列。零副本小於一個副本，故從一個副本起的共尾性就足夠了。

## 需要標準化的點

直接讀取 P (110)(220)(330) 時會出現 psi_1(psi_2(W_3))。
這一部分不是標準形，ytosk 的 sf 將其改為 psi_1(W_3)。
[LevelNormal.lean](LevelNormal.lean) 的 not_ot 和 normal 檢驗這兩個事實。
在該點，下標偏差消失，包括 n = 0 在內，展開的值都等於 V(W_3) 的基本序列的第 n 項。

[Staircase.lean](Staircase.lean) 的 erase 和 flight_read
將消去這一多餘下標的計算推廣至任意長度。
在 [Ridge.lean](Ridge.lean) 和 [RidgePath.lean](RidgePath.lean) 中證明瞭以下命題。

```text
Q       = P (110)(221)
eval(Q) = V(W_w)
Q[n]    = P (110)(220)...(n,n,0)
eval(Q[n]) = V(W_n) = fs(V(W_w),n)   (n >= 2)
```

Q[0] 為 P，Q[1] 為 P (110)。對所有 n，求值結果均下降，且各展開結果共尾。
從 SRO 出發的搜索也可到達 Q 和 Q[n]。Ridge.pass 在 Q 處證明 Criterion.Test。
為得到 Q 的秩保持性，還需對這些展開結果下方的區間作證明。

[LevelGaps.lean](LevelGaps.lean) 的 complete_of_later 對一般前綴
將剩餘情形縮小到直至長度至少為 4 的階梯的區間、從 (110)(221) 開始的分支及緊跟 pack 的 (111)、(200)、(210)。
