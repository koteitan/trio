[← Back](../README.md) | [Chinese (Simplified)](Weak-zh-Hans.md) | [Chinese (Traditional)](Weak-zh-Hant.md) | [English](Weak.md) | [Japanese](Weak-ja.md) | [Korean](Weak-ko.md)

# ytosk 的求值結果與 BMS 的秩一致的範圍

[下一區間](Grove-zh-Hant.md) | [上一區間](Fan-zh-Hant.md) | [搜索的正確性](Locate-zh-Hant.md) | [區間證明](WeakFaceCut.lean) | [全域目標](Forest.lean)

## 已證區間

用三位數字表示一列。w 表示 omega，W_i 表示 psi_i(0)，+ 表示序數加法。

    F = 000 111 210 200
    R = 110 221 320 300
    C = F R 210
    D = F R 210 300
    t = psi_w(W_w + 1)
    v = psi_0(t + psi_1(t + W_1))
    u = psi_0(t + psi_1(t + psi_1(1)))

[Stairs.run_iff](WeakFaceCut.lean) 表明，在從 0 到 u 的整個區間內，區間逆映射返回 M 當且僅當 M 是不超過 D 的標準矩陣且按 ytosk 的 Val 表示輸入項。包括兩端。

- Stairs.rank_val 表明，此區間內輸入項的 Term.val 與輸出矩陣按 bmsAllL 2 計算的秩相等。
- Stairs.locate_iff_rank 表明，若輸入項不超過 u 或候選矩陣不超過 D，則前綴搜索返回該矩陣等價於秩相等。
- 由 Stairs.steps 和 Stairs.fs_eq，對任意 k，D[k] 的值為 u[k]。

## 重復列的情形

對自然數 k, n，以下矩陣和項相對應。列右邊的 ^ 表示將該列重復排列指定次數。

    M(k,n) = F R 210^k 200^n
    a(k,n) = psi_0(t + psi_1(t + W_1 * k + n))

Stairs.point_tree 給出求值及所有展開結果的證明。Stairs.point_run 表明將 a(k,n) 傳給前綴搜索會得到 M(k,n)。所有 M(k,n) 均小於 D。D[k] 為 M(k,0)。

[WeakSeries](WeakSeries.lean) 利用末列為 200 時從前一個深度為 1 的位置開始的部分會重復這一事實。例如在 [Repeat.line_value](WeakSeriesCut.lean) 中，M(1,1) 的第 j 次展開是在 F 後重復排列 j 次 R 210，其值為 a(1,1)[j]。

[WeakFace](WeakFace.lean) 和 [WeakFaceRead](WeakFaceRead.lean) 給出後續列不改變開頭部分讀法的條件。[WeakFaceLevel](WeakFaceLevel.lean) 處理追加 200，[WeakFaceBuild](WeakFaceBuild.lean) 處理追加 210。[WeakFaceStandard](WeakFaceStandard.lean) 和 [WeakFaceOrigin](WeakFaceOrigin.lean) 證明所需的標準性。

## 中間上端點 C

[Quad.run_iff](WeakQuadCut.lean) 表明，區間逆映射返回 M，
當且僅當 M 為不超過 C 的標準矩陣且按 ytosk 的 Val 表示輸入項。
上端點 C 的值為 v。包括 0 和 v。

- Quad.rank_val 表明，此區間內輸入項的 Term.val 等於輸出矩陣按 bmsAllL 2 計算的秩。
- Quad.locate_iff_rank 也可用於從 SRO 開始的前綴搜索。若輸入項不超過 v 或候選矩陣 M 不超過 C，則在由 M 的列數決定的次數內返回 M 等價於秩相等。
- Quad.line_value 表明，對所有自然數 n，C[n+1] 的值等於 v[n]。C[0] 是空矩陣。

## 如何使展開與基本序列相對應

在 [WeakRoot](WeakRoot.lean) 和 [WeakGraft](WeakGraft.lean) 中，對單根矩陣 P，
區分根的子列貢獻之和 Snoc.arg P 和規範化後 psi_0 的參數 b。
對於中間項，使用 [WeakForm](WeakForm.lean) 的 Form。
在 [WeakNormalize](WeakNormalize.lean) 中對任意項 x 證明瞭 Form (sf x) 和 sf (sf x) = sf x。
用 isOT 確認最終值的標準性。

1. 在 [WeakQuad](WeakQuad.lean) 中證明 P R 的第 n 次展開為 P 110 後重復排列 n 次 221 320 所得的矩陣。將各展開的值與基本序列比較，證明 P R 的值為 psi_0(b + psi_1(t)) 的條件。
2. 在 [WeakQuadTail](WeakQuadTail.lean) 中，將矩陣 D 各列的首分量加 2 後接在 P R 末尾。記 D 的值為 x，則滿足條件時整體的值為 f_b(x) = psi_0(b + psi_1(t + x))。[WeakQuadBuild](WeakQuadBuild.lean) 的 Tail.build 需要追加所得矩陣的標準性、項的大小條件以及 P 與 D 的證明。
3. [WeakQuadEnd](WeakQuadEnd.lean) 表明 P R 210 的第 n 次展開的值為對 0 作用 f_b 共 n 次得到的項。構造第 n+1 次展開時，用上一步的矩陣作為步驟 2 的 D。取 P = F 時 b = t，可證明全部條件。

## 全域中的剩餘問題

[Forest.Complete](Forest.lean) 是對全部可數標準項匯總逆映射存在性、滿射性和秩保持性的命題。尚未在全域證明。

[WeakInsertRank](WeakInsertRank.lean) 表明，在秩為 eps(a) 的矩陣後追加 110 以及按上述方法平移後的 D，在滿足定理規定的標準性和形狀條件時，秩為 eps(a + w^rank(D))。eps 為 ε 數的枚舉函數。
[WeakZeta](WeakZeta.lean) 迭代這一過程，給出追加 110 210 得到超過原秩的最小 eps 不動點的條件。
根據 Cap.zeta_iff，若允許假設更小矩陣的證明，則可縮小到大於 F 且秩為 eps 的不動點的極限的情形。

[WeakBlocks](WeakBlocks.lean) 和 [WeakQuadStandard](WeakQuadStandard.lean) 按矩陣形式縮小同一全域目標的範圍。
Quad.bounds_iff 中剩下的是在所有更小矩陣均已證明的條件下，對滿足 Blocks.Pending Quad.rule 的矩陣 M 證明以下命題。

    isOT (evaluate M) = true
    對任意 k，存在 n >= k+2 使得
    (evaluate M)[k] <= evaluate (M[n]) < evaluate M

右側條件是 [Remaining.At](Remaining.lean)。不要求展開編號相同。


根據 [WeakHigher](WeakHigher.lean) 和 [WeakFaceCut](WeakFaceCut.lean)，可以同時使用所有 k, n 的結果。Stairs.bounds_iff 將檢驗上述條件的對象縮小到 Stairs.PendingAll。這表示對 R 210^k 200^n 的每一種組合都滿足 Blocks.Pending。根據 Stairs.complete_above，若所有更小矩陣均已證明，只需進一步對大於 D 的矩陣證明求值結果為標準項且秩一致，就能完成全域證明。
