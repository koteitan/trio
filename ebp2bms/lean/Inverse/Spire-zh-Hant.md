[← Back](../README.md) | [Chinese (Simplified)](Spire-zh-Hans.md) | [Chinese (Traditional)](Spire-zh-Hant.md) | [English](Spire.md) | [Japanese](Spire-ja.md) | [Korean](Spire-ko.md)

# 直至 000 111 210 210 110 221 320 300 411 510 510 210 320 430 的秩保持性

[上一區間](Inlay-zh-Hant.md) | [秩與逆轉換](SpireCut.lean) | [剩餘區間的劃分](OmegaPartition-zh-Hant.md)

與上次相同，三位數字表示一列。使用以下簡寫。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 矩陣上端點 | 對應項 | 證明 |
|---|---|---|
| Q 210 310 400 | V(psi_1(psi_1(1))) | [上次](InlayCut.lean) |
| Q 210 320 | V(psi_1(W_2)) | [SpirePair](SpirePair.lean) |
| Q 210 320 430 | V(psi_1(W_3)) | [SpireTriple](SpireTriple.lean) |

已證明不超過最後一行上端點（含）的所有標準矩陣的秩保持性。
對不超過對應項的所有可數標準項，也得到從 SRO 開始的搜索與前綴搜索的正確性、滿射性和共尾性。
在 Lean 中導入 `Inverse.SpireCut`，使用 `Ytosk.Inverse.Spire.Bound`。
主要定理為 `rank_all`、`rank_val`、`search_iff`、`locate_iff_rank`、`onto`、`cofinal`。

## 兩個上端點處的展開

| n | (Q 210 320)[n] | (Q 210 320 430)[n] |
|---|---|---|
| 0 | Q | Q 210 |
| 1 | Q 210 | Q 210 320 |
| 2 | Q 210 310 | Q 210 320 420 |
| 3 | Q 210 310 410 | Q 210 320 420 520 |

左側從 210 開始排列 n 個第二個分量為 1 的列。右側在 210 後從 320 開始排列 n 個第二個分量為 2 的列。兩者的第一個分量均依次增加 1。

左側序列中，**n+1 個副本**對應於項的基本序列的第 n 項。右側序列中，**n 個副本**對應第 n 個基本序列項。
[eval_child](SpirePair.lean) 和 [step_eval](SpireTriple.lean) 對所有自然數 n 證明瞭以下等式。

    evaluate((Q 210 320)[n+1])   = V(psi_1(W_2))[n]
    evaluate((Q 210 320 430)[n]) = V(psi_1(W_3))[n]

## 處理任意有限下標的一般定理

[forest_rank](SpireCut.lean) 可獨立於具體上端點使用。對矩陣 M 和項 x 設以下三個條件。

1. `Levels.Word 3 M x` 成立。這表示從深度 3 開始的正有限下標的森林。在葉子處也可放置已證明轉換正確的可數項的矩陣，按深度相應提升。
2. D = Q 210 M 是標準矩陣。
3. V(psi_1(x)) 是標準項。

此時 D 的求值結果為 V(psi_1(x))，其表示的序數等於 D 的秩。此外，對不超過 D 的所有標準矩陣也保持秩。下標的大小和嵌套深度均無統一上限。

證明的核心是 [finite_indices](SpireGeneral.lean)。使用項的序的良基性 `wf_OT`。在 [SpirePath](SpirePath.lean) 中跟蹤末尾的項，在 [SpireFactor](SpireFactor.lean) 中確定複製起點和終點。若複製回到開頭的 210，則同一深度有多項並列。[SpireStage](SpireStage.lean) 的 `copies` 處理此情形。

對本次上端點，直接讀取各列會在內部出現 psi_1(psi_2(W_3))，不滿足條件 3。[triple_pre](SpireTriple.lean) 使用 [Levels.normal](LevelNormal.lean) 將其標準化為 psi_1(W_3)。對展開結果可應用上述一般定理。

## 剩餘範圍

根據 [spire_partition](SpireCut.lean)，[First](OmegaPartition-zh-Hant.md) 中剩下的部分是大於 Q 210 320 430 直至 000 111 210 310 的範圍。小於 SRO 的全域證明還需要更高的區間。
