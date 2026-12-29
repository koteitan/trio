[← Back](../README.md) | [Chinese (Simplified)](Fan-zh-Hans.md) | [Chinese (Traditional)](Fan-zh-Hant.md) | [English](Fan.md) | [Japanese](Fan-ja.md) | [Korean](Fan-ko.md)

# 直至 (000)(111)(210)(200) 的秩保持性

[上一區間](Pier-zh-Hant.md) | [搜索的正確性](Locate-zh-Hant.md) | [Lean 定理](FanCut.lean)

設 W_x = psi_x(0)，w = omega，U(x) = psi_w(x)。
上端點 M = (000)(111)(210)(200) 的值為 C = psi_0(U(W_w+1))。
對從 0 到 C（含兩端）的所有標準項證明瞭以下命題。

- 由 Fan.run_iff，Fan.segment.run? 的輸出與 ytosk 的 Val 在該區間標準矩陣上的取值相對應。
- 由 Fan.rank_val，輸出的 bmsAllL 2 的秩與輸入的 Term.val 相等。
- 由 Locate.Fan.rank_iff，從 SRO 出發的前綴搜索也可用秩相等刻畫。

## 上端點的基本序列

[MarchLine.lean](MarchLine.lean) 計算了 M 的第 n 次展開。P(n) 是在 (000) 後重復 n 次 (111)(210) 所得的矩陣。
設 R = U(W_w)，B = U(W_1)，則

    P(n+1)       的值 = psi_0(R*n+B)
    P(n+1)(111)  的值 = psi_0(R*(n+1))

下行是 C 的基本序列的第 n+1 項，介於上行與 P(n+2) 的值之間。
[FanTop.lean](FanTop.lean) 除了這一序列還處理其下的所有展開結果。

## 可用於區間之外的結果

對任意 k 和 0 < x < C，[encode_run](LocateExponents.lean) 從 x 的和中各項構造 F(k,w^x) 的原像。F 的記法見[搜索說明](Locate-zh-Hant.md)。
[ladder](LocateLimit.lean) 表明，對共尾數為 w 的 x <= C，對應關係還覆蓋輸入和輸出兩者的展開結果。區間外的秩相等需另行證明。

[complete_above_fan](FanGaps.lean) 按矩陣形式將全域目標分成三類。已證區間之上的每種情形均尚需證明 Snoc.Ready。
