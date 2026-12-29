[← Back](../README.md) | [Chinese (Simplified)](Index-zh-Hans.md) | [Chinese (Traditional)](Index-zh-Hant.md) | [English](Index.md) | [Japanese](Index-ja.md) | [Korean](Index-ko.md)

# 將 googology-lean 的轉換推廣到基本序列的各項

[下標 omega+1 的區間劃分](OmegaPartition-zh-Hant.md) | [所有展開結果的上界](Shield-zh-Hant.md) | [在 A(w+1) 以下再走一步](OmegaBundle-zh-Hant.md) | [秩的證明](../../../rank.md) | [前綴搜索](Locate-zh-Hant.md) | [已知秩的區間](Fan-zh-Hant.md)

記 `W_b = psi_b(0)`、`A(b) = psi_0(W_b)`。設下標 b 為非負且小於 epsilon_0 的標準項。

[原映射](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/TrioReach.lean)以 A(b) 為輸入。對於後繼下標，基本序列中途就會超出定義域。因此限制在原定義域內的共尾性存在反例。

[IndexExtension.lean](IndexExtension.lean) 的 `Ytosk.Inverse.Index.Extension.convert?` 轉換 A(b) 及其全部基本序列項。將其記為 f。輸入為 googology-lean 的 Term，輸出為 Option Mat。超出範圍時返回 none。該範圍已由 domain_iff 和 convert_iff 證明。

| 輸入 | f 的輸出 |
|---|---|
| 自然數 n | n 個 (000) |
| A(0) = omega | (000)(100) |
| A(b), b > 0 | 與原 exbToTrio 相同的矩陣 |
| A(b+1) 的第 n 個基本序列項 | towerMatrix b n |

僅對 A(0) 修正了原輸出。原輸出為空矩陣，值為 0，故不對應 omega。[val_iff](IndexGoals.lean) 和 [run_iff](IndexTrace.lean) 確定了原輸出正確的條件為 b > 0。

## 已證明哪些性質

- 根據 [convert_val](IndexExtension.lean)，轉換成功時矩陣為標準形，且 ytosk 的 Val 等於輸入。
- 由 [reach 和 compare_rank](IndexOrder.lean)，任意兩個可轉換的項之間經正有限次展開的可達性與秩的大小關係都雙向對應。
- 由 [input 和 cofinal_at](IndexCofinal.lean)，對所有 A(b)，以下兩個條件成立。

```text
若 A(b) -> c，則 f(A(b)) ->+ f(c)
若 f(A(b)) -> M，則存在 c 使 A(b) -> c 且 f(c) ->* M
```

箭頭使用 googology-lean 的 exbOT 和 bmsAllL 2 的展開。+ 表示一次以上，* 表示零次以上。由這兩個條件，rank_at 證明瞭秩保持性的一個歸納步驟。未使用全域的 Desc3 或 EvalCof。

## 後繼下標的情形

令 `T(b,n) = psi_0(psi_b^(n+1)(0))`。這是 A(b+1) 的基本序列的第 n 項。
在矩陣側，將 f(A(b+1)) 的第 n 次展開記為 D(n)。這裡 n 從 0 起算，在 ytosk 中複製次數為 n+1。

| b | 矩陣的序 |
|---|---|
| 0 | f(T(0,n)) = D(n+1) |
| 後繼 | f(T(b,n)) = D(n) |
| 正極限 | f(T(b,n)) < D(n) < f(T(b,n+1)) |

在正極限的情形下，D(n) 末尾有橫向延伸的列。在其後再次放置 A(b) 的最後一個加法單元去掉首列的部分，即得到 f(T(b,n+1))。[IndexReplay.lean](IndexReplay.lean) 表明可用 BM4 展開實現此複製。

例如，當 b = omega 時，順序如下。

```text
f(T(b,0))   (000)(111)
D(0)        (000)(111)(210)
f(T(b,1))   (000)(111)(210)(111)
D(1)        (000)(111)(210)(310)
```

[IndexPair.lean](IndexPair.lean) 表明複製的標記列決定末端的下標，不會重復計入父列的和。[tower_val](IndexTwin.lean) 對所有 b 和 n 證明讀回的正確性。根據 [tower_cofinal](IndexTower.lean)，對任意 D(k)，可取任意大的 n 使得從 f(T(b,n)) 可到達 D(k)。

[interleave 和 value_eq](IndexLocal.lean) 表明，對所有正下標，原矩陣的展開結果的 ytosk 值與基本序列互相共尾，輸入的秩等於「各展開結果的值加 1 後的上確界」。展開所得矩陣的秩與 ytosk 值一致尚需另證。

## 秩一致的範圍

[IndexRank.lean](IndexRank.lean) 的 below 對所有可轉換且不超過 T(omega,1) 的項證明瞭秩相等以及前綴搜索成功。特別地，這包括所有有限下標的塔。

根據 reduction，f 的整個定義域上的秩保持性恰歸結為以下兩組的秩保持性。

- T(omega,n) 其中 n >= 2
- T(b,n) 其中 omega < b < epsilon_0 且 n >= 1

n = 0 時為 A(b) 本身。原正下標的秩由 googology-lean 的 trioSource_rank_reduction 歸結到大於 omega 的後繼下標。此處使用 [tower_rank](IndexTower.lean)。若任意高的塔都有秩相等，則其上確界 A(b+1) 的秩也相等。

上述兩組的證明，以及對任意可數標準項的[前綴搜索](Locate-zh-Hant.md)的全域證明尚未完成。

## 下標為 omega 的塔的基本序列

[omega_segment](OmegaDomain.lean) 證明，對 f 的定義域內所有不超過 A(omega+1) 的輸入，前綴搜索與 f 返回同一矩陣。進一步，對每個輸入，基本序列的各項以及矩陣的各展開結果的搜索均成功。這就是 [Closed](LocateClosed.lean)，它包含上述可達性和共尾性兩個條件。

詳細考察 T(omega,n+1) 的例子。設 U(x) = psi_omega(x)，則基本序列的第 k 項為 psi_0(U^(n+1)(W_k))。矩陣側的展開如下所示，編號相差 1。

| 對 T(omega,2) 的操作 | 矩陣 | 對應的基本序列項 |
|---|---|---|
| 展開前 | (000)(111)(210)(310)(111) | |
| 前綴搜索得到的第 0 項的像 | (000)(111)(210)(300) | 0 |
| bmsAllL 2 的第 0 次展開 | (000)(111)(210)(310) | 1 |
| bmsAllL 2 的第 1 次展開 | (000)(111)(210)(310)(110)(221)(320)(420) | 2 |

- [expand_top](OmegaTower.lean) 表明複製含有 n+1 個橫向列的塊時，第一行和第二行的值逐次增加 1。
- 根據 [eval_step](OmegaRead.lean) 和 [match_step](OmegaSteps.lean)，製作 k+1 個副本時，最後一個副本的下標為 k+1，整體的值等於第 k+1 個基本序列項。[no_match](OmegaSteps.lean) 表明它與第 k 個基本序列項不等。
- [first_hit](OmegaHit.lean) 表明，將單個副本的末列 (n+2,1,0) 改為 (n+2,0,0) 就得到第 0 項。這樣，對所有自然數 k，[child](OmegaClosed.lean) 都給出基本序列項的矩陣。
- [bound](OmegaPrefix.lean) 表明複製過程中所有前綴的值都小於完成後的值。利用這一點，[positive 和 closed](OmegaClosed.lean) 保證了剩餘搜索的成功。

根據 [rank_at](OmegaSteps.lean)，固定 n 時，若對任意大的複製次數矩陣的秩與值相同，則在 T(omega,n+1) 處秩相等。再若這樣的 n 可任意大，由 successor_rank 推出 A(omega+1) 的秩也相等。這裡假設的複製後矩陣的秩尚未證明。

## 再展開一次時

記 T(omega,n+2) 的第 k+1 個基本序列項為 S。n 和 k 是任意自然數。記 S 的第 j 個基本序列項的像為 C(j)，S 的像在 bmsAllL 2 中的第 j 次展開為 D(j)。

在 [second 和 middle](OmegaWindow.lean) 中證明瞭以下結論。

- C(0) 等於 T(omega,n+2) 的第 k 個基本序列項的像。
- C(j+1) 是在 D(j+1) 末尾只追加一列所得的矩陣，且為 D(j+2) 的真前綴。
- 因此 D(j+1) < C(j+1) < D(j+2)。這裡從較大的矩陣經有限次展開可以到達較小的矩陣。

例如，若 n = k = 0，則 S 的像為 (000)(111)(210)(310)。

| 矩陣 | 列的排列 |
|---|---|
| D(0) | (000)(111)(210) |
| D(1) | (000)(111)(210)(300)(411)(510) |
| C(1) | (000)(111)(210)(300)(411)(510)(600) |
| D(2) | (000)(111)(210)(300)(411)(510)(600)(711)(810) |

在 [between](OmegaActual.lean) 中證明瞭 D(j+1) 的值介於 S 的第 j 項與第 j+1 項之間。[trail_bound](OmegaTrail.lean) 表明 D(j) 的所有真前綴的值都小於 D(j) 的值。由 [second_hit 和 sub_closed](OmegaSeek.lean)，對所有 C(j) 和 D(j) 前綴搜索均成功。對於 D(j)，這是以該矩陣的 ytosk 值為輸入時的結果。

由 [rank_of_cofinal](LocateRank.lean) 和 [sub_rank](OmegaRank.lean)，若對任意大的 j，C(j+1) 與 D(j+1) 至少一者的秩等於其值，則在 S 處也相等。可根據 j 選擇使用哪一方。第二層秩的證明尚需驗證此條件。

## 擴展定義域上共尾性的局限

[search 和 convert_run](IndexSearch.lean) 表明，在 b < epsilon_0 的全域內，若 f 返回矩陣 M，則前綴搜索也會在與列數相應的預算下返回 M。此外，由 source_closed，A(b) 的基本序列項和 f(A(b)) 的展開結果全部可由前綴搜索處理。

另一方面，若從 f 的定義域中選取共尾性的見證，則由 [cofinal_iff 和 step_closed_iff](IndexGapDomain.lean)，以下三個條件等價。

1. 輸入是自然數或 A(b)。
2. 輸入的所有基本序列項都在 f 的定義域內。
3. 限制在 f 的定義域上的共尾性在該輸入處成立。

定義域中小於 T(b,n+1) 的項有最大元 T(b,n)。但 f(T(b,n+1)) 一次展開即可到達大於 f(T(b,n)) 的矩陣。定義域中沒有能到達這一矩陣的見證。escapes 表明存在超出定義域的基本序列項，misses 表明存在不在像中的展開結果。例如在上面考察的 T(omega,2) 中，這樣的項和矩陣都可由前綴搜索處理。

在 [checked](IndexChecked.lean) 中以 googology-lean 的 TransGoals 形式匯總了結果。單射性已證明。單步保持性、可交換性、滿射性、僅限定義域內的全點共尾性都存在反例。秩相等尚未解決，rank_goal_iff 表明它歸結為上述兩組。

## 後繼下標的塔的基本序列

[SuccReach.lean](SuccReach.lean) 的 child 對所有 b < epsilon_0 和自然數 n, j，返回 T(b+1,n+1) 的第 j 個基本序列項的原像 C(j)。記 D(j) 為 T(b+1,n+1) 的像在 bmsAllL 2 中的第 j 次展開。複製次數為 j+1。

    D(j) < C(j) < D(j+1)

child_val 證明與 ytosk 的 Val 一致，child_between 證明上式兩側的有限次可達性。因此可下降到基本序列項的像（child_step）。此外，對每個展開結果 D(j)，可從同一 j 的 C(j) 下降到 D(j)（child_cofinal）。這裡的共尾性進一步擴大了此前 f 的定義域。

### 構造方法

[首次展開](SuccContext.lean) D(0) 是 T(b+1,n) 的像。記從 D(j+1) 開頭取比 D(j) 的長度多一列的部分為 H(j)。

- 若 b 是 0 或後繼序數，則 C(j) = H(j)。由 [simple_hit](SuccTip.lean)，用前綴搜索也能得到它。
- 若 b 為正極限序數，則 H(j) 的值嚴格小於目標。[tip_iff](SuccExact.lean) 精確給出了只加一列的方法成立的條件。C(j) 是在 H(j) 末尾再追加一次 b 的最後一個標記所得的矩陣。[tagged_roots](SuccLimit.lean) 和 [tagged_standard](SuccReach.lean) 保證了這一構造及其標準性。此情形下前綴搜索能否重現 C(j) 尚未證明。

例如，若 n = 0, j = 0，則有以下結果。

| b | D(0) | C(0) | D(1) |
|---|---|---|---|
| 0 | (000)(110) | (000)(110)(200) | (000)(110)(200)(310) |
| omega | (000)(111)(210)(320) | (000)(111)(210)(320)(410)(111) | (000)(111)(210)(320)(410)(520) |

[raw_between](SuccActual.lean) 直接比較矩陣的值和 googology-lean 的基本序列。根據 no_match，對任意 i 和 j，D(i) 的值都不等於第 j 個基本序列項。所有 D(j) 和 H(j) 均可通過以各自的值為輸入的前綴搜索得到（[copy_hit 和 tip_hit](SuccInterval.lean)）。

### 歸結到秩

[value_eq](SuccRank.lean) 證明瞭以下命題。

    P(T(b+1,n+1)) = sup_j (value(D(j)) + 1)
    B(f(T(b+1,n+1))) = sup_j (B(D(j)) + 1)

這裡 value 表示將 ytosk 讀取的項解釋為序數的結果。rank_iff 表明左右兩側秩相等與右側兩個序列互相共尾等價。根據 [rank_two](SuccInterval.lean)，若對任意大的 n 都有任意大的 j 使得 D(j) 和 H(j) 之一的秩與值相同，則推出原轉換在 A(b+2) 處的秩保持性。

## 沿基本序列再走一步

將 [NextConvert.lean](NextConvert.lean) 的 `Ytosk.Inverse.Index.NextLayer.convert?` 記為 g。
輸入為項本身。無需指定它出現在何項的基本序列中，也無需指定是第幾項。

- 對 f 成功的輸入，返回同一矩陣（extends_first）。
- 對 f 的定義域中除 0 外的任意 a，可轉換 a 的全部基本序列項，包括第 0 項（step）。
- 由 [Graph.val 和 Graph.reach](NextGraph.lean)，在 g 的整個定義域上 ytosk 的 Val 與輸入相等，並保持及反映有限次展開的可達性。Graph.compare_rank 也給出了秩大小關係的對應。
- 對 f 的定義域內的所有 a，對 f(a) 的任一展開結果，都有可下降到該結果的 g(b)。b 可取為 a 的基本序列項（cofinal_at）。此處見證 b 所用的定義域為 g 的定義域。

以下令 a = T(b,n+1)，記 a 的第 i 個基本序列項為 c(i)，f(a) 在 bmsAllL 2 的第 j 次展開為 D(j)。D(j) 的複製次數為 j+1。

| b | g 的轉換方法 |
|---|---|
| 0 | 在已有的已證區間內轉換小於 A(1) 的所有項 |
| 後繼 | [SuccDecode](SuccDecode.lean) 還原下標、塔高和基本序列編號。對所有 i 有 D(i) < g(c(i)) < D(i+1) |
| 最後一個加法單元為 omega^t 且 t 為正極限 | [BandStep](BandStep.lean) 和 [BandZero](BandZero.lean) 證明瞭所有 i 的前綴搜索成功 |
| 最後一個加法單元為 omega^(t+1) | 根據 [LinkSteps](LinkSteps.lean)，g(c(j+1)) = D(j)。[LinkFirst](LinkFirst.lean) 計算第 0 項，證明 f(T(b,n)) < g(c(0)) < D(0) |

極限下標的判定見 [BandCases](BandCases.lean)。
[NextDecode](NextDecode.lean) 的 number 追蹤 b 的最後一個指數，還原基本序列編號。
[NextConvert](NextConvert.lean) 的 convert_iff 用 [NextGraph](NextGraph.lean) 的 Graph 刻畫成功的輸入與輸出。
根據 [both](NextCofinal.lean)，可取不小於兩側任意展開結果的對應對。

### 最後一個指數為後繼時的第 0 項

當 b = a + omega^(t+1) 時，b 的第 0 個基本序列項為 a。
[LinkFirst.matrixAt](LinkFirst.lean) 將 b 的矩陣之後的 n+1 列中最後一列的第二個分量減 1。
若 a 為正，則在其後再追加一次 a 的最後一個加法單元的標記。
以下是 n = 0 的例子。

| b | g(c(0)) |
|---|---|
| omega | (000)(111)(200) |
| omega + omega | (000)(111)(210)(321)(410)(111) |

### 限制在 g 的定義域上的共尾性

根據 [accepted_iff](NextDomain.lean)，g 的定義域為小於 A(1) 的所有項與從原 A(b) 沿基本序列走零步、一步或兩步得到的所有項的並集。
[cofinal_iff 和 step_closed_iff](NextBoundary.lean) 表明，對於可用 g 轉換的 x，以下三條等價。

- x 屬於 f 的定義域，或小於 A(1)。
- x 的所有基本序列項都可用 g 轉換。
- 對 g(x) 的任意展開結果，均有可下降到該結果的 g(y)。y 為 x 的基本序列項。

對其他所有點 x，[Point.prev](NextGap.lean) 給出 g 的定義域內緊鄰 x 之前的項。
根據 [Point.live](NextLive.lean)，g(x) 的末列不是 (000)，故可取一個嚴格超過該緊前項的像的展開結果。
該展開結果不屬於 g 的像。這是限制在 g 的定義域內時的反例。

### 利用展開結果計算秩

[IndexDescent](IndexDescent.lean) 在 f 的整個定義域上，對包括複製次數 0 在內的所有展開，證明值的標準性、相對於父矩陣的嚴格下降及關於複製次數的非嚴格單調性。對非空輸出，展開矩陣後讀出的值的序列與輸入的基本序列互相共尾。

[IndexSup](IndexSup.lean) 將上述兩個上確界公式推廣到所有非空 f(a)。
[NextRank](NextRank.lean) 的 rank_of_children 從可用 g 轉換的 a 的基本序列項的秩保持性推出 a 的秩保持性。
rank_of_points 假設在 f 的定義域之外本次新增的 Point 保持秩。由 [NextChecked](NextChecked.lean) 的 rank_goal_iff，g 全域的秩保持性等價於在超過 [Fan 區間](Fan-zh-Hant.md)的 Point 上保持秩。此處尚未證明。
同一文件中的 checked 以 googology-lean 的 TransGoals 形式匯總了單射性的證明以及單步保持性、可交換性、滿射性、定義域內全點共尾性的反例。
