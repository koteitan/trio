[← Back](../README.md) | [Chinese (Simplified)](Vault-zh-Hans.md) | [Chinese (Traditional)](Vault-zh-Hant.md) | [English](Vault.md) | [Japanese](Vault-ja.md) | [Korean](Vault-ko.md)

# 直至 Q 220 320 的秩保持性與全域的剩餘條件

[上一區間](Crown-zh-Hant.md) | [秩與逆轉換](VaultRiseCut.lean) | [全域的剩餘條件](VaultIsolate.lean)

三位數字表示一列。矩陣的序取標準矩陣的字典序。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 矩陣 | ytosk 的求值結果 |
|---|---|
| Q 210 321 310 420 530（上次） | V(psi_1(W_w + psi_1(W_3))) |
| Q 220 | V(W_2) |
| Q 220 310 300 | V(psi_2(W_1 + 1)) |
| Q 220 310 410 | V(psi_2(psi_1(W_1))) |
| Q 220 310 420 530 | V(psi_2(psi_1(W_3))) |
| Q 220 310 421 | V(psi_2(psi_1(W_w))) |
| Q 220 310 421 520 500 611 710 710 | V(psi_2(psi_1(B))) |
| Q 220 310 421 520 500 611 710 710 420 | V(psi_2(psi_1(B + W_2))) |
| Q 220 320 | V(psi_2(W_2)) |

不超過最後一行的**所有標準矩陣**上秩相等。[VaultRiseCut](VaultRiseCut.lean) 的命名空間為 Ytosk.Inverse.Vault.Replay.Rise。

- rank_all 表明秩保持，onto 表明通過前綴搜索可得到所有矩陣，exact 表明從 SRO 開始搜索會返回秩正確的矩陣。
- locate_iff_rank 將前綴搜索成功與秩相等聯繫起來。cofinal 給出區間內的共尾性。
- Index.Strip.rise_partition 將 [First](OmegaPartition-zh-Hant.md) 的下端提升到本次的上端。

## 對所有高度成立的性質

    R = 110 221 320 300 411 510 510 220 320
    D(k) = 在 SRO[k+1] 後附加 R
    t(0) = 1
    t(i+1) = W_(t(i))

由 [eval 和 unbounded_both](VaultRise.lean)，D(k) 的值是將 V(W_2) 外層的 A 替換為 t(k+2) 所得的項，D(k) 及其值在各自的全域中共尾。任給矩陣和項，都存在同時超過二者的 k。

[exact_start 和 exact_all](VaultMatch.lean) 證明瞭當 M 為 Q 220 320 或任意 D(k) 時下式成立。

    evaluate(M[i]) = evaluate(M)[n]  <=>  i = n+1

讀取展開後的副本得到 J(x) = psi_1(B + psi_2(x)) 的迭代。[advance](VaultAdvance.lean) 還處理副本內嵌套同構結構的情況。

要證明直至 D(k) 的秩保持性，只需 SRO[k+1] 以下的秩保持性。這就是 [no_first_failure](VaultRise.lean)。僅憑共尾點列上的求值公式，尚無法推出相鄰兩點之間所有矩陣的秩保持性。

## 在高度 0 處一並讀取一系列 211 列

P 以 000 111 開始，後接任意有限組，每組由 211 和一個矩陣組成。放置每個矩陣時將其第一分量增加 3。各矩陣及其值 x 組成的列表 L 滿足 Groups.Placed 0 L，且假設待求值的整個矩陣為標準矩陣。

    s = w^(1 + w^x_1 + ... + w^x_r)
    H(x) = psi_0(psi_s(x))

| 矩陣 M | 值 | evaluate(M[i]) = evaluate(M)[n] 的充要條件 |
|---|---|---|
| [P 200](VaultLast.lean) | H(1) | i = n |
| [P 210](VaultTagCopies.lean) | H(W_1) | i = n+1 |

200 將從 111 開始的部分橫向並列。即使各組的列表不同，[argument](VaultTape.lean) 仍將根的參數讀作 W_s 的和。210 將 P 每次錯開 2 層疊放。由 [insert](VaultTagLift.lean)，每疊一層就應用一次 H。

## 在任意高度跳過各組 211 之後

將 P 換為在 SRO[k] 後附加 111 和上述各組得到的矩陣。設 L 滿足 Groups.Placed k L，且各行中求值的矩陣均為標準矩陣。s 同上。

    H = W_(W_(...W_s...))   （應用 W 共 k+1 次）
    b = 0  （k = 0）、H  （k > 0）
    F(x) = psi_0(b + psi_s(x))

| 矩陣 M | 值 | evaluate(M[i]) = evaluate(M)[n] |
|---|---|---|
| [P 111](VaultSlopeGap.lean) | psi_0(H + W_w) | 對所有 i, n 均不成立 |
| [P 200](VaultHighExact.lean) | F(1) | k = 0 時當且僅當 i = n，k > 0 時當且僅當 i = n+1 |
| [P 210](VaultHighDiag.lean) | F(W_1) | k = 0 時當且僅當 i = n+1。k > 0 時對所有 i, n 均不成立 |

即使不相等，也可證明共尾性。設 t = evaluate(M)，對所有 n 有下式。

    P 111          t[n+1] < evaluate(M[n+2]) < t[n+2]
    P 210, k > 0   t[n]   < evaluate(M[n+2]) < t[n+1]

這由 [111 的求值](VaultSlopeCap.lean) 和 [210 的迭代](VaultOrbit.lean) 得出。後者中，M[n+1] 的值為對 psi_0(H) 應用 n 次 F 所得的項。

## 取出 200 下方的矩陣

記僅將第一分量加 2 的操作為 lift。設 D = P ++ lift(M) 為標準矩陣，M 以 000 開始。另設 P 200 和 P 210 也為標準矩陣。

- 由 [Diag.earlier](VaultProjection.lean)，M 為標準矩陣，且存在 n 使 rank(M) <= rank((P 210)[n+1]) < rank(D)。
- 若小於 D 的矩陣都已通過驗證，則對於 x = evaluate(M) 有 [x < F(x)](VaultOrbit.lean)。由 [insert](VaultForestRow.lean) 得 evaluate(D) = F(x)。M 的根數任意。
- 當 M 至少有兩列時，若末列為 000 則 [evaluate(D[i]) = evaluate(D)[i]](VaultForestSucc.lean)，否則 [evaluate(D[i]) = F(evaluate(M[i]))](VaultForestLimit.lean)，對所有 i > 0 成立。後一情形使用 M 的共尾性。

[VaultEmbed](VaultEmbed.lean) 處理更一般的對角展開。若 E = A ++ [(d+1,1,0)] 為標準矩陣，且末列第二分量的父列為首列，則對空矩陣或以 000 開始的矩陣 M 有下式。

    A ++ liftBy(d+1, M) 為標準矩陣  <=>  M 為標準矩陣且 M < E

此映射在 E 以下保序，嚴格增大 M 的秩，且像仍在 E 以下。當 M 為末列不等於 000 的極限時，該映射與所有展開可交換。至此未使用關於翻譯映射的假設。

## 從中間的 111 開始重新讀取

設 A 為任意非空單根前綴，B 為 111 後接一系列 211 組的部分。若 A 的末列引用 B 首列的下標，則 A 的求值也會變化。即便如此，由 [Side.initial_eq](VaultJointEq.lean)，只要固定所引用的下標 s，之前各列對根的貢獻 b 就保持不變。令 F(x) = psi_0(b + psi_s(x))。

對於首個不一致處的候選矩陣，[Free.test](VaultFreeTest.lean)、[Free.Cap.test](VaultFreeCut.lean)、[Joint.test](VaultJointTest.lean) 除了檢查 A、B 的形狀，還檢查各組矩陣是否為小於原矩陣的標準矩陣，以及所需項的標準性等。若這些前提成立，便可排除以下候選矩陣。

- A B lift(M) 且 M 非空的情況。值為 F(evaluate(M))。[Free.bounds](VaultFreeSteps.lean) 和 [Joint.bounds](VaultJointSteps.lean) 從 M 的基本序列推出共尾性。M 可有多個根。
- D = A B 210 的情況。值為 F(W_1)。若 A 未引用 B 的首列，則 [evaluate(D[i+1]) = evaluate(D)[i]](VaultFreeSeries.lean)。若有引用，則 [evaluate(D)[i] < evaluate(D[i+2]) < evaluate(D)[i+1]](VaultJointSeries.lean)。

[VaultChecks](VaultChecks.lean) 檢查了 A 為 000 111 211 200 和 000 111 211 210 的情況。兩者均在開頭的連續區間之外。檢查的是應用上述一般定理所需的條件，包含這些矩陣的整個區間的秩保持性尚未證明。

## 展開第二分量為正、第三分量為 0 的末列

此處假設標準矩陣 M 中除首列外各列的第一分量均為正。列號從 0 開始。記末列 p 的第二分量的父列為 r。

### 複製起點為首列時

設 M = P (d+1,1,0) 且 r = 0。F(x) 是將 P (d+1,0,0) 末列的 o 值固定為 x 後對首列求值的 [applyAt](VaultSocketRun.lean)。[代入](VaultSocketTree.lean) 表明，對任意非空單根標準矩陣 B，將其第一分量增加 d+1 後接到 P 末尾，若所得矩陣為標準矩陣，則其值為 F(evaluate(B))。

    evaluate(M)      = F(W_1)
    evaluate(M[n+1]) = F^n(evaluate(P))

[展開前](VaultSocketLimit.lean) 和 [展開後](VaultSocketOrbit.lean) 的公式均未假設秩保持性。若 [Path.found](VaultSocketTest.lean) 為真，則進一步對所有 n 有下式。

    evaluate(M)[n] <= evaluate(M[n+2]) < evaluate(M)

判定時檢查從末列往根的方向上發生變化的子列的貢獻，以及[規範化的條件](VaultSocketFrame.lean)。已證明[從首項開始的所有迭代均可使用這些條件](VaultSocketRead.lean)。

### 複製起點為任意列時

無論 r 為 0 還是正數，均可用 [Case.orbit](VaultPivotRead.lean)。記將 M 末列的 o 值固定為 x 後第 i 列的值為 F_i(x)。s 為 M[2] 中第 r 列的 o 值。

    o(M[n+2],r)      = F_r^n(s)
    evaluate(M[n+3]) = F_0(F_r^n(s))

根據[依賴關係的順序](VaultPivotOrder.lean)，可先完成不依賴末列的計算和後續副本內的計算。由[這兩部分的方程](VaultPivotSplice.lean)，複製次數增加一次後第 p 列的值等於原第 r 列的值。此迭代公式也未假設秩保持性或項的標準性。

若 [Trace.found](VaultPivotTest.lean) 為真，則利用對角化的位置和對首項的檢查，[對所有 n](VaultPivotCover.lean) 可推出下式。

    evaluate(M)[n] <= evaluate(M[n+3]) < evaluate(M)

此判定處理值的變化從子列傳向父列、途中下標保持不變的情況。判定為假也未必意味著共尾性不成立。

對於[規範化使迭代位置前進一位的情況](VaultPivotAdvance.lean)，也逐列計數。[實例](VaultPivotExamples.lean) 包括複製起點不是首列的情況。

## 末列為 (d,0,0) 且 d 為正時

記末列在第 0 行的父列為 r，末列的位置為 r+L。M[n] 中有 n 個長度為 L 的塊橫向並列。以下假設 n >= 2。

- [各副本的根的值](VaultFlatValues.lean) 除最後一個外均為同一個項 u。只有最後一個是刪去原矩陣末列後算出的值 v。
- 原來的 r 計入父列的和時，[第二個及以後的副本](VaultFlatCount.lean) 全部計入和。僅當第一個副本是升級的目標且去掉末列後成為 topped 時，才不計第一個。在此情況下計入的個數 k 為 n-1，其他情況為 n。
- 這些公式適用於原求值滿足 [Good3](VaultFlat.lean) 的標準矩陣。下面的判定也檢查這一條件。

設 x = evaluate(M)，y = evaluate(M[n])。

| 判定為真的情況 | 結論 | 例 |
|---|---|---|
| [Horizontal.found](VaultFlatTest.lean)，v = u | y = x[k] | [000 111 210 320 400 等](VaultFlatExamples.lean) |
| [Horizontal.Short.found](VaultShortTest.lean)，v 小於 u 且 [smaller](VaultShort.lean) 為真 | x[k-1] <= y < x[k] | [000 111 210 300 等](VaultShortExamples.lean) |
| [Horizontal.Delay.found](VaultDelay.lean)，v = u 且首個貢獻在規範化時被吸收，k >= 2 | y = x[k-1] | [000 111 210 320 300 等](VaultDelayExamples.lean) |

三者均為單根標準矩陣 M 上的充分條件。第一種判定利用基本序列的第一項確認[規範化時分割參數的位置](VaultFlatSplit.lean)，再推廣到任意正下標。第二種判定借助 Buchholz 的關係 Lhd 加強[副本之和](VaultShortSum.lean) 的上界。由此可知，替換父列的參數後仍得到標準項，因而[可將上下界傳遞到根](VaultShortRead.lean)。

## 在第三行只複製一列時

若 M 的最後兩列為 (d,e,0) (d+1,e+1,1)，則 [M[n+2] 的尾部](VaultLadder.lean) 由從 i = 0 到 n+1 的 (d+i,e+i,0) 依次排列而成。記第一個位置為 r，M[2] 中 r 的下標為 V。

[Ladder.found](VaultLadderTest.lean) 將 V 分成無窮部分 B 和有限部分 k，檢查 V = B+k 及路徑上的規範化等條件。對單根標準矩陣 M，若判定為真，則對所有 n 有下式。

    o(M[n+2],r)      = psi_V(W_(V+n+1))
    evaluate(M[n+2]) = evaluate(M)[k+n+1]

在[尾部的計算](VaultLadderTerms.lean)中，下標逐一遞增的中間各項會在規範化時消失。[開頭部分的計算](VaultLadderPrefix.lean)可限制在兩個副本內。用 [Case.exact](VaultLadderRead.lean) 將兩者連接起來。

[例子](VaultLadderExamples.lean) 中，000 111 210 321 對應 k = 0，000 111 210 321 320 431 對應 k = 1。

還有[不假設判定通過的公式](VaultLadderOrbit.lean)。令 s(v) = sf(v+1)、C(v,0) = sf(W_v)、C(v,n+1) = sf(psi_v(sumN([C(s(v),n)])))，則將 M[2] 末列的輸出設為 C(s(V),n) 後對首列重新求值，得到 evaluate(M[n+2])。

## 在第三行複製任意長度時

記末列的位置為 p，第 2 行的父列為 r，L = p-r。下標從 0 開始。D 為 M[2] 的前 p+1 列。F_i(x) 為把 D 末列的 o 值設為 x 後重新求出的第 i 列的值。

- 由 [Case.value](VaultThirdCut.lean)，對單根標準矩陣 M，當 n >= 2 時有 evaluate(M[n]) = F_0(o(M[n],p))。
- 由 [Case.common](VaultThirdFixed.lean)，M[n] 中 r 和 p 的下標 V, V' 在 n >= 2 時不變。
- 若 M[n] 的求值滿足 Good3，則由 [Case.copied](VaultThirdCopy.lean) 可從 x = o(M[n],p) 得到下一個值。

      o(M[n+1],p) = shO(V,V',F_r(x))

[Case.step_iff](VaultThirdOrbit.lean) 將下一個 Good3 歸結為檢查 D 中 p 之前的列。若 r = 0 且 D 的末列是首列的直接子列，則[其他子列的貢獻](VaultThirdDirect.lean)固定。[Root.loop](VaultThirdLoop.lean) 利用其和與新子列的貢獻，同時歸納證明 Good3 及值的公式。

| 充分條件 | n >= 0 時的結論 | [例](VaultThirdExamples.lean) |
|---|---|---|
| [High.found](VaultThirdTest.lean) | x[n+1] < evaluate(M[n+2]) < x[n+2] | 000 111 210 300 111 |
| [Moving.found](VaultThirdExact.lean) | evaluate(M[n+2]) = x[n+2] | 000 111 210 210 111 |

這裡 x = evaluate(M)。上行的 x 為 psi_0(b + W_w)，展開後為 [psi_0(b + psi_(n+1)(b))](VaultThirdHigh.lean)。下行中，[變化的 W_w 位於和或 psi 的參數內部](VaultThirdMoving.lean)。

### 複製起點位於中間時

已取消 r 為 0 的限制。以下判定給出單根標準矩陣的充分條件。它們均從 M[2] 出發，同時對所有 n 證明 M[n+2] 的 Good3。

- [Rising](VaultRisingRoute.lean) 處理 V' = V+1 的情況。設 V 的有限部分為 l。令 k = l+n+1，則 x[k] <= evaluate(M[n+2]) < x[k+1]。例如 [000 111 210 321 321](VaultRisingExamples.lean) 中下標按 w+1, w+2, ... 遞增。利用[規範化時取出的和的首段在區間內不變的條件](VaultRisingSplit.lean)，在父列處也保持上下界。
- [Stride](VaultStrideTest.lean) 也處理 r 與末列之間夾有其他父列的情況。存在固定的 k，使得對所有 n 有 evaluate(M[n+2]) = x[k+n+2]。例如 [000 111 211 111 211](VaultStrideExamples.lean) 中 k = 0，000 111 211 111 210 321 421 中 k = 1。

Stride 的思路是利用末列下標 s 的基本序列每次加上一個固定的項來前進。[Jump.next](VaultStride.lean) 從 s[k+1] = V' 出發，給出替換 shf(V,V',s[k+n+1]) 恰為 s[k+n+2] 的條件。將其依次提升到[外圍的和或 psi](VaultStrideMove.lean)、[各列的求值](VaultStridePath.lean)、[整個矩陣的求值](VaultStrideRoute.lean)。

### 最後一個副本及其父列的下標變化時

- 在第 0 行，[Layers](VaultLayersTest.lean) 處理最後一個副本的輸出 X 小於中間副本的情況。若第一個副本不計入和，則 i 為 m-1，否則為 m。當 m >= 4 時，對判定所用的 d 令 k = i-2+d，則 x[k] <= evaluate(M[m]) < x[k+1]。判定嘗試 d = 1 和 d = 0。包括[第一個副本在規範化時消失的情況](VaultLayersFirst.lean)和[最後一個副本影響多個父列的情況](VaultLayersPass.lean)。
- 在第 0 行，若複製起點是用於計算下標的葉子，則在 [Bumps](VaultBumpTest.lean) 的條件下，當 m >= 2 時有 evaluate(M[m]) = x[m+1]。例如 [000 111 211 300 111 211 300](VaultBumpExamples.lean) 中父列的下標為 w^(m+1)。[每個副本的貢獻](VaultBumpCopy.lean) 對父列的指數為 1，對父列的和為 0。
- 在第 1 行，[Raised](VaultPowerTest.lean) 可用於 [000 111 211 310 110 221 321 420](VaultLayersExamples.lean) 這樣的例子。[對所有迭代證明](VaultPower.lean)隨複製而變化的值 X 滿足 w^X = X，並[在中間各列的下標中也代入 X](VaultPowerPlug.lean)。[Orbit.series](VaultPowerOrbit.lean) 證明瞭迭代編號為 n*(k+1)+i 的一般情形下的共尾性。
- 第 2 行的 Rising 允許第一個副本的參數 c 和固定部分 b 滿足 c <= b。[000 111 210 321 410 321](VaultLayersExamples.lean) 是 c < b 的例子。

## 用固定的矩陣讀取三種展開

[Recurrence.formula](VaultRecurrence.lean) 中，設 M 為單根標準矩陣，末列既非 000 也非 100。n 為任意自然數。未假設 Good3 或秩保持性。

    sequence(M,n) = evaluate(M[n+3])

計算 sequence 只需矩陣 M 和至多用三個副本構成的矩陣。隨 n 改變的是計入和的次數或項的迭代次數。

- 第 0 行的展開見 [Weighted.Case.formula](VaultWeightedFormula.lean)。在 M[3] 中，在父列的子列列表中讀取中間副本的根 n+1 次。下標計算引用同一列表時也這樣做。將[子列的對應](VaultWeightedKids.lean)與[升級的對應](VaultWeightedLink.lean)結合起來應用於[求值方程](VaultWeighted.lean)。也[考慮了](VaultWeightedRoot.lean)第一個副本不計入和的情況。
- 第 1 行的展開見上文的 [Pivot.Case.orbit](VaultPivotRead.lean)。
- 第 2 行的展開將下標保留為變量 v。[Block.formula](VaultThirdUnconditional.lean) 使用下式。

      G(0,v)   = finishAt(v)
      G(i+1,v) = combine(v,G(i,next(v)))
      sequence(M,n) = F_0(G(n+1,V'))

  finishAt 是在 M[1] 中將 r 的下標設為 v 所求出的 r 的輸出。next 是在 M[2] 中將 r 的下標設為 v 所求出的 p 的下標。combine(v,y) 是在 M[2] 中進一步將 p 的輸出設為 y 所求出的 r 的輸出。[next 不依賴 y](VaultThirdBoundary.lean)。這裡用到[去掉一個副本時的方程](VaultThirdBlock.lean)和[副本之前的下標相等性](VaultThirdGlue.lean)。

## 與全域命題等價的上確界條件

在 [Recurrence.complete_iff_layers](VaultLayersCases.lean) 中，全域命題等價於下述條件。M 限定為長度至少為 2、不含 100 且 outsideLayers 為真的單根標準矩陣。

> evaluate(M) 為標準項，且對任意標準項 y 有下式。
>
>     y < evaluate(M)  <=>  存在 n 使 y < sequence(M,n)

考慮首個不一致處時，由所有更小矩陣的正確性還可推出 sequence(M,n) 的各項為標準項且嚴格遞增。剩餘問題是該序列的上確界是否等於原求值結果。


[Rise.complete_iff_outsideLayers](VaultLayersCases.lean) 證明瞭 [Complete](Forest.lean) 與以下命題等價。

> 對任意使 outsideLayers M 為真的 M 和任意自然數 n，存在 j >= n+2，使 evaluate(M) 為標準項且 evaluate(M)[n] <= evaluate(M[j]) < evaluate(M)。

給出 M, n, j 後即可計算[判定結果](VaultCheck.lean)。對所有 n 都存在 j 這一點尚未證明。

假設存在首個不一致處，可推出[候選的形狀](VaultCases.lean)和[前綴的限制](VaultGuard.lean)。[rest](VaultTail.lean) 是跳過 SRO[k] 後的剩餘部分，若緊接著有 111，則還跳過該列及各組 211。只剩此部分大於 R 且[至少有兩列](VaultWide.lean)的情況。由 [back](VaultReturn.lean)，若剩餘部分以 200 開始，則第一分量會在其後回到 1。

## 有限枚舉與首個不一致處

[Sweep.list](VaultSweep.lean) 從前綴出發枚舉長度不超過 n、不含 100 的單根標準矩陣。[mem_iff](VaultSweepExact.lean) 證明枚舉無遺漏。[remain](VaultSweepCases.lean) 是根據候選形狀和已知的充分條件篩選後的列表。

對長度不超過 8 的矩陣運行 remain，僅得到以下一項。

    000 111 211 300 210 111 211 300

[Carrier](VaultCarrier.lean) 處理第 5 列的下標變化通過升級傳到第 4 列的情形。此例中 M[n] 的第 5 列和第 4 列的下標均為 w^(n+1)。實際使用下標的列可以不同於複製起點的父列。[refined](VaultSweepRefined.lean) 進一步排除[這一情況](VaultCarrierTest.lean)。長度上限 8 是運行枚舉得出的結果。

[obstruction_iff](VaultObstruction.lean) 證明全域命題失敗等價於存在發生下列情況之一的候選。在此候選處，所有更小的標準矩陣都正確，且 sequence(M,n) 的各項為標準項且嚴格遞增。

1. evaluate(M) 不是標準項。
2. 存在 n 使 evaluate(M) <= sequence(M,n)。
3. 存在標準項 y < evaluate(M)，對所有 n 有 sequence(M,n) < y。

## 消除第 0 行與第 1 行的比較條件

p 為末列的列號，r 為複製起點，o(i) 為第 i 列的輸出，v(i) 為其下標。Good3 指所有列的 o 和 v 都為標準項，且每個父列計入和的子列的輸出從左到右單調不增。

[Truncation.erase](VaultTruncateApply.lean) 處理從標準矩陣 M 刪去末列得到的矩陣 T。若 M 滿足 Good3 且 T 的所有列的 o 均為標準項，則 T 也滿足 Good3，且對保留的每一列 i，

    o_T(i) <= o_M(i)    v_T(i) <= v_M(i)

上式成立。按調用順序對[下標的計算](VaultTruncateSub.lean)和[輸出的計算](VaultTruncate.lean)作同時歸納證明。T 中計入的子列為 M 中計入的子列的首段，在 T 中最後計入的子列之前，輸出相等。若最後一個子列的下標變化，則該子列在 T 中的參數為 0。

令 x = evaluate(M)。當單根標準矩陣 M 滿足 Good3 且 T 的輸出全為標準項時，[兩行的 sandwich](VaultLowerRows.lean) 給出以下結果。

- 在第 0 行，若 r > 0 且 M[k+3] 滿足 Good3，則 x[k+1] <= evaluate(M[k+3]) <= x。比較中間副本與最後一個副本，得到[父列輸出](VaultLocalCounted.lean)的上界。若影響下標，則分為[父列](VaultLocalParent.lean)與[祖父列](VaultLocalGrand.lean)兩種情況，歸結為[刪去末列時的和](VaultLocalDrop.lean)。
- 在第 1 行，若對 0 <= m <= k 的每個 m，M[m+3] 所有列的輸出均為標準項，則 x[k] <= evaluate(M[k+3]) <= x。從[最初的比較](VaultTruncateApply.lean)開始保持[上界](VaultLocalCap.lean)。[複製起點處的對角迭代](VaultLocalDiagonal.lean)給出下界。

右端允許取等號。對於首個不一致處，由於展開後的值嚴格遞增，可用更靠後的展開的上界得到嚴格不等式。這正是 [obstruction_misses](VaultLocalTest.lean) 的論證。

## 足以推出全域結果的兩個命題

在 [complete_of_good](VaultIsolate.lean) 中，由以下兩個命題可推出全域的秩保持性和逆轉換。

1. 所有標準矩陣均滿足 Good3。
2. 對 refined 中剩餘的第 2 行候選 M，存在任意大的 n 使得對某個 s >= 0 有下式。

       X = o_M(r)
       fsD(X,natT(n+1)) <= o_{M[s+n+3]}(r) <= X

fsD 是指定對角化所用項的基本序列運算。利用[複製起點的參數是極限](VaultUpperRow.lean)和[r 左側參與求值的列](VaultLocalCut.lean)，[將此上下界傳到根](VaultLocalPropagate.lean)。在 [complete_of_regular](VaultIsolate.lean) 中可將假設 1 限制在候選及其展開結果等。兩者為充分條件，在全域上均尚未證明。

## 在第 2 行按末列的父列分類

以下假設候選 M 和所有 M[n+1] 均滿足 Good3。p = r+L 為末列，其第 2 行的父列為 r，第 0 行的父列為 q。令 V = v_M(r)、X = o_M(r)。

- q = r，且無升級指向末列。[CountedRoot.bounds](VaultCountedBounds.lean) 對所有 k 證明 fsD(X,natT(k)) < o_{M[k+2]}(r) < X。利用[刪去最後一個子列的不等式](VaultBeforeLast.lean)與[初值的估計](VaultCountedSeed.lean)後，對[迭代公式](VaultCountedForm.lean)應用[上界](VaultFixedLimit.lean)。
- q = r，且從 p-1 升級到 p。由 [Upgrade.orbit 和 bound](VaultUpgradeBounds.lean)，對 M[1] 中 r 的參數應用 m 次 sh(V,V+1)，就得到 M[m+1] 中的參數。若 k <= m+1，則 fsD(X,natT(k)) <= o_{M[m+1]}(r) <= X。
- 若 q != r，則在第 0 行中 q 的父列為 r，p 為 q 的 bump。若 r 的和計入 q，且 q 之前的參數 B 在 sh(V,S) 下不變，則 [Middle.bounds](VaultMiddleBounds.lean) 給出與第一種情況相同的嚴格上下界。S 為 M[2] 中 q 的下標。

[Thin.Basic 和 Thin.Context](VaultThin.lean) 僅用矩陣結構、求值的一致性、Good3、求值順序以及刪去一列的不等式。[replay](VaultReplayProof.lean) 替換 Ytosk 現有證明項和命題中的常量，每次都作為新定理由內核檢查。對於原有的較強假設中無法以這種方式使用的部分，給出了[另一個證明](VaultThinMiddle.lean)。

[complete_of_gaps](VaultNarrowRoot.lean) 將第 2 行的比較條件限制到 [Gate.Missing](VaultGate.lean)。剩餘的是 q != r 且以下二者之一成立的情況。

1. 從 q-1 升級到 q，r 的和不計入 q。
2. 計入 q，但 B 不保持不變，UpgSibV 也不成立，且在 q 之前有未計入的子列 d 滿足 v_M(d) <= S。

若有反例，它必定滿足這些條件。滿足這些條件的矩陣未必真是反例。

## q != r 時的共同遞推式

無論是否計入 q，設 M 和 M[n] (n >= 2) 滿足 Good3。設 G 為將 q 的各個 bump 除末列 p 外的貢獻加到 1 上得到的和，S = V + w^G。記 M[n] 中 r 的輸出的參數為 X_n。

    o_{M[n]}(r) = psi_V(X_n)
    X_(n+1) = sh(V,S,X_n)
    o_{M[k+2]}(r) = psi_V(sh(V,S)^k(X_2))

考察[展開後的父列和子列](VaultIndirectLayout.lean)可知，在 M[n] 中 r 最後計入的子列為 q，q 計入的子列僅有 p。由[下標的計算](VaultIndirectLevels.lean)，r 的下標為 V，q 和 p 的下標均為 S。r 在 q 之前計入的各子列的輸出不依賴 n。

記僅由這些子列構成的參數為 B。[X_n 大於 B，且所有加數均不小於 psi_S(0)](VaultIndirectFrame.lean)。故 sh(V,S,X_n) 的加數均不小於 psi_(S+1)(0)。因此在 q 和 r 兩處規範化的結果都是 sh(V,S,X_n) 本身。[Indirect.orbit](VaultIndirectOrbit.lean) 是將此遞推式應用於任意 k 的定理。

### 用有限個項比較所有 k

[Indirect.test](VaultIndirectTest.lean) 將 o_M(r) 的參數與 X_2 配對，[沿右端追蹤](VaultIndirectRoute.lean)。

- 若為和，則確認首個加數相等且在 sh(V,S) 下不變，再比較剩餘部分。
- 進入 psi_a 的參數時，確認下標 a 相等，且 V < a 和 shf(V,S,a) = a 成立。
- 若原項為 psi_U(0)，U = V + w^(G+1)，則只需另一項開頭的下標 t 為標準項且 V < t < U。
- 若原項為 psi_A(0)，另一項開頭的下標 D 為標準項且 V < lev(D)，則可用同一規則比較 A 和 D 的內部。在此範圍內 shf 與 sh 相等，反復迭代也不會超出此範圍。在[例](VaultIndirectExamples.lean)中的 000 111 211 310 111 211 上，此規則使比較深入下標一層。

此判定通過時，由 [Route.bounds](VaultIndirectSandwich.lean) 可對所有 k

    fsD(o_M(r),natT(k)) < o_{M[k+2]}(r) < o_M(r)

推出上式。[complete_of_finite_tests](VaultRouteGap.lean) 給出全域的充分條件，即所有標準矩陣均滿足 Good3，且在其餘矩陣上此判定均成功。每個矩陣的判定是有限的，但矩陣長度沒有上限。僅憑判定失敗還不能得到反例。

## Good3 歸納法中考察的位置

[Sound](VaultExtensionSound.lean) 是 Good3 與 FrameOT 的組合。FrameOT 要求從左到右將子列計入和的每一步中，父列的項也都是標準形。這比 Good3 的假設更強。

記 M 的末列列號為 p，令 T = M.take p。設 T 滿足 Sound，M 中首次出現問題的父列為 i。「首次」按[求值時的調用順序](VaultExtensionSound.lean)衡量。i 的下標和 i 所計入的子列的值已經是標準項。

- 由 [Data.agree](VaultExtension.lean)，不受添加末列影響的計算在 T 和 M 中相同。此處無需 M 的 Good3。
- 若計入[新的末列 p](VaultReadyLeaf.lean) 本身，則 p 不會破壞父列的標準形，且[不超過之前任何兄弟列的輸出](VaultReadySibling.lean)。
- i 計入的子列 j 中，可能需要檢查的僅限 [Candidate](VaultExtensionEdges.lean) 中的兩類。兩類均有 j < p。
  1. T 中未計入而 M 中新計入的 j。它是 p 在第 0 行的父列，也是 i 最後計入的子列。
  2. T 中也計入且值發生變化的 j。M 中在 j 之後計入的子列至多一個。

[Probe](VaultReady.lean) 檢查以下兩點。

1. 若 j 左側緊鄰的計入子列為 a，則 o_M(j) <= o_M(a)。對於已計入的子列，僅需檢查[值增大的情況](VaultExtensionPair.lean)。
2. v_M(i) < v_M(j) 時的[分量上界](VaultExtensionSafe.lean)。記 j 的輸出為 psi_s(y)，父列剛計入 j 後的參數為 D。要求在父列下標的層級上看到的 y 的所有分量均不超過 D，且當 D != y 時，s 的所有分量也均不超過 D。

[all_sound](VaultReadyScan.lean) 證明瞭所有標準矩陣上的 Sound 與此歸納法的局部條件 Scan 等價。[complete_of_scan](VaultReadyScan.lean) 假設 Scan 及 RootGap 中剩餘矩陣上的 Indirect.test 成功，給出全域的結論。兩個假設在全域上的證明都還有待完成。

## 添加末列時追蹤分量

在 [Review](VaultWalkReview.lean) 中，對於先於父列 i 計算的父列，也將子列輸出的順序納入歸納假設。此外，即使在規範化時下標 s 消失的 D = y 情形，也要求 s 的分量不超過 D。將加上此條件後的性質記為 [Valid](VaultWalkBound.lean)。review_iff 證明的是所有標準矩陣上的 Valid 與 Review 等價。

### 新計入和的列

設第 j 列的下標是從 j-1 升級的目標。計入 j 時，記上一個計入的兄弟列為 d。

1. [previous](VaultWalkPath.lean) 證明瞭 d 的存在，以及從 o(d) 的計算沿最後一項貢獻追蹤至 v(j) 的計算的路徑的存在。若緊鄰的前一個兄弟列未計入，則退回到使用該兄弟列下標的前一棵子樹。途中跳過的兄弟列個數無上限。
2. [guard](VaultWalkGuard.lean) 保持第 1 行的祖先關係，[through_bump](VaultWalkBump.lean) 保持用於下標的最後一個孫列的分量。由 [carry](VaultWalkCarry.lean)，從父列 i 可見的 v(j) 的分量包含在 d 的輸出的參數中，或在參數為 0 時包含在下標中。
3. [stored](VaultWalkStored.lean) 證明這些分量都包含在父列計入 j 之前的參數 B 中。這裡僅需對左側各子列和已計算的父列施加順序條件。

對於 T 中未計入而 M 中首次計入的 j < p，[j 是此升級的目標，且 j 計入的子列集合為空或僅含 p](VaultWalkFresh.lean)。[j 的參數的分量只能是 0](VaultWalkZero.lean)。因此若在 B 處父列為標準形，則由 [fresh_bound](VaultWalkRisk.lean)，j 的兩個分量條件都成立。**還需另外與兄弟列比較順序**。

### 先前已計入的列

[grow](VaultWalkGrowth.lean) 證明在 i 的輸出之前調用的下標和輸出不會因添加末列而減小。無需使用整個 M 的 Good3。這裡對[下標的比較](VaultWalkSub.lean)和[最後計入的子列的比較](VaultWalkMove.lean)作同時歸納。

由 [Risk](VaultWalkRisk.lean) 與 [split_risk](VaultWalkSplit.lean) 可知，若分量的不等式首次失效，則在 T 中計入的 j 的輸出嚴格增大，且發生以下情況之一。令 a = v_M(i)、s = v_M(j)、o_M(j) = psi_s(y)，D 為剛計入 j 後的參數，並設 a < s。

- **下標增大**。在 T 中，j 為 topped，即沒有子列或最後一個子列為 bump。s 增大，沒有從 j-1 到 j 的升級，且 j 的第 2 行非零或 j 自身被升級到另一列。超過 D 的分量在 s 中。[此時參數](VaultWalkTop.lean)的分量不超過 1 或為 s 的分量。
- **下標不變**。在 T 中，j 不是 topped。超過 D 的分量在 y 中從層級 a 可見，但從層級 s 不可見。它既不是 s 的分量，也不是 T 中 j 的參數的分量。由 [advance](VaultWalkBound.lean) 的比較，原有分量仍滿足上界。

合併 [holds](VaultWalkList.lean) 和 [complete_of_review](VaultWalkReview.lean) 後，全域剩餘的充分條件為兄弟列的比較 Pairs、排除上述兩種失敗的 Clear 以及第 2 行的 RootGap 上 Indirect.test 的成功。三者在全域上的證明都還有待完成。

### 所有標準矩陣上的充要條件

[good_iff](VaultWalkRecover.lean) 證明瞭所有標準矩陣上 Good3 與 Review 等價。

- 由 [retained](VaultWalkRetained.lean)，若變化的下標的某個分量超出上界，則規範化不會消去該下標。[regular](VaultWalkRegular.lean) 給出全域上 Sound 與 Review 的等價性。
- [recover](VaultWalkRecover.lean) 恢復計入 j 之前父列的標準性。若 j 先前已計入，則在 T 中使用同一個和。若 j 為新計入的列，則它是最後一個子列。若之前的和 B 非空，則 y < o(j) <= B 成立，不發生改寫，B 成為最終參數的首段。假設全域的 Good3，按長度歸納得到全域的 Sound。

### 兄弟列的下標和輸出

[Twins](VaultWalkAnchor.lean) 是以下條件。若第 0 行父列相同的兩個連續子列的列值相同，第 1 行大於父列且第 2 行為 1，則右側下標不大於左側下標。比較也包括未計入和的子列。將所有標準矩陣上的 Twins 稱為 Matching。**Matching 本身尚未證明**。

- [different](VaultWalkColumns.lean) 證明，當計入的子列的列值不同時，除右側子列 j 引用 j+1 的情況外，右側下標小於左側下標。這裡不需要 Twins。
- [next_le](VaultWalkForward.lean) 使用 j+1 的前一個兄弟列，由 Twins 也能處理引用 j+1 的情況。[subs](VaultWalkTwins.lean) 導出計入的子列的下標單調不增。對於新計入的子列，由 [fresh_pair](VaultWalkTie.lean)，即使下標相等，輸出的順序也得以保持。
- 因此 [Ties](VaultWalkPairs.lean) 僅需在先前已計入的右側子列的輸出增大、列值和下標均相等、且右側子列的和非空時比較參數。
- [complete_of_twins](VaultWalkReduce.lean) 由 Matching、局部的 Ties 和 Clear、HiddenTest 給出全域結論。在 Good3 下可從 Twins 得到 UpgSibV，因而可排除第 2 行的 RootGap 中計入 q 的情況。HiddenTest 指未計入 q 時 Indirect.test 成功。

### 下標一側超出上界時的推論

以下假設 Twins。設父列 i 計入 j，且 a = v(i) < s = v(j)。

1. [narrow](VaultWalkNarrow.lean) 對第 1 行大於父列且第 2 行為 1 的列的下標證明，其開頭的層級不超過父列的下標，若超過，則該下標形如 W_t，從高於父列的層級可見的分量僅有 0。[低孫列](VaultWalkLow.lean)的下標不超過父列的下標，[高孫列](VaultWalkHigh.lean)則為最後一個葉子。若有高項，則[吸收之前的低項](VaultWalkLevel.lean)。
2. 由 [right 和 risk_row](VaultWalkRight.lean)，升級到 j+1 時從 a 可見的 s 的分量僅有 0，而 InIndex 情形下 j 的第 1 行大於 i 的第 1 行，且第 2 行為 1。
3. [excess_omega](VaultWalkExcess.lean) 證明，當 D 的所有加數都大於冪的參數時，若冪中有不小於 D 的分量，則參數中也有不小於 D 的分量。用 [from_grand](VaultWalkGrand.lean) 追溯至 bump 的子列的輸出。若為高葉子，則用 [relay](VaultWalkRelay.lean) 轉到右側兄弟列的下標，降低計算次序。
4. 由 [index_return](VaultWalkStrict.lean)，若 InIndex 中超出上界，則存在 j 或其右側的兄弟列 q、相應的 bump 子列 d 和 d 的子列 k，使 v(k) = a 且 psi_a(D) < o(k)。若取等號則與 k 的輸出的標準性矛盾。

### 參數一側也歸結為同一比較

[Hidden](VaultWalkHidden.lean) 描述從層級 a 可見但從層級 s 不可見的大分量的來源。條件是在從層級 a 可見的位置存在下標不小於 a 且小於 s、參數不小於 D 的 psi。利用 D 的各加數均不小於 W_s，反向追蹤[和與規範化](VaultWalkPieces.lean)、[冪](VaultWalkPower.lean)和[求值調用](VaultWalkSources.lean)。

從 j 向下，僅在第 1 行大於 i 的第 1 行時繼續。j 的 bump 下方單獨處理。此範圍內[有子列的列的下標均不小於 s](VaultWalkFloor.lean)。因此該列自身不會生成上述 psi。轉到右側兄弟列的下標時，使用下標一側的結果。[第 1 行首次不超過 i 的第 1 行的列](VaultWalkExit.lean)的下標不超過 a。要在那裡看到大分量，下標必須等於 a。

由 [trace](VaultWalkTrace.lean) 和 [both](VaultWalkBoth.lean)，兩種失敗均可推出存在滿足以下條件的列 k。

- 它是 j 下方第 1 行首次回到不超過 i 的第 1 行的列，或是在 j 右側兄弟列的 bump 正下方回到該範圍的列。精確位置由 [Reentry](VaultWalkBack.lean) 指定。
- 它先於 i 的輸出計算，且 v(k) = a、o(k) > psi_a(D)。

[complete_of_returns](VaultWalkCriterion.lean) 將全域的充分條件歸納為 Matching、Comparisons、HiddenTest。Comparisons 包括 Ties 和要求上述位置的 k 滿足 o(k) <= psi_a(D) 的 ReturnBound。ReturnBound 未包含存在超出上界的分量這一假設。尚未證明此條件的必要性。

### 無需反復計算即可比較展開後的列

以下僅討論第 2 行中 r 不計入 q 的情況。p 為末列位置，q 為 p 的第 0 行父列，r 為 p 的第 2 行父列且不同於 q。下標從 0 開始。

    P = M[2] 的前 |M| 列
    V = v_M(r)
    G = 1 與 q 在 p 之前各子列的 bumpTerm 之和
    S = V + w^G
    X = M 中 r 的輸出 psi_V(X) 的參數
    B = P 中 r 計完 q 之前的子列時的參數
    Y = M[2] 中 r 的輸出 psi_V(Y) 的參數

[原來的 q 的下標](VaultSeedTarget.lean) 為 V + w^(G+1)，[P 中 q 的下標](VaultSeedLower.lean) 為 S。
[Seed](VaultSeedSound.lean) 是 X 與 B 之間的 Route。僅需與原矩陣長度相同的矩陣即可描述。

- [prefix_le](VaultSeedPrefix.lean) 證明瞭 M[1] 中的參數不超過 B。若 B 不為 0，則由 [pair](VaultSeedPair.lean)，Y 不超過 B 的移位結果或形如在 B 後附加尾部。前一種情況用 B 移位 k 次和 k+1 次的結果夾住 Y 移位 k 次的結果。後一種情況中，附加尾部保持 Route。由 [seed_bounds](VaultSeedSound.lean)，從所有標準矩陣上的 Good3 與 Seed 可推出對所有 k 的嚴格上下界。
- [fixes](VaultSeedFixed.lean) 證明在 Good3 和 Twins 下，即使存在指向 q 的引用，X 在移位下也不變。
- 根據 [Fork.same](VaultSeedFork.lean)，若 M 和 P 中同一父列在 q 之前計入同一子列，則父列的下標和該子列之前的輸出序列相等。

### 需要檢查到哪個子列

以下假設 Matching 和所有標準矩陣上的 Good3。記 r 最後計入的子列為 d。由 [front](VaultSeedFront.lean) 得到 d 的存在性及從 d 的輸出通向 q 的下標的路徑。

- d 不計入子列時，由 [follow](VaultSeedFollow.lean) 和 [Front.linked](VaultSeedFront.lean)，從 d 到 q 是一系列對兄弟列的引用。無需計入中間的兄弟列。每一步從 bump 下方的高葉子前進到下一個兄弟列 j。此時由 [Link.value](VaultSeedTower.lean) 有 v(d) = W_(v(j))。在 P 一側也讀取相同的形狀，[linked](VaultSeedLinked.lean) 無需限制步數即可推出 Seed。
- d 計入子列時，最後計入 [Flat](VaultSeedFlat.lean) 中的 e。e 的第 1 行父列為 r，第 2 行為 0。若 e 不計入子列，則由 [Flat.jump](VaultSeedJump.lean) 轉到 e+1 的兄弟列，此後到 q 的路徑與上述相同。[normalize](VaultSeedLow.lean) 比較末項下標不超過父列下標時的規範化，[terminal](VaultSeedTwo.lean) 得到 Seed。

[complete_of_deep](VaultSeedCriterion.lean) 由 Matching、Comparisons 和剩餘情況下的 Seed 給出全域結論。剩餘情況為 r、d、e 均計入子列的情況。例如 000 111 211 210 310 111 211 中 r = 0、d = 1、e = 3、q = 5。

### 沿計入的子列追蹤到底

[constant](VaultSeedLaneRoot.lean) 處理無論沿最後計入的子列追蹤多少層，第 1 行的值都與 d 相同的情況。進一步利用 [Route.no_fixed](VaultSeedNoFixed.lean) 中比較的兩項之間不存在移位不動點的事實，用 [Tail.up](VaultSeedNormalize.lean) 和 [Context.resolve](VaultSeedLast.lean) 也處理了第 1 行的值在途中發生變化的情況。例如 000 111 211 210 321 420 410 111 211 中 r = 0、d = 1、q = 7，路徑 0, 1, 3, 4, 6 的第 1 行為 0, 1, 1, 2, 1。末端 6 的高度與 d 相同，故可推出此情形的 Seed。

[complete_of_tips](VaultSeedHigh.lean) 的充分條件為 Matching、Comparisons、HighTips。HighTips 考察不計入子列且第 1 行高於 d 的末端 j，若其在 M 和 P 中的下標分別為 a 和 b，則問 psi_a(0) 與 psi_b(0) 之間是否存在 Route。

### 去掉對末端高度的假設

[complete_of_order 和 complete_of_comparisons](VaultSeedReduction.lean) 不假設 HighTips。前者從 Matching 和所有標準矩陣的 Good3 推出 Complete，後者從 Matching 和 Comparisons 推出 Complete。無需再對基本序列的展開展示額外的不等式。這些仍是有條件的定理。

[Context.solve](VaultSeedSolve.lean) 按計算各列輸出的調用次序歸納。即使從第 1 行值較高且沒有計入子列的列，也可經 [highEnd](VaultSeedEndJump.lean) 與 [highBump](VaultSeedEndBump.lean) 回到次序嚴格更小的輸出調用。

- 用 [calc_bump](VaultSeedBumpValue.lean) 取出最後一個孫列的輸出 x 後，下標為 s + w^(B + w^(C + x))。s 是第 1 行父列的下標，B 和 C 分別為外層和內層先前累加的和。
- 由 [parentFixed](VaultSeedBehind.lean) 和 [sameBumps](VaultSeedEarlier.lean) 等可知，s、B、C 在兩側相等且在移位下不變。由 [Route.cut](VaultSeedCut.lean)，兩側的和都將左側各項保留到同一位置。由 [PairOT.powerSum](VaultSeedPowerSum.lean)，取冪後仍保留比較下一個和所需的性質。
- 由 [bumpIndex](VaultSeedBumpIndex.lean) 經過兩次取冪回到原下標，再由 [from_matching](VaultSeedAll.lean) 得到不限制長度的 Seed。

### 從全域假設中去掉兄弟列的比較

由 [matching](VaultOrderMatching.lean)，若所有標準矩陣均滿足 Good3，則 Matching 成立。[earlier](VaultOrderEarlier.lean) 處理展開前已有的兄弟列，[step](VaultOrderStep.lean) 處理包括副本邊界處的任意兄弟列。間接情形的 [from_matching](VaultSeedAll.lean) 只需原矩陣上的 Twins。因此可按展開生成的過程歸納提供此假設。[complete_of_regular](VaultOrderMatching.lean) 的假設只有 Good3 在全域成立這一條。

### 將 Good3 分解為輸出的標準性和第 2 行的根的條件

[regular_iff](VaultRegularEquiv.lean) 證明所有標準矩陣的 Good3 等價於以下兩個條件的合取。

- 各列的輸出為標準項。由此可推出下標的標準性。
- [Centres](VaultRegularCentre.lean) 成立。對於滿足 Good3 且在第 2 行展開的矩陣 M，記末列的第 2 行父列為 r。若 n 至少為 2，則 M[n] 中 r 計入的子列的輸出單調不增，且 r 的輸出不超過 M 中 r 的輸出。

由第 0 行的 [flat](VaultRegularFlat.lean) 和 [earlierStep](VaultRegularShort.lean) 以及第 1 行的 [pivot](VaultRegularPivot.lean) 可知，對這兩行只需輸出的標準性與展開前矩陣的 Good3。對第 2 行原有的各列，[old](VaultRegularOld.lean) 利用輸出和下標的調用次序，同時證明子列的降序性質和值的上界。新列可由 [copy2](VaultRegularCopy.lean) 和 [copied](VaultThirdCopy.lean) 處理。綜合這些結果的 [complete](VaultRegularEquiv.lean) 仍是有條件的。
