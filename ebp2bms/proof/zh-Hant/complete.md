[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/complete.md) | [Chinese (Traditional)](../zh-Hant/complete.md) | [English](../en/complete.md) | [Japanese](../ja/complete.md) | [Korean](../ko/complete.md)

# 求值的下降性與共尾性

[主定理一覽](../../README-zh-Hant.md#主定理)

設 $`M\in\mathcal M`$。$`E(M)`$ 是唯一確定的可數標準項，且若 $`M\ne\varnothing`$，則以下命題成立。

- 對任意 $`n\in\mathbb N`$，有 $`E(M[n])\lt E(M)`$。
- 若 $`X\in\mathcal P`$ 且 $`X\lt E(M)`$，則存在 $`n\in\mathbb N`$ 使得 $`X\leq E(M[n])`$。

## 證明

### 求值結果唯一確定

對有 $`\ell`$ 列的矩陣，要求的值為 $`v_0,o_0,\ldots,v_{\ell-1},o_{\ell-1}`$，共 $`2\ell`$ 個。
當值 $`u`$ 的公式引用 $`w`$ 時，記為 $`u\succ w`$。
在[列的下標與值](translation.md#列的下標與值)的公式中，僅將實際用到的項計為引用目標。

這裡使用關於標準矩陣依賴關係的引理。對於從 $`S`$ 展開至少一次得到的矩陣，存在一種自然數編號，使得若 $`u\succ w`$ 則 $`h(u)\gt h(w)`$，把這種編號記為 $`h`$。對從 $`S`$ 開始的展開次數作歸納可證這一引理。

- 首次展開 $`S[n]`$ 時有 $`\ell=1+3n`$。除零列的下標外，引用其他列時，引用的都是右側的列或零列的下標。因此按以下方式編號。
  - $`h(v_0)=0`$。
  - 若 $`0\lt i\lt \ell`$，則 $`h(v_i)=2(\ell-i)`$。
  - 若 $`0\leq i\lt \ell`$，則 $`h(o_i)=2(\ell-i)+1`$。
- 當展開結果為前綴時，將編號限制到剩餘各列。這包括刪除末尾零列和複製次數為 $`0,1`$ 兩種情形。
- 若複製次數至少為 $`2`$，根據展開所用的行 $`t`$ 延伸編號。在 $`t=0`$ 時依次排列副本，在 $`t=1`$ 時對複製次數作歸納。在 $`t=2`$ 時，即使把下標公式中對孫列值的引用也計入，仍可保持編號的大小關係。

按 $`h`$ 從小到大依次計算即可確定所有值。假設有兩種賦值，在值不同的位置中取 $`h`$ 最小者。該位置所引用的值全部相同，又代入同一公式，矛盾。
此外，將 $`h(u)`$ 替換為 $`\#\{w\mid h(w)\lt h(u)\}`$ 可使所有編號都小於 $`2\ell`$。

### 用於與矩陣比較的輔助序列

將[主定理中使用的基本序列](psi.md#基本序列)記為 $`X[k]`$，將用於與矩陣求值結果比較的輔助序列記為 $`X\langle k\rangle`$。
後者的對角化從 $`0`$ 開始。對於標準項和允許的下標，作如下遞歸。

- 在 $`X=\psi_A(B)`$、$`d(B)=\Omega_{\mu+1}`$、$`A\leq\mu`$ 的情形下，定義如下。
  - $`\gamma_0=0`$。
  - $`\gamma_{k+1}=\psi_\mu(B\langle\gamma_k\rangle)`$。
  - $`X\langle k\rangle=\psi_A(B\langle\gamma_k\rangle)`$。
- 其他情形使用基本序列的相應規則，右邊遞歸進行的展開也用輔助序列。

例如，若 $`X=\varepsilon_0=\psi_0(\Omega_1)`$，由於 $`\Omega_1[Y]=Y`$，有

```math
X[0]=\psi_0(\psi_0(0))=\omega,\qquad
X\langle 0\rangle=\psi_0(0)=1.
```

這裡需要的是輔助序列在 $`X`$ 以下共尾。無需兩序列在同一下標處相等。

### 比較展開所用的引理

對 $`M\in\mathcal M\setminus\{\varnothing\}`$，這裡使用的矩陣比較引理給出 $`E(M)\in\mathcal P`$ 以及以下雙邊估計。

```math
\forall k\in\mathbb N\ \exists n\geq k+2,\qquad
E(M)\langle k\rangle\leq E(M[n])\lt E(M).
\tag{1}
```

對每個 $`k`$，該引理只要求選出一個展開結果。證明的核心是當追加一列使已有列的下標也發生變化時如何比較。下面說明比較所用的歸納結構。

#### 以零列分隔的和

將第 $`0`$ 行分量為 $`0`$ 的列稱為根。在標準矩陣中，這樣的列都是零列。記僅含第一個根的初始區間為 $`A`$，從下一個根開始的部分為 $`B`$。同時證明每個根的值是標準主項，且從左向右按非增順序排列。

- 若 $`B=\varnothing`$，根的值 $`o_0`$ 就是矩陣的值。
- 若 $`B\ne\varnothing`$，由於 $`B`$ 首列為零列，在 $`B`$ 內搜索父列不會越過其左邊界。從邊界左側看，零列也不會成為提升下標的列。因此
  - $`(A\mathbin{\frown}B)[n]=A\mathbin{\frown}B[n]`$。
  - $`E(A\mathbin{\frown}B)=E(A)+E(B)`$。右邊的主項按非增順序排列，故加法不會消去左側的主項。

現在設 $`Q=E(A)`$。由 $`B`$ 上的下降性可得 $`Q+E(B[n])\lt Q+E(B)`$。
對 $`X\lt Q+E(B)`$ 的共尾性也分兩種情形。

- 若 $`X\leq Q`$，則任意 $`n`$ 均滿足 $`X\leq Q+E(B[n])`$。
- 若 $`Q\lt X`$，由主項的字典序可寫成 $`X=Q+Y`$、$`Y\lt E(B)`$。利用 $`B`$ 的共尾性，選取滿足 $`Y\leq E(B[n])`$ 的 $`n`$。

只有一個根的矩陣在展開後產生多個根的情形是 $`p=t=0`$。此時上升量均為 $`0`$，故去掉末列的區間原樣重復。因此最初排列的是相等的主項。之後只要僅展開右側部分，該部分的首個主項就不會超過 $`Q`$。於是可反復應用上述關於和的論證。

#### 只有一個根時的比較

對不超過 $`(0,0,0)(1,1,1)(1,1,0)`$ 的範圍應用初始區間的比較引理。下面說明在更大範圍內比較子列序列的歸納要點。

比較長度為 $`p`$ 的前綴與在其後追加一列所得的矩陣。對兩者均計入和的已有子列，只有在前綴中最後計入的那個子列的值可能增大。事實上，若更右側仍有計入的子列，則截至該子列的部分已確定了左側的值。

記兩組子列值的序列為 $`L,R`$，公共前綴為 $`P`$。若 $`L`$ 在字典序上較大，則有以下兩種情形。

- 若 $`R`$ 是 $`L`$ 的真前綴，則僅左側還有主項剩餘。
- 否則，可寫成 $`L=P\mathbin{\frown}(\psi_U(V))\mathbin{\frown}L'`$、$`R=P\mathbin{\frown}(R_0)\mathbin{\frown}R'`$、$`R_0\lt \psi_U(V)`$。

在後一情形下考察[標準化](translation.md#標準化)對比較的影響。記外層下標為 $`A`$，處理完 $`P`$ 後得到的參數為 $`B`$。剛處理完左側首個不同的主項時，參數 $`B'`$ 如下。

- 若 $`B\lt V`$ 且 $`\Omega_A\lt \psi_U(V)`$，令 $`D=K_{U\oplus1}(V)`$，則 $`B'=D\oplus(\psi_U(V)\ominus\psi_U(D))`$。
- 否則，$`B'=B\oplus\psi_U(V)`$。

若兩序列各自由非增排列的標準主項組成，要使標準化後左側參數不大於右側，在右側從 $`R_0`$ 起必須有滿足以下條件的主項 $`\psi_W(Z)`$。

```math
A\leq W\lt U,\qquad B'\leq Z.
```

這就是不能只比較首個差異就結束的原因。需要跟蹤右側下標較小的主項包含較大參數的情形。

#### 將比較轉移到更小編號的歸納法

記左右兩側所比較部分的起點為 $`x,y`$，到首個差異為止的長度為 $`u`$。對 $`0\leq q\lt u`$，記對應列逐行之差為 $`\delta_r(q)=a_{r,y+q}-a_{r,x+q}`$。比較條件包括以下各項。

- $`\delta_0(q)=\delta_0(0)`$、$`\delta_2(q)=0`$、$`\delta_1(q)\geq0`$。
- 若 $`x+i\preceq_0 x+j`$ 且 $`j\lt u`$，則 $`\delta_1(j)\leq\delta_1(i)`$。
- 若 $`x+i\preceq_1 x+j`$ 且 $`j\lt u`$，則 $`\delta_1(j)=\delta_1(i)`$。

在通往差異點的分支上，取兩側第 $`2`$ 行均為 $`0`$ 且保持子列對應關係和下標上下界的最後一個位置 $`z\lt u`$。若此處左側的子列值序列在字典序上不更大，則沿下一個子列或使下標增大的孫列繼續走，可在更右側找到保持條件的位置。這與 $`z`$ 的最大性矛盾。

以此比較為起點，將開始位置移至 $`(x+z,y+z)`$。長度為 $`q\leq u-z`$ 的新前綴對應原來長度為 $`z+q`$ 的前綴的尾部。事實上，新差值為 $`\delta'_r(i)=\delta_r(z+i)`$，限制範圍後上述等式和不等式仍成立。由較短前綴的子列對應關係和上下界引理，再次得到相同的比較條件。

因為新的比較位置是沿原求值的引用到達的，所以其編號按 $`h`$ 嚴格減小。應用於編號最小的反例即得矛盾。
在此比較中，對真前綴使用關於矩陣長度的歸納法，在同一矩陣內部使用關於引用編號的歸納法。下面由比較引理推出兩個結論。

### 對所有複製次數的下降性

利用標準矩陣展開關係的已知良基性，假設對從 $`M`$ 至少展開一次得到的矩陣，下降性成立。
若 $`i\leq n`$，則 $`M[i]`$ 是 $`M[n]`$ 的前綴。複製次數為 $`1`$ 的展開可逐列刪除末列，故 $`M[n]\to^* M[i]`$。

任取 $`i`$，在 $`(1)`$ 中令 $`k=i`$ 並選取 $`n`$。對從 $`M[n]`$ 開始的路徑應用歸納假設，得

```math
E(M[i])\leq E(M[n])\lt E(M).
```

第一個不等式也允許 $`M[i]=M[n]`$ 的情形。

### 共尾性

設 $`X\lt E(M)`$。由輔助序列的性質可取滿足 $`X\leq E(M)\langle k\rangle`$ 的 $`k`$。

- 若 $`E(M)`$ 是後繼項，則緊鄰其前的項不小於 $`X`$，故取 $`k=0`$ 即可。
- 若 $`E(M)`$ 是極限項，則使用輔助序列的共尾性。

對此 $`k`$ 取 $`(1)`$ 中的 $`n`$，可得 $`X\leq E(M)\langle k\rangle\leq E(M[n])`$。
對空矩陣有 $`E(\varnothing)=0`$。

## Lean 鏈接

- [求值的存在性](../../../Ytosk/lean/Ytosk/V3Total.lean#L57)
- [求值結果的唯一性](../../../Ytosk/lean/Ytosk/Val.lean#L176)
- [編號的壓縮與求值次數](../../lean/Inverse.lean#L850)
- [輔助序列的定義](../../../Ytosk/lean/Ytosk/FS.lean#L59)
- [輔助序列的共尾性](../../../Ytosk/lean/Ytosk/WfCof.lean#L68)
- [以零列為界的和的求值](../../lean/Inverse/Stack.lean#L52)
- [和的下降性與共尾性](../../lean/Inverse/Stack.lean#L113)
- [一個根產生多個根的情形](../../lean/Inverse/Forest.lean#L126)
- [按根分解及歸納法](../../lean/Inverse/Forest.lean#L425)
- [前綴中最後一個子列](../../lean/Inverse/VaultReturnTree.lean#L21)
- [標準化前後的比較](../../lean/Inverse/VaultReturnLevelStep.lean#L36)
- [對應列的逐行差值](../../lean/Inverse/VaultReturnLayer.lean#L14)
- [限制到子序列](../../lean/Inverse/VaultReturnLayerGap.lean#L70)
- [最後位置處的比較](../../lean/Inverse/VaultReturnLayerBump.lean#L168)
- [限制到較短前綴](../../lean/Inverse/VaultReturnLayerInner.lean#L242)
- [最後的歸納法](../../lean/Inverse/VaultReturnLayerDescent.lean#L14)
- [利用比較引理進行歸約](../../lean/Inverse/Remaining.lean#L58)
- [下降性與共尾性](../../lean/Inverse/Correspondence.lean#L14)
