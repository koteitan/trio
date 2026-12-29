[← Back](../README.md) | [Chinese (Simplified)](Crown-zh-Hans.md) | [Chinese (Traditional)](Crown-zh-Hant.md) | [English](Crown.md) | [Japanese](Crown-ja.md) | [Korean](Crown-ko.md)

# Q 210 321 310 420 530 までの階数保存

[前回の区間](Spire-ja.md) | [階数と逆変換](CrownCut.lean) | [全体の分割](OmegaPartition-ja.md)

3 桁で 1 列を表す。前回と同じ略記を使う。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 上端 | 評価値 |
|---|---|
| Q 210 320 430 （前回） | V(psi_1(W_3)) |
| Q 210 321 | V(psi_1(W_w)) |
| Q 210 321 310 420 530 | V(psi_1(W_w + psi_1(W_3))) |

最後の行以下の**全標準行列**で階数保存を証明した。Lean では `Inverse.CrownCut` を import し、`Ytosk.Inverse.Crown.Bound` の定理を使う。

- `rank_all` は行列の階数と評価値が表す順序数の一致を与える。
- `search_iff` は上端の値以下の可算標準項について、SRO からの探索と区間の逆変換が同じ行列を返すことを示す。
- `locate_iff_rank` は接頭辞探索の成功と階数の一致を結ぶ。`onto` と `cofinal` はこの区間での全射性と共終性を与える。
- `extends_segment` により、前回の逆変換が返した行列は変わらない。

## Q 210 321 の基本列

G = Q 210 321 とする。[expand_limit](CrownGeneral.lean) によると、G[n] は Q に (2+j,1+j,0) を j = 0 から n-1 まで順に付けた行列である。

| n | G[n] | evaluate(G[n]) | evaluate(G)[n] |
|---|---|---|---|
| 0 | Q | V(0) | V(psi_1(1)) |
| 1 | Q 210 | V(W_1) | V(psi_1(W_1)) |
| 2 | Q 210 320 | V(psi_1(W_2)) | V(psi_1(W_2)) |
| 3 | Q 210 320 430 | V(psi_1(W_3)) | V(psi_1(W_3)) |
| 4 | Q 210 320 430 540 | V(psi_1(W_4)) | V(psi_1(W_4)) |

[exact_indices](CrownLimit.lean) は、両辺が一致する必要十分条件が n >= 2 であることを示す。階数の証明には n+2 番目の展開先を使う。最初の 2 項を除いても、任意の基本列項を上から押さえる展開先が残る。

さらに H = G 310 420 530 とすると、H[n] は G 310 に (4+j,2,0) を n 個付けた行列である。こちらは [Upper.step_eval](CrownUpper.lean) により、n = 0 からすべての n で両辺が一致する。

## どの標準化を扱えるか

前回は、Q 210 の下に現れる正の有限添字の木をそのまま項として読み、標準項になることを仮定していた。例えば Q 210 320 430 では psi_1(psi_2(W_3)) を psi_1(W_3) に直す個別の証明が必要だった。

今回の [forest_rank](CrownCut.lean) は、Q 210 M が標準行列で、`Normal.Body (Levels.idx 0) 3 M x` が成立し、V(psi_1(x)) が標準項なら使える。Body は木の内部の標準化の過程を記録する。[normalized](CrownGeneral.lean) は標準化後の引数 x に関する整礎帰納法でこれを扱う。各段で末尾を 6 通りに分け、[複製と正の添字の対角化](CrownActive.lean)、[添字 0 の対角化](CrownBranch.lean)、[可算極限の展開](CrownSolve.lean) などに帰着する。これにより、上の表の階段を任意の長さまで扱える。

321 の後ろについては、[Tail.fill](CrownTail.lean) が証明済みの可算項の行列を持ち上げて続ける場合を扱う。[extend](CrownStage.lean) はこの結果を使い、深さ 3 の `Spire.Universal` が成立する森を続ける場合に拡張する。

## 残る範囲

[crown_partition](CrownCut.lean) により、`First` の残りは H より上から 000 111 210 310 までである。SRO 未満の全域には、その先の区間の証明も必要になる。
