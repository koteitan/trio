[← Back](../README.md) | [Chinese (Simplified)](OmegaPartition-zh-Hans.md) | [Chinese (Traditional)](OmegaPartition-zh-Hant.md) | [English](OmegaPartition.md) | [Japanese](OmegaPartition-ja.md) | [Korean](OmegaPartition-ko.md)

# 添字 omega+1 までの区間

[添字ごとの変換](Index-ja.md) | [添字 epsilon_0 までの区間](Shield-ja.md) | [全域で残る命題](Width-ja.md)

w は omega、W_i = psi_i(0)、U(x) = psi_w(x) とする。U^m は m 回の反復を表す。
行列の大小には標準行列の辞書順を使う。第 1 成分で親子を定める。

## 無条件で得られる上界

B(m) を 000 111 の後ろに (2,1,0) から (m+1,1,0) まで順に並べた行列とする。m >= 1 とする。
以下の各行で、標準行列 M が左の上端未満であることと、M 自身を含む全展開先の ytosk 値が右の上端未満であることは同値になる。上端の行列自身は右の値を取る。

| 行列の上端 | 項の上端 | 証明 |
|---|---|---|
| B(m) | P(m) = psi_0(U^m(W_1)) | [separates](OmegaSeparation.lean) |
| B(m) 111 | T(w,m) = psi_0(U^(m+1)(0)) | [inside_tag](OmegaIntervals.lean) |
| 000 111 210 320 | A(w+1) = psi_0(W_(w+1)) | [inside_wall](OmegaIntervals.lean) |

B(m) は最下行の行列をコピー数 m で展開した結果である。間には B(m) 111 が入り、P(m) < T(w,m) < P(m+1) となる。

### 列の条件

各列 i に 0 以上 m 以下のラベル f(i) を割り当てる。以下の条件を満たす割り当てが存在することを Fits m と書く。

- 第 3 成分が 1 なら f(i) > 0 とする。
- f(i) = 1 なら全ての子の第 2 成分は 0 とする。
- f(i) > 0 で子 j の第 2 成分が親以上なら、第 2 成分は親子で等しく、第 3 成分は子で 0、かつ 0 < f(j) < f(i) とする。

[fits_iff](OmegaLayers.lean) は Fits m が B(m) 未満と同値であることを示す。何らかの m で Fits m を満たすことは A(w+1) の像未満と同値になる。
[short_iff](OmegaShort.lean) は、Fits (m+1) の条件に「ラベル 1 の列は第 3 成分が 0 で、上げもない」を加えると B(m) 111 未満と同値になることを示す。

この範囲では、[subscript](OmegaIndices.lean) により、各列の v は第 3 成分が 1 または上げがあれば w、その他は第 2 成分である。w の列から w の子へ進むとラベルは必ず減る。有限の添字での標準化では引数の内部から項が出てくることがある。[Below.fold と upper_fold](OmegaBound.lean) はこの場合を含めて上界を示す。

[omega_column](OmegaFold.lean) により、添字が w の列の値は、子の値を左から順に sumN で足して U を適用したものに等しい。さらに、その列の値が標準項であることと和が標準項であることは同値である。
[subscripts_sorted](OmegaSiblings.lean) は、同じ親を持つ列の v が左から右へ増えないことを示す。どちらも階数保存を仮定しない。

## 階数保存までに残る証明

[partition](OmegaPartition.lean) は、A(w+1) の像より下の全行列で証明を完成させることと、次の各区間で [Bridge](OmegaBridge.lean) を示すことが同値だと証明する。

| 区間 | 行列の下端と上端 | 項の下端と上端 |
|---|---|---|
| First | [D](Grove-ja.md) から B(2) | [c](Grove-ja.md) から P(2) |
| Left n | B(n+2) から B(n+2) 111 | P(n+2) から T(w,n+2) |
| Right n | B(n+2) 111 から B(n+3) | T(w,n+2) から P(n+3) |

n は 0 以上。Bridge の内容は次の通り。

> 行列 M は両端を除く区間内の標準行列、a は下端を除き上端を含む区間内の可算標準項で [critical](Width-ja.md) を満たすものとする。a の基本列項のうち下端を超えるものが全て、行列の下端より大きく M より小さい行列の値として現れるならば、a も行列の下端より大きく M 以下の行列の値として現れる。

この条件は各区間の内部で調べられ、順序数を使わない。条件そのものの証明は残っている。全ての区間で成り立てば、[rank_at と tower_at](OmegaPartition.lean) により元の変換の添字 w+1 での階数保存と全ての T(w,m) での階数保存が従う。

[arch_partition](ArchCut.lean) により First は、下端を [000 111 210 200 200](Arch-ja.md) とその値 psi_0(U(W_w+2)) に引き上げた BeyondArch と同値である。
