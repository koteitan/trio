[← Back](../README.md) | [Chinese (Simplified)](OmegaBundle-zh-Hans.md) | [Chinese (Traditional)](OmegaBundle-zh-Hant.md) | [English](OmegaBundle.md) | [Japanese](OmegaBundle-ja.md) | [Korean](OmegaBundle-ko.md)

# A(w+1) 以下で基本列をもう 1 手たどる

[元の写像と 2 手までの変換](Index-ja.md) | [証明済み区間](Grove-ja.md) | [変換関数](OmegaBundleConvert.lean) | [元の写像の階数に残る条件](OmegaBundleSup.lean)

w は omega、W = psi_w(0)、W_i = psi_i(0)、U(x) = psi_w(x) とする。
A(b) = psi_0(W_b) と置く。T(b,n) は A(b+1) の第 n 基本列項であり、
T(w,n) = psi_0(U^(n+1)(0)) である。U の肩の数は反復回数を表す。
角括弧は第 0 項から始まる googology-lean の基本列を表す。

## 使い方

```lean
import Inverse.OmegaBundleChecked
open Googology.Notation.ExBuchholz
open Ytosk.Inverse.Index.NextLayer.Deeper

#eval convert? (Input.term ⟨0,0,2⟩).1
-- some [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)]
#eval convert? Term.tw
-- some [(0,0,0),(1,0,0)]
#eval convert? Term.tW
-- none
```

入力は Term である。Input.term ⟨n,i,j⟩ は例示用に T(w,n+2)[i][j] を作る。
[decode](OmegaBundleDecode.lean) は項から U の反復回数、添字、基本列の番号を復元する。
復元した数から入力を作り直し、元の項に一致する場合だけ採用する。

[accepted_iff](OmegaBundleConvert.lean) によると、次のいずれかを満たす可算標準項でちょうど変換できる。
前の変換を g、今回の変換を h と書く。

- g で変換できる。
- [Grove の上端 c](Grove-ja.md) 以下である。
- g で変換でき、かつ A(w+1) 以下のある項の基本列項である。

extends_old は g の出力が全て保たれることを示す。
[original_goal](OmegaBundleChecked.lean) は正の添字で元の exbToTrio との一致を示す。
A(0) には従来の補正を使う。
Pair.val は ytosk の Val との一致、Pair.reach は 1 回以上の展開による到達の保存と反映、
Pair.compare_rank は階数の大小関係の一致を示す。

## 共終性が成り立つ範囲

[cofinal_iff](OmegaBundleChecked.lean) と [Pair.closed_iff](OmegaBundleCofinal.lean) により、
h で変換できる項 a について、以下の三つは同値である。

1. a は [1 手までの変換 f](Index-ja.md) の定義域にあるか、c 以下か、g で変換できて A(w+1) 以下である。
2. a の全ての基本列項が h で変換できる。
3. h(a) のどの展開先 M に対しても、a の基本列項 b があり、h(b) から 0 回以上の展開で M へ到達できる。

特に T(w,n+2)[i][j] でこの条件が成り立つのは、i = 0 なら j が 0 または 1、i > 0 なら j = 0 の場合に限る（fresh_iff）。
T(w,2)[0][2] は h で変換できるが、条件 3 は成立しない。この点で [Pair.missing](OmegaBundleCofinal.lean) は h の像に入らない展開先の存在も示す。

## 第 0 基本列項をどう扱ったか

[GroveIndex](GroveIndex.lean) で、g の出力には次の 2 行列の間にあるものがないことを証明した。
小さい方は T(w,1) の像、大きい方は T(w,2)[0] の像である。

    000 111 210 111
    000 111 210 300

B(n) を 000 111 の後に、深さ 2 から n+1 までの (d,1,0) を順に並べた行列とする。B(0) は 000 111 である。
H(n) は B(n) の後に (n+2,1,0) と (n+3,0,0) を付けた行列で、T(w,n+2)[0] の像である。
D(n,k) は H(n) の第 k 展開であり、BM4 ではコピー数 k+1 を使う。
I(n,k) = h(T(w,n+2)[0][k]) と置く。

| 行列 | B(n) の後に続く列 | U を n+1 回適用し psi_0 で包む前の引数 |
|---|---|---|
| D(n,k) | (n+2,1,0) を k+1 個 | W*k + W_1 |
| I(n,k+1) | (n+2,1,0) を k+1 個と 111 | W*(k+1) |

I(n,0) は T(w,n) の像である。
[OmegaBundleSteps](OmegaBundleSteps.lean) で両側の展開式を、
[OmegaBundleSearch](OmegaBundleSearch.lean) で次の厳密な順序を示した。

    I(n,k) < D(n,k) < I(n,k+1)

ここで < は左の行列へ右の行列から 1 回以上の展開で到達できることを表す。
[Joined.closed](OmegaBundleClosed.lean) はこの結果と正の番号の結果を組み合わせ、A(w+1) 以下の g の全入力で、両側のどの展開先にも接頭辞探索が成功することを示す。

## 階数の一致に残る条件

[OmegaBundleRank](OmegaBundleRank.lean) の rank_iff は、h 全域の階数保存が次の 2 群での階数保存と同値であることを示す。

- b > w に対する T(b,n+1)[i] の像。
- T(w,n+2)[i][j] の像のうち、i = 0 なら j >= 2、i > 0 なら j >= 1 のもの。

[OmegaBundleSup](OmegaBundleSup.lean) の original_iff は、元の exbToTrio の全ての正の添字での階数保存について、別の必要十分条件を与える。
b ごとに、次の項の列 u と、対応する行列の列 f を取る。

| b | u(n) | f(n) |
|---|---|---|
| w | psi_0(U^(n+1)(W*2)) | B(n) の後に (n+2,1,0) を 2 個と 111 |
| w より大きく epsilon_0 未満 | T(b,n+1)[0] | g(u(n)) |

P(n) を u(n) の階数、Q(n) を f(n) の階数とすると、必要十分条件は全ての b で次の両方が成り立つこと。

    全ての i について、ある j で Q(i) <= P(j)
    全ての i について、ある j で P(i) <= Q(j)

これは A(b+1) の階数が sup_n (P(n)+1)、その像の階数が sup_n (Q(n)+1) であることから従う。
各 n での P(n) = Q(n) を仮定する必要はない。両方の不等式を全ての b で示すことは未解決である。
