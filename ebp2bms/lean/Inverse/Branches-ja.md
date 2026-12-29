[← Back](../README.md) | [Chinese (Simplified)](Branches-zh-Hans.md) | [Chinese (Traditional)](Branches-zh-Hant.md) | [English](Branches.md) | [Japanese](Branches-ja.md) | [Korean](Branches-ko.md)

# (110) と (211) の下に行列を入れる

[階数の定義](Rank-ja.md) | [冪と対数](Epsilon-ja.md) | [Lean の計算例](BranchExamples.lean)

## 逆写像と階数保存を無条件で証明した区間

[LowCut.lean](LowCut.lean) の `Low.segment.run?` は、次の区間を相互に変換する。

| 側 | 範囲 |
|---|---|
| 拡張ブーフホルツ | 0 以上 psi_0(W_w + psi_1(W_1)) 以下の可算標準項 |
| 3行 BMS | 空行列から (000)(111)(110)(210) までの標準行列 |

w は最小の無限順序数、W_a は psi_a(0)。行列の順序は左からの辞書順。
評価には ytosk の `Val`、階数には googology-lean の `Rewrite.rank (bmsAllL_wf 2)` を使った。

- `Low.run_iff` で、逆写像が M を返すことと、M が区間に属して元の項に評価されることが同値。
- `Low.rank_val` と `Low.run_iff_rank` は同じ対応を階数で表す。
- `Low.goals` はこの区間の単射性、全射性、共終性、階数保存を含む。1回の展開の保存と可換性には従来の反例がある。
- [LowSearch.lean](LowSearch.lean) の `Low.agrees` は、SRO から始める Lean の探索でも十分な予算で同じ答えが得られることを示す。`Low.checked` が上端に至る10回の展開を検査する。

いずれも全域の降下性や共終性を仮定しない。旧区間の上端 psi_0(W_w + psi_1(w)) はこの区間の内部にある。

## (110) による構成

M の各列の第1成分に d を足す操作を shift(d,M) と書く。P は根が1つの行列で、評価値が psi_0(b) とする。

```text
put(P,M) = P ++ (110) ++ shift(2,M)
V(b,x)   = psi_0(b + psi_1(x))
U(P)     = P ++ (110)(210)
```

[Low.lean](Low.lean) で、(110) の子が M の根と順番まで一致し、その評価の和が M の値 x になることを示した。
P の根以外の列は新しい子を持たず、後から付けた列から添字の変更も受けない。
従って、和が標準形で x が十分小さいとき、put(P,M) の値は V(b,x) になる。

[LowStep.lean](LowStep.lean) と [LowTree.lean](LowTree.lean) では、空行列、後続、極限に分けて全ての展開先に帰納法を使う。

- M が空なら P の直後に (110) を付ける。階数は P の階数を超える最小のイプシロン数。
- M の末尾が (000) なら、末尾を落とした行列を N とする。展開は (110) と shift(2,N) をまとめて複製する。
- それ以外では M の展開と put が可換。M の展開の共終性が V(b,x) に引き継がれる。

[LowLimit.lean](LowLimit.lean) と [LowCut.lean](LowCut.lean) では U(P) の値と展開を計算した。
P に関する条件は `Graft.Seed P b` と `Low.Large P (Om one)`。U(P) が標準行列であることも使う。

```text
evaluate(U(P)) = psi_0(b + psi_1(W_1))
U(P)[0]        = []
U(P)[n+1]      = put(P,U(P)[n])
evaluate(U(P)[n+1]) = fs(evaluate(U(P)),n)
```

この場合は添字が1ずれる。`Low.attach` によれば、U(P) 未満のどの標準行列 M でも put(P,M) が標準となり、上の評価式を満たす。
P = (000)(111) とした計算例は次のとおり。

| x | V(W_w,x) の行列 |
|---|---|
| 0 | (000)(111)(110) |
| w | (000)(111)(110)(200)(300) |
| eps(0) | (000)(111)(110)(200)(310) |
| psi_0(W_w) | (000)(111)(110)(200)(311) |

## (211) による構成

```text
A(k)    = SRO[k+1]
stem(k) = SRO[k] ++ (111)
piece(M) = (211) ++ shift(3,M)
pack(k,[M1,...,Mr]) = stem(k) ++ piece(M1) ++ ... ++ piece(Mr)
F(k,x) = psi_0(W_(...W_x...))    W を k+1 回使う
```

[Construction.lean](Construction.lean) の `chain_iff` は、pack が A(k) 未満の標準行列となる条件を与える。
各 M が標準で、ある n について全て A(k)[n] 以下、かつ大きい順に並ぶことと同値。同じ行列が続いてもよい。これは行列の展開関係だけで証明した。

[Groups.lean](Groups.lean) と [Terminal.lean](Terminal.lean) の評価式では、各 M の評価がその展開先まで証明済みで、値 x が A(k) の値未満であることを使う。

```text
t = 1 + w^x1 + ... + w^xr
evaluate(pack(k,[M1,...,Mr])) = F(k,w^t)
```

`Groups.all_correct` では、対象より小さい全行列についての帰納法の仮定から、空でないリストについてこの評価値と階数の一致が従う。
この帰納法は全域ではまだ閉じていない。

[Spiral.lean](Spiral.lean) では最後に空行列をもう1つ付けた場合を扱う。m > 0 の展開先の値は F(k,w^t * m) で、基本列の第 m 項に一致する。
[Stem.lean](Stem.lean) では空リストを扱う。k > 0 のとき、stem(k) の正の m コピーへの展開の値は F(k,m) になる。

## 全域の証明で残る場合

[Gates.lean](Gates.lean) の `complete_of_late` までの整理では、接頭辞 P は SRO[k] または pack(k,L)。
[Sibling.lean](Sibling.lean) で必要な短い拡張の標準性を示し、[LowRange.lean](LowRange.lean) で P より上、U(P) 以下の区間を処理した。
残る場合に現れる列は次のとおり。Q は後続の列を表す。

- P ++ (110)(210) ++ Q で Q が空でない場合
- P ++ (110)(220) ++ Q または P ++ (110)(221) ++ Q
- P が pack の場合に、P の直後が (111)、(200)、(210) のいずれかになる場合

この一覧は必要条件であり、列を任意に連結すれば標準形になるという主張は含まない。
