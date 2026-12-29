[← Back](../README.md) | [Chinese (Simplified)](Levels-zh-Hans.md) | [Chinese (Traditional)](Levels-zh-Hant.md) | [English](Levels.md) | [Japanese](Levels-ja.md) | [Korean](Levels-ko.md)

# 有限添字の入れ子と階数保存

[最初の分岐](Branches-ja.md) | [階数の定義](../../../rank.md) | [Lean の例](RidgeExamples.lean)

ここでは W_a = psi_a(0)、w は最小の無限順序数、P = (000)(111) とする。
末尾の引数 x を変えて得る項を V(x) = psi_0(W_w + psi_1(x)) と書く。

## 逆写像を証明した区間

| 上端 | 行列 | 逆写像 |
|---|---|---|
| V(W_1) | P (110)(210) | [Low.segment](LowCut.lean) |
| V(W_2) | P (110)(220) | [Woods.segment](WoodCut.lean) |
| V(W_3) | P (110)(220)(330) | [Levels.segment](LevelCut.lean) |

各行とも 0 から上端を含む全区間について、標準行列への全単射、共終性、階数保存を証明した。
単射性には行列からの ytosk 評価の一意性を使う。全射性と階数保存には各点の下での降下性と共終性を使う。
行列の階数は googology-lean の bmsAllL 2 の階数である。全域の Desc3 や EvalCof は仮定しない。
1 回の展開の保存と可換性には [反例](../README-ja.md) がある。

[LevelCut.lean](LevelCut.lean) の Levels.run_iff と Levels.run_iff_rank を使うと、
区間内で segment.run? が M を返すことを評価関係でも階数でも判定できる。
Levels.search_iff により、SRO から始める探索も有限の予算で同じ行列を返す。
区間外での segment.run? の none は、そこでの対応の有無について情報を与えない。

## 行列から項を読み戻す

[Woods.lean](Woods.lean) は添字 1、[Levels.lean](Levels.lean) は任意の正の有限添字を扱う。
Word(d,M,t) を次の規則で作る。shift は全列の第 1 成分を d だけ増やす。

- 行列 A とその全展開先について評価の正しさを証明済みで A の値が x なら、Word(d,shift(d,A),x)。
- Word(d+1,L,x) と Word(d,R,y) が成り立ち、i > 0 なら、Word(d,(d,i,0) ++ L ++ R,psi_i(x) + y)。

[LevelPath.lean](LevelPath.lean) の read は、この列のまとまりをより大きな行列の中で読む。
第 1 行の親は子の範囲を決める。第 2 行の親へは値がちょうど 1 下がるので、
第 3 成分が 0 で添字の変更も起きない箇所の添字は i になる。

[LevelResolve.lean](LevelResolve.lean) の correct では、
Word(1,M,t) で P ++ M が標準、psi_0(W_w + t) が標準なら、P ++ M の評価値と階数がこの項に一致する。
一般形は P を Graft.Seed の条件を満たす行列に替えられる。
[LevelRange.lean](LevelRange.lean) の exhaust は、P より上でこの形の行列以下にある根が 1 個の標準行列を同じ規則で表せることを示す。

## 複製開始点と基本列

[LevelSpan.lean](LevelSpan.lean) では末尾が (d,r+2,0) の場合に、
第 2 行の親 (k,r+1,0) から末尾直前までを C、その前を B とする。
項のうち C に対応する部分を H と書く。末尾を変数にした 1 引数の式である。

- 行列の n コピー展開は B に C を n 個つなぐ。j 個目は j = 0 から数え、第 1 成分に j*(d-k) を足す。
- 各コピーは H を 1 回適用する。Span.iterate は n 個のコピーが H^n(0) を表すことを示す。
- Span.diagonal により H(W_(r+2)) の基本列の第 n 項は H^(n+1)(0)。
  外側の式はこの基本列を保つ。0 コピーは 1 コピーより小さく、1 コピーから先の共終性で足りる。

## 標準化を必要とする点

P (110)(220)(330) をそのまま読むと psi_1(psi_2(W_3)) が現れる。
この部分は非標準で、ytosk の sf が psi_1(W_3) に直す。
[LevelNormal.lean](LevelNormal.lean) の not_ot と normal は両方の事実を検査している。
この点では添字のずれが消え、n = 0 を含めて展開の値が V(W_3) の基本列の第 n 項に等しい。

[Staircase.lean](Staircase.lean) の erase と flight_read は、
この余分な添字を消す計算を任意の長さに拡張する。
[Ridge.lean](Ridge.lean) と [RidgePath.lean](RidgePath.lean) で次を証明した。

```text
Q       = P (110)(221)
eval(Q) = V(W_w)
Q[n]    = P (110)(220)...(n,n,0)
eval(Q[n]) = V(W_n) = fs(V(W_w),n)   (n >= 2)
```

Q[0] は P、Q[1] は P (110)。全ての n で評価値が下がり、展開先は共終になる。
Q と Q[n] には SRO からの探索でも到達できる。Ridge.pass は Q で Criterion.Test を証明する。
Q の階数保存を得るには、これらの展開先の下の区間でも証明が要る。

[LevelGaps.lean](LevelGaps.lean) の complete_of_later は、一般の接頭辞について
長さ 4 以上の階段までの区間、(110)(221) 以降の枝、pack の直後の (111)、(200)、(210) に残る場合を絞っている。
