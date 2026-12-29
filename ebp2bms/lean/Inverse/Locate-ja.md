[← Back](../README.md) | [Chinese (Simplified)](Locate-zh-Hans.md) | [Chinese (Traditional)](Locate-zh-Hant.md) | [English](Locate.md) | [Japanese](Locate-ja.md) | [Korean](Locate-ko.md)

# 逆変換をどこまで保証できるか

[階数の証明](../../../rank.md) | [階数が一致する区間](Fan-ja.md) | [探索例](LocateExamples.lean)

`Locate.run a fuel` は SRO から展開し、先頭から列を一つずつ読んで ytosk の値と入力項を比べる。大きすぎればその接頭辞を展開し、小さすぎれば次の列を読む。列が足りなくなるとコピー数を倍にする。探索の打ち切りは逆像の不存在を意味しない。

[LocateTerm.lean](LocateTerm.lean) の `Hit a D` はこの探索が D を返すという命題。候補 D があるなら、[LocateBound.lean](LocateBound.lean) により列数 n に対して 2n(n+1)^2 回で判定できる。n は出力の長さである。

| 仮定 | 証明したこと |
|---|---|
| 入力が標準項で探索成功 | 出力は標準行列で、ytosk の Val が入力項に等しい。Hit.sound |
| 二つの探索が成功 | 到達関係を保存・反映する。Hit.reach。階数の大小も一致する。Hit.compare_rank |
| 小さい項がすべて探索成功 | 項の階数 <= 出力の階数。[Hit.lower](LocateCover.lean) |
| 小さい行列がすべて探索の像に入る | 出力の階数 <= 項の階数。[Hit.upper](LocateCover.lean) |

[accepts](LocateMatrix.lean) は SRO を除く標準行列をちょうど判定する。
[descent_iff](LocateCut.lean) により、全標準行列で値からの往復が成功することと、ytosk の値の降下性 Desc3 は同値。
[total_of_cof](LocateCover.lean) により EvalCof だけで全標準項の探索成功を導ける。

## 全域で残る問題

[closed_iff](LocateClosed.lean) は全域の目標と次の命題が同値であることを示す。任意の Hit a D について

1. a の基本列の各項 b に対して Hit b E となる E がある。
2. D の各展開先 E に対して Hit b E となる b がある。

この二つを合わせて Closed a D と呼ぶ。両方が成り立てば、googology-lean の実際の展開についても複数手での到達と共終性が従う。全域での Closed は未証明。

## SRO の展開先での証明

W_x = psi_x(0) とし、F(k,x) は x に W を k+1 回適用してから psi_0 で包む項とする。
A(k) = SRO[k+1]、B(k,n) = A(k)[n] とし、角括弧はコピー数 0 を含む ytosk の展開を表す。
[marker](LocateMarkers.lean) は A(k) の値 F(k,W_1) からの探索成功を示す。

[LocateMarkerSteps.lean](LocateMarkerSteps.lean) では F(k,W_1) の googology-lean の第 n 基本列項を、1 に F(k,.) を n+1 回適用した項として計算した。その逆像 I(k,n) は次を満たす。

    B(k,n) < I(k,n) < B(k,n+1)

ここで < は行列の階数の大小。従って基本列の 1 手と行列の 1 手はどの番号を選んでも一致しない。googology-lean の行列側の第 n 展開は B(k,n+1) なので、I(k,n) と I(k,n+1) の間に入る。Marker.raw_between が両側の到達を、Marker.closed が上記の二条件を示す。
