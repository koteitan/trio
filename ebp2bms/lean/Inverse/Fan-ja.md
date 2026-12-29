[← Back](../README.md) | [Chinese (Simplified)](Fan-zh-Hans.md) | [Chinese (Traditional)](Fan-zh-Hant.md) | [English](Fan.md) | [Japanese](Fan-ja.md) | [Korean](Fan-ko.md)

# (000)(111)(210)(200) までの階数保存

[前の区間](Pier-ja.md) | [探索の正しさ](Locate-ja.md) | [Lean の定理](FanCut.lean)

W_x = psi_x(0)、w = omega、U(x) = psi_w(x) とする。
上端 M = (000)(111)(210)(200) の値は C = psi_0(U(W_w+1))。
0 から C まで、両端を含む全標準項について次を証明した。

- Fan.run_iff により、Fan.segment.run? の出力と、この区間の標準行列に対する ytosk の Val が対応する。
- Fan.rank_val により、出力の bmsAllL 2 の階数は入力の Term.val と一致する。
- Locate.Fan.rank_iff により、SRO からの接頭辞探索も階数の一致で特徴付けられる。

## 上端の基本列

[MarchLine.lean](MarchLine.lean) で M の第 n 展開を計算した。P(n) = (000) に (111)(210) を n 回続けた行列である。
R = U(W_w)、B = U(W_1) とすると

    P(n+1)       の値 = psi_0(R*n+B)
    P(n+1)(111)  の値 = psi_0(R*(n+1))

下の行は C の基本列の第 n+1 項で、上の行と P(n+2) の値の間にある。
[FanTop.lean](FanTop.lean) はこの列に加え、その下の全ての展開先を扱う。

## 区間外に使えること

[encode_run](LocateExponents.lean) は任意の k と 0 < x < C で、F(k,w^x) の逆像を x の和の各項から組み立てる。F の記法は [探索の説明](Locate-ja.md) を参照。
[ladder](LocateLimit.lean) は共終数が w の x <= C について、対応が入力と出力の双方の展開先に及ぶことを示す。区間外での階数の等しさは別途証明が必要。

[complete_above_fan](FanGaps.lean) は全域の目標を行列の形で三つに分ける。既に証明した区間より上で、各場合の Snoc.Ready が残っている。
