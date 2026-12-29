[← Back](../README.md) | [Chinese (Simplified)](Width-zh-Hans.md) | [Chinese (Traditional)](Width-zh-Hant.md) | [English](Width.md) | [Japanese](Width-ja.md) | [Korean](Width-ko.md)

# 階数の一致と逆写像の全域性

[階数の基本事項](Rank-ja.md) | [元の変換の範囲](Shield-ja.md) | [上界の証明](WidthAgreement.lean) | [基本列による判定](WidthClosure.lean)

[Common.complete_iff_agreement](WidthAgreement.lean) で次の二つが同値になった。

1. 全ての可算標準項に ytosk の評価の逆像がちょうど一つあり、全ての標準行列が像に入り、階数が保存される。
2. 標準行列 M と可算標準項 a の階数が同じなら、M の ytosk 値は a である。

対象の行列は SRO 未満とする。2 を Agreement と呼ぶ。2 自体は未証明である。従来の [Common.complete_iff](Common.lean) で別に課していた順序型の上界は 2 から従う。

## どこで上界を得るか

行列側の順序型を H、項側を L とする。H が L より大きければ、階数がちょうど L の標準行列 M がある。M の展開先 M[n] はすべて階数が L 未満なので、Agreement により、M[n] の階数はその評価値の表す順序数に等しい。

ここで [Width.marker](WidthExpand.lean) を使う。M の長さを m と置く。

    W(x) = psi_x(0)
    k = m * (3 + 2*m) + 2 + 2*m
    evaluate(M[n]) < psi_0(W^(k+2)(1))

右辺の肩の数は反復回数である。この不等式はコピー数 n によらず、評価の降下性も標準性も仮定しない。右辺は L 未満の標準項なので、M[n] の階数に 1 を足したものの上限も L 未満になる。これは M の階数が L であることに反する。逆向きの L <= H は [Common.lower](Common.lean) による。

## なぜコピー数によらないか

[Width.depth](Width.lean) は和に出る各項の添字を再帰的にたどったときの最大段数である。引数の内部は別に扱う。標準化 sf でこの段数は増えない。全列の添字 v が k 段以下なら、[deep](Width.lean) により、評価結果の引数の内部まで k+1 段以下になる。

- [WidthEdge](WidthEdge.lean) は v の依存先を親、上げ先、のりしろの子を経た孫に分ける。上限に 1 を加える必要があるのは孫を読む場合だけである。
- [WidthPrefix](WidthPrefix.lean) はコピーしない先頭部分に戻る回数を依存順位の減少から抑える。
- [WidthGate](WidthGate.lean) と [WidthCopy](WidthCopy.lean) は行の値をずらすコピーを扱う。新しい根が祖先から上げられるとき、その祖先が読む孫の第 2 成分は祖先より小さい。これが、コピーごとに深さが 1 増えるのを防ぐ。
- [WidthHorizontal](WidthHorizontal.lean) はずらさないコピーを扱う。次のコピーを読むのは上げのときだけである。元の行列でコピー元の末子はのりしろの子ではない。このため、根が読む孫からは同じ高さで次の根に戻れない。

## 順序数を使わない残りの命題

w を omega、W_i を psi_i(0)、U(x) を psi_w(x) と書く。

    t = U(W_w + 1)
    c = psi_0(t + U(W_1))
    d = psi_1(t + W_2)

[Width.critical](WidthShape.lean) は、a が c より大きい単項 psi_0(b) であり、b の全ての加法単位が d より真に大きいかを判定する。最初の不一致があれば、この判定を通る項で起きる。理由は、最初の不一致の直前まで、引数の全加法単位が d 以上の単項が共終に存在するためである。候補の最後の加法単位が d 以下だと、それを取り去ったところから候補までの間に、そのような単項が一つも入らない。

[Width.closure_iff](WidthClosure.lean) により、次の命題は全域での目標と同値である。

> 上の判定を通る可算標準項 a と標準行列 M を任意に取る。a の基本列の各項が M より辞書順で小さい標準行列の値として現れるならば、a は M 以下のどこかで現れる。

各基本列項を表す行列はばらばらに選べる。M の直下の展開先に限定しない。逆像の一意性を仮定する必要もない。
