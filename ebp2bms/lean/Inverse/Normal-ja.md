[← Back](../README.md) | [Chinese (Simplified)](Normal-zh-Hans.md) | [Chinese (Traditional)](Normal-zh-Hant.md) | [English](Normal.md) | [Japanese](Normal-ja.md) | [Korean](Normal-ko.md)

# 正規化を含む有限添字の枝と階数保存

[階数の証明方針](../../../rank.md) | [前の区間](Levels-ja.md) | [実行例](NormalExamples.lean)

ここでは w を最小の無限順序数、W_a を psi_a(0) と書く。
P = (000)(111) とし、V(x) = psi_0(W_w + psi_1(x)) とおく。

## 逆写像を使える区間

| 上端 | 対応する行列 | 逆写像 |
|---|---|---|
| V(W_3 + W_1) | P (110)(220)(330)(210) | [After.segment](AfterCut.lean) |
| V(W_w) | P (110)(221) | [Ridge.segment](RidgeCut.lean) |

両端を含む 0 からの区間について、標準行列への全単射、階数保存、共終性と SRO からの探索の正しさを Lean で証明した。
ytosk の Val と googology-lean の bmsAllL 2 を使っている。
全域の降下性や共終性は仮定していない。1回の展開の保存と可換性には [反例](../README-ja.md) がある。

[RidgeCut.lean](RidgeCut.lean) で使える主な定理をまとめる。

| 定理 | 内容 |
|---|---|
| Ridge.run_iff | 逆写像が行列を返す条件を標準性、上端との辞書式比較、Val で特徴づける |
| Ridge.rank_val | 変換先の bmsAllL 2 の階数は変換元の Term.val に等しい |
| Ridge.run_iff_rank | 項か行列の少なくとも一方が区間内なら階数の一致で判定できる |
| Ridge.search_iff | 区間内の項に対する燃料つき探索の成功と区間の逆写像の結果が同値 |
| Ridge.run_stairs | V(W_(n+2)) は P の後に (110) から長さ n+2 の階段を付けた行列に戻る |
| Ridge.run_child | V(psi_(k+2) を 0 に n+1 回適用した項) は長さ k+3 の階段の第 n+1 展開に戻る |

## 正規化を追う理由

例えば P (110)(220)(330) の内部では、psi_1(psi_2(W_3)) をそのまま使えない。
ytosk の sf によって psi_1(W_3) に変わる。階段の長さだけをパラメータにして値を計算しても、
その下の任意の枝でこの処理が正しいことはまだ分からない。

[NormalFrame.lean](NormalFrame.lean) の Run は各節点で二つの値を持つ。
x は正規化済みの子の寄与を並べた和、b は親の添字 a を使って spArg a 0 x を計算した結果である。
Run.read と [RecordSum.lean](RecordSum.lean) により、同じ部分木を大きな行列の中で
読んだときも子の寄与が x の各項に一致する。Frame は右端の子を付ける前後の順序と正規形の条件を持つ。
[NormalFocus.lean](NormalFocus.lean) では、標準行列の親の条件を使い、右端の節点でどの展開が起こるかを分類した。

## 証明の流れ

1. 末尾が正の有限添字を持つ列のとき、行1の親までさかのぼる。
   [NormalBranch.lean](NormalBranch.lean) の Branch.drop で最後の列を落として得た値を基本列の初項と比較する。
   [NormalCopies.lean](NormalCopies.lean) ではそれを出発点にして同じ枝をずらしながら複製する。
   [NormalSpan.lean](NormalSpan.lean) は複製の始点が BM4 の親と一致することを示す。
2. 正規化で中間の節点が消える場合、基本列の添字が一つずれることがある。
   [NormalDiagonal.lean](NormalDiagonal.lean) と [NormalActive.lean](NormalActive.lean) でそのずれを追い、
   [NormalRoot.lean](NormalRoot.lean) で n+2 コピーの評価値が元の値より小さく基本列の第 n 項以上と示した。
3. 行列の先頭から複製する場合は、直前の展開で得られた可算な行列を次のコピーに使う。
   [NormalZero.lean](NormalZero.lean) と [NormalCap.lean](NormalCap.lean) がこの場合を扱う。
4. 末尾が可算な部分木のとき、極限なら [NormalLimit.lean](NormalLimit.lean) で部分木の基本列から近似する。
   後続なら [NormalRepeat.lean](NormalRepeat.lean) で親ごと複製する。
   [NormalSequence.lean](NormalSequence.lean) は、これらの共終な列から展開先全体での結論を得る。
5. [NormalResolve.lean](NormalResolve.lean) の resolve は BM4 の展開関係で整礎帰納法を行う。
   exhaust は小さい標準行列がこの表現で尽くされることを、原子的な行列について示す。
   [NormalRidge.lean](NormalRidge.lean) の Ridge.tree と Ridge.range は、任意の長さの階段を使って上端とその下の区間を処理する。

## 全域との差

[RidgeGaps.lean](RidgeGaps.lean) の complete_above_ridge は全域の主張を次の二つの証明に帰着する。
ここで P は Gaps.High を満たす一般の接頭辞である。

- P (110)(221) の後にさらに列が続く場合。
- [pack](Branches-ja.md) の直後が (111)、(200)、(210) のいずれかである場合。

これらの枝でも全ての標準行列の階数保存が証明できた、という意味ではない。
