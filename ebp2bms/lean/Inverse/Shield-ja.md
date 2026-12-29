[← Back](../README.md) | [Chinese (Simplified)](Shield-zh-Hans.md) | [Chinese (Traditional)](Shield-zh-Hant.md) | [English](Shield.md) | [Japanese](Shield-ja.md) | [Korean](Shield-ko.md)

# 元の exbToTrio を含む区間での上界

[添字 omega+1 の区間分割](OmegaPartition-ja.md) | [添字ごとの変換](Index-ja.md) | [全域の証明との関係](Width-ja.md) | [区間の定理](IndexLocalize.lean)

w は omega、W_x = psi_x(0)、A(x) = psi_0(W_x) とする。googology-lean の元の変換は、0 < x < epsilon_0 で A(x) を標準行列に変換する。ここではその出力と、出力から何回でも展開して得られる**全ての行列**を調べる。

## 行列で区間を判定する

行列の第 1 成分が定める親子関係を使う。親と子の第 3 成分が両方 1 なら、その子に印をつける。印のある列の子孫にもすべて印をつける。

- 印のある列の子は必ず第 2 成分が 0 である。この条件を Pure と呼ぶ。
- さらに、印のある列から下へ親子の辺をたどれる回数が最大でも n 回である。この条件を Layer n と呼ぶ。

標準行列に対し、次の三つの列はそれぞれ同値である。行列の大小は辞書順で比較する。M 自身も展開 0 回の結果に数える。

| 行列の条件 | M の範囲 | M から何回でも展開した行列の ytosk 値 |
|---|---|---|
| Pure | M < 000 111 211 300 410 | 全て A(epsilon_0) 未満 |
| Layer n | M < 000 111 211 300 400 ... (3+n,0,0) | 全て A(u(n+3)) 未満 |

u(0) = 0、u(k+1) = w^u(k)。n = 0 の行列側の上端は 000 111 211 300 である。上端自身の値は右欄の上端に等しい。

- [pure_iff と all_original](IndexShield.lean) は Pure を特徴づけ、元の写像の全出力から展開しても Pure が保たれることを示す。
- [subscript と interval_iff](IndexSubscripts.lean) は各列の添字 v が標準項で epsilon_0 未満であることと、評価値の上界を示す。印のある列の子以下は第 2 成分が全て 0 なので、のりしろを通して v に入る項は 0、和、w 冪だけでできている。
- [layer_iff と original_line](IndexLevels.lean) は Layer n を特徴づける。その上端は、元の exbToTrio が A(u(n+3)) に対して返す行列に等しい。
- [below_index と separates](IndexLevelsRank.lean) は Layer n なら各列の v が u(n+3) 未満であること、評価値が表の範囲に収まることを示す。

これらは無条件の上界である。値が右欄の全ての標準項をちょうど一度ずつ取ることはまだ証明していない。

## 階数保存にどう使うか

[Width の残りの命題](Width-ja.md) で、入力項 a を A(epsilon_0) 未満に、行列 M を Pure に制限する。この制限内だけで命題を証明すれば、[ranks](IndexLocalize.lean) により元の全ての正の添字で TrioRankAt が従う。

この制限を可能にするのは [candidate_iff](IndexInitial.lean) である。M 未満の行列で証明が済んでいるとき、M と同じ階数の項 a が A(epsilon_0) 未満であることと、M が Pure であることは同値になる。特に、M が Pure ならば上の表の 2 行目で M を含む有限の n が取れる。M の全展開先で階数を評価値に置き換え、M の階数が A(u(n+3)) 以下であることが分かる。

[closure](IndexLocalize.lean) が同値と示す対象は、この区間全体での評価、降下性、共終性をまとめた Earlier top である。元の写像の出力点だけでの階数保存には十分条件を与える。x = 0 の元の出力は空行列なので、従来通り [拡張写像](Index-ja.md) では補正する。
