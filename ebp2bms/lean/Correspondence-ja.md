[← Back](../README.md) | [Chinese (Simplified)](Correspondence-zh-Hans.md) | [Chinese (Traditional)](Correspondence-zh-Hant.md) | [English](Correspondence.md) | [Japanese](Correspondence-ja.md) | [Korean](Correspondence-ko.md)

# ytosk の評価と標準トリオ数列の全域対応

[Correspondence.lean](Inverse/Correspondence.lean) に、両方向の変換とその証明をまとめた。
[従来の説明](README-ja.md) で仮定していた `Desc3` と `EvalCof` は、それぞれ
`Correspondence.descent` と `Correspondence.evalCof` で証明した。

## 何と何が対応するか

- 項は googology-lean の `Term.exbOT.State`。$`\Omega_1`$ 未満の標準項すべてで、$`0`$ を含む。
- 行列は [trio.State](Inverse.lean#L146)。ytosk の `Std` を満たし、端点 `SRO` を除いた標準3行行列すべてで、空行列を含む。

`toTrio a` は項 $`a`$ に対応する行列を返す。対応を定めるのは ytosk の評価関係 `Val` である。
逆向きの `toPsi M` は行列 $`M`$ を評価して、項の構文を googology-lean 側に移す。

```lean
toTrio a = M ↔ Ytosk.Val M.1 (readTerm a.1)
```

この同値が `graph` であり、`equivalence` は両者の全単射を与える。
`toAll` で全3行行列の系に埋め込んだ場合にも、像は上記の標準行列に限られる。これが `image` の主張である。

## Lean で使う

[ビルド方法](../README-ja.md#ビルド方法)に従って依存先を配置し、リポジトリのルートから次を実行する。

```sh
cd ebp2bms/lean
lake build Inverse.Correspondence
```

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check equivalence
#check matrix_rank
#print axioms rank
#print axioms cofinal
```

最初の3例は $`3,\omega,\psi_0(\Omega_\omega)`$ で、順に次の行列が得られる。最後の照合は `true` になる。

```text
(000)(000)(000)
(000)(100)
(000)(111)
```

`toTrio` は [search](Inverse.lean#L942) の探索上限を1から順に増やす。
ある有限の上限で必ず成功し、失敗するたびに成功までの最小の残り回数が減る。
この量は停止性の証明にだけ用いる。大きな項では計算時間が長くなる。
[Python 版](../inverse.py) は接頭辞も使う別の実装で、この停止性証明は Lean 版に対するもの。

## 証明した性質

| 性質 | 項から行列 | 行列から項 |
|---|---|---|
| 往復で元に戻る | `toPsi_toTrio` | `toTrio_toPsi` |
| 項の順序と行列の辞書順が一致 | `order` | `order` と往復 |
| 1回以上の有限回の展開で届く関係が一致 | `reach` | `reverse_reach` |
| 共終性 | `cofinal` | `reverse_cofinal` |
| 階数と項の順序数値が一致 | `rank_eq_val` | `matrix_rank` |
| 1回の展開の保存に対する反例 | `not_one_step` | `reverse_not_one_step` |
| googology-lean の `TransGoals` | `standardGoals` | `reverseGoals` |

項 $`a`$ の像から1回展開して $`N`$ が得られたとする。`cofinal` は、$`a`$ の1回の展開先 $`b`$ を選んで、
その像から0回以上の展開で $`N`$ に届くことを保証する。[階数の説明](../../rank.md) も参照。

1手の保存には両方向で反例がある。$`\psi_0(\Omega_\omega)[0]=\omega`$ に対し、対応する行列間では最短2手かかる。
逆向きには、$`(000)(111)`$ をコピー数0で展開すると空行列になるが、$`\psi_0(\Omega_\omega)`$ の1回の展開先に $`0`$ はない。
このため、添字の付け替えによる展開との可換性も両方向で成立しない。

## 証明の最後の帰納法

[Forest.Complete](Inverse/Forest.lean#L459) は、評価関係を逆にたどる全射が存在し、すべての項で階数が一致するという命題。
[最後の比較への帰着](Inverse/VaultReturnLayerConflict.lean) と
[layered_descent](Inverse/VaultReturnLayerDescent.lean) からこれを得る。

1. 反例を仮定し、[最初に列が異なる位置を含む枝](Inverse/VaultReturnLayerEdge.lean) に絞る。
2. [比較を開始](Inverse/VaultReturnLayerStart.lean) し、条件を満たす最後の節点を取る。
3. そこで左側の子の値の列が辞書順で大きいことを [Core.win](Inverse/VaultReturnLayerBump.lean) で示す。
   逆の場合は [出力](Inverse/VaultReturnLayerPair.lean) または [添字](Inverse/VaultReturnLayerWeight.lean) の変化を追うと、さらに先の節点が得られてしまう。
4. その節点を起点として、[すべての短い接頭辞で比較条件を再構成](Inverse/VaultReturnLayerInner.lean) する。
   これで同じ反例がより小さい評価呼出しの階数で得られ、帰納法の仮定に矛盾する。

ここで減るのは行列内部の評価呼出しに付けた自然数の階数である。
`matrix_rank` の左辺は、行列全体の展開関係から定まる順序数の階数である。

[rank_inverse_iff](Inverse.lean#L779) の順方向を使うと、`Complete` から下降性と共終性が従う。
公開定理の `#print axioms` で確認した依存公理は `propext`、`Classical.choice`、`Quot.sound` の3つ。
