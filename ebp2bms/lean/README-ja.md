[← Back](../README.md) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 翻訳写像の Lean コード

[翻訳写像](../README-ja.md) ・ [数学的な証明](../README-ja.md#主定理) ・ [証明の構成と計算例](Correspondence-ja.md) ・ [Python 版](../python/README-ja.md)

入口は [Inverse/Correspondence.lean](Inverse/Correspondence.lean)。名前空間は `Ytosk.Inverse.Correspondence` である。
可算標準項から標準トリオ数列へは `toTrio`、逆方向には `toPsi` を使う。

```lean
import Inverse.Correspondence
open Ytosk.Inverse Ytosk.Inverse.Correspondence

#eval (toTrio (Witness.num 3)).1
#eval (toTrio Witness.low).1
#eval (toTrio Witness.high).1
#eval (toPsi Witness.highM).1 == Witness.high.1

#check graph
#check equivalence
#check matrix_rank
#print axioms Ytosk.Inverse.Correspondence.complete
#print axioms rank_eq_val
```

順に $`3`$、$`\omega`$、$`\psi_0(\Omega_\omega)`$ の像を計算し、最後に逆方向を照合する。

```text
(000)(000)(000)
(000)(100)
(000)(111)
true
```

## ファイルの読み方

| ファイル | 役割 |
|---|---|
| [Inverse/Correspondence.lean](Inverse/Correspondence.lean#L14) | 利用者向けの変換関数と、追加の仮定を取らない主定理 |
| [Inverse.lean](Inverse.lean#L35) | 項の表現の相互変換、展開系、評価、探索、個別の検査 |
| [Ytosk/Val.lean](../../Ytosk/lean/Ytosk/Val.lean#L37) | 列の評価式と依存関係をまとめた `Ytosk.Val` |
| [Ytosk/Term.lean](../../Ytosk/lean/Ytosk/Term.lean) ・ [OT.lean](../../Ytosk/lean/Ytosk/OT.lean) | 項の演算、標準化、標準形の判定 |
| [Ytosk/BMS.lean](../../Ytosk/lean/Ytosk/BMS.lean#L24) ・ [Eval.lean](../../Ytosk/lean/Ytosk/Eval.lean#L45) | 行列の展開と親の計算 |
| [Inverse/Forest.lean](Inverse/Forest.lean#L459) | 全域で必要な結論を `Forest.Complete` にまとめる |
| [Inverse/VaultReturnLayerDescent.lean](Inverse/VaultReturnLayerDescent.lean#L14) | 最後の帰納法と `full_correspondence` |

[従来の入口](Inverse.lean#L610)の `goals` と `goalsAll` は、`Desc3` と `EvalCof` を引数に取る。
現在は [descent と evalCof](Inverse/Correspondence.lean#L17-L18) が両方を証明している。
具体的には `full_correspondence` に [rank_inverse_iff](Inverse.lean#L779) の順方向を適用する。
端点を含む停止性への帰着は [terminates_of_desc3](../../Ytosk/lean/Ytosk/V3Top.lean#L611) で確認できる。

## 主定理

| 数学的な説明 | 対応する宣言 |
|---|---|
| [評価の下降性と共終性](../proof/ja/complete.md) | [descent, evalCof](Inverse/Correspondence.lean#L17) |
| [探索の停止性と正しさ](../proof/ja/graph.md) | [run, toTrio, graph](Inverse/Correspondence.lean#L35) |
| [全単射](../proof/ja/equivalence.md) | [bijective, toPsi, toPsi_toTrio, toTrio_toPsi, equivalence](Inverse/Correspondence.lean#L57) |
| [像](../proof/ja/image.md) | [image](Inverse/Correspondence.lean#L182) |
| [順序](../proof/ja/order.md) | [order](Inverse/Correspondence.lean#L85) |
| [到達関係](../proof/ja/reach.md) | [reach, reverse_reach](Inverse/Correspondence.lean#L81) |
| [双方向の共終性](../proof/ja/cofinal.md) | [cofinal, reverse_cofinal](Inverse/Correspondence.lean#L101) |
| [階数](../proof/ja/rank.md) | [rank, rank_eq_val, matrix_rank](Inverse/Correspondence.lean#L115) |
| [一手の反例](../proof/ja/not_one_step.md) | [not_one_step, reverse_not_one_step](Inverse/Correspondence.lean#L127) |

## googology-lean の7項目

[TransGoals](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/Basic.lean) の結果は
[standardGoals](Inverse/Correspondence.lean#L150)、[reverseGoals](Inverse/Correspondence.lean#L156)、[allGoals](Inverse/Correspondence.lean#L187) にまとまっている。

| 項目 | 可算標準項から標準行列 | 標準行列から可算標準項 | 可算標準項から三行行列全体 |
|---|---|---|---|
| 写像 | `toTrio` | `toPsi` | `toAll` |
| 一回の展開の保存 | 反例あり | 反例あり | 反例あり |
| 展開との可換性 | 反例あり | 反例あり | 反例あり |
| 単射性 | 証明済み | 証明済み | 証明済み |
| 全射性 | 証明済み | 証明済み | 端点に原像がない |
| 共終性 | 証明済み | 証明済み | 証明済み |
| 階数保存 | 証明済み | 証明済み | 証明済み |

## 他の形式化との接続

- [read_lt と read_ot](Inverse.lean#L51) は `googology-lean` と `Ytosk` の項の順序と標準性を照合する。
- [bm4_wf と bm4_rank](Inverse.lean#L227) は `googology-lean` の行列の整礎性と階数を利用する。
  コピー数 $`n+1`$ は `bmsAllL 2` の添字 $`n`$ に対応する。コピー数 $`0`$ で得る接頭辞には末尾の削除を繰り返して到達できる。
- [Witness](Inverse.lean#L386) は反例の二つの行列を、[自然数の例](Inverse.lean#L684)は零列を並べた行列を扱う。
- [search](Inverse.lean#L931) は上限付きの探索である。成功時の正しさは `search_sound`、単射性は `search_injective`、上限を増やしても成功が保たれることは `searchFrom_mono`、成功する上限の存在は `search_total` で確認できる。

## ビルドと個別の変換結果の検査

[ビルド方法](../README-ja.md#ビルド方法)に従って主定理をビルドする。
個別の変換結果を検査するには、`trio/` で[証明生成器](../python/certificate.py)を実行し、生成したファイルを Lean で検査する。

```sh
python3 -m ebp2bms.python.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
cd ebp2bms/lean
lake env lean /tmp/YtoskExample.lean
```

[evaluate_val](Inverse.lean#L882) は列数の $`2`$ 倍の反復で評価できることを保証する。
[checkTrace_iff](Inverse.lean#L901) は正しい対応には検査を通る展開手順が存在することも示す。
検査対象は個々の展開手順、標準性、評価値である。Python の探索全体の停止性や文字列解析は含まれない。
大きな式では計算量の上限に達することがあるので、検査の終了コードが `0` であることを確認する。
