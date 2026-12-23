# Ytosk の逆写像の Lean 証明

[変換ツール](../README.md) | [証明](Inverse.lean) | [Ytosk の評価関係](../../Ytosk/lean/Ytosk/Val.lean) | [7項目の定義](https://github.com/koteitan/googology-lean/blob/main/Googology/Goals/Basic.lean)

`Ytosk.Inverse` では、`googology-lean` の可算標準項 `a : exbOT.State` と標準行列 `M` の対応を
`Val M (readTerm a.1)` で定義する。和と任意の添字を含む。端点 SRO では `Val` が成り立たないため、対象は SRO 未満とする。

## 7項目

`goals` と `goalsAll` は両方とも `TransGoals` 型で、引数に次の2つの命題の証明を取る。**この2命題の一般証明は未完**。

- [Desc3](../../Ytosk/lean/Ytosk/V3Top.lean) は、SRO 未満の空でない標準行列の値が標準項で、展開すると真に下がるという命題。
- [EvalCof](../../Ytosk/lean/Ytosk/V3Surj.lean) は、その値より小さい標準項 t に対し、ある展開の値が t 以上になるという命題。

| 項目 | `goals` での行き先は SRO 未満の標準行列 | `goalsAll` での行き先は全3行行列 |
|---|---|---|
| 定義 | 有限回の探索 `search` を実装。全域性は EvalCof から従う | 同じ結果を `bmsAllL 2` に埋め込む |
| 1回の展開の保存 | 反例あり | 同じ反例 |
| 展開との可換性 | 反例あり | 同じ反例 |
| 単射性 | 探索成功時は無条件 | 同左 |
| 全射性 | 2命題から従う | SRO 自身に原像がない |
| 共終性 | 2命題から従う | 同左 |
| 階数保存 | 2命題から従う | 同左 |

`rank_inverse_iff` は、標準行列への階数を保つ全単射が評価関係の逆写像として存在することと、2命題の組が同値だと示す。
`IsInverse.reach` では、同じ条件の下で、有限回の展開で到達できるかどうかが両方向で一致する。
`raw_image` は全3行行列のうちどれが像に入るかを特定する。

## 仮定なしに示せたこと

- `read_lt` と `read_ot` で両プロジェクトの項の順序と標準性が一致する。
- `bm4_wf` と `bm4_rank` で標準行列の展開は整礎で、階数は `googology-lean` の行列の階数に等しい。
  BM4 のコピー数 n+1 は `bmsAllL 2` の添字 n に相当する。コピー数 0 で得る接頭辞へは末尾の削除を繰り返せば届く。
- `Witness` で全ての自然数、w と `psi_0(W_w)` の評価と階数が一致する。
- `psi_0(W_w)[0] = w` に対応する下の2行列は BM4 で最短2手かかる。
  `Witness.source`、`high_val`、`low_val`、`no_step`、`two_steps` でこの事実を示す。
  したがって、評価関係の両方向の逆写像なら必ず1手の保存に失敗する。

```text
(0,0,0)(1,1,1)   psi_0(W_w)
     ↓ コピー数 2
(0,0,0)(1,1,0)   e0
     ↓ コピー数 2
(0,0,0)(1,0,0)   w
```

## 計算と検証

`search a k` は探索の深さと調べるコピー数を k で制限する。各段で目標以上になる最初の展開へ進む。
`none` は今回の予算内で見つからなかったことを表す。
`search_sound`、`search_injective`、`searchFrom_mono` は成功時の正しさ、単射性、予算を増やしても同じ結果になることを示す。
`search_total` は EvalCof だけで全入力について成功する有限の予算が存在することを示す。

Python は展開の接頭辞も使う。個々の出力を Lean で確認するには、[証明生成器](../certificate.py) を使う。
生成された項と行列に対し、Lean が標準性と評価値を検証する。
`evaluate_val` によって列数の2倍の反復で評価でき、`checkTrace_iff` によって正しい対応には必ず検査を通る手順がある。
Python の探索自体の全入力に対する停止性と、入力文字列の構文解析はこの検査の対象外。

手元では `trio` の隣に `googology-lean-main` がある。Lean は両方とも v4.30.0。
以下は `trio` のルートで実行する。

```sh
env --chdir=ebp2bms/lean nice -n 5 leanman build
python3 -m ebp2bms.certificate 'psi(W_w)' > /tmp/YtoskExample.lean
LEANMAN_TIMEOUT=900 leanman check --backend lean -C "$PWD/ebp2bms/lean" /tmp/YtoskExample.lean
```

大きな式の検査は Lean の計算量の上限に達することがある。生成器の出力だけでは証明の成功は判定できない。検査の終了コード 0 を確認する。
