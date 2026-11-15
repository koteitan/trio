[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-carry

`M[n]` での、運ぶ 8 欄と根の順序（`carry`、`StepT1Carry`）

Status: 🚨 未証明

## Lemma

型 `t = 1` で `P_0(x) ≠ r` の段で、`n ≥ 2`、`B` を `ζ_{n-2}` での悪い呼び出しの集合、`ρP` を `M[n-1]` の評価で `Good3` と `Inv3V3` をみたすもの、`σ` を `N = M[n]` の評価で `Good3` をみたし、`B` の閉包の外のすべての呼び出しで貼り合わせ（`ζ_{n-2}` での `glueZ`）に一致するものとする。このとき `σ` は `N` で `CarryV3` の 8 欄（`vs`: `VSmallF`、`fc`: `FrameClosed`、`fo`: `FrameOT`、`kd`: `BumpKidsDec`、`td`: `BumpTermDec`、`ph`: `PH3cG`、`fc3`: `FC3`、`vra`: `VSmallRAll`）と `RootP N σ`（根の `o` が左から右へ増えない）をみたす。

Lean: `QnResV3` の欄 `carry`、`StepT1Carry`、`stepT1B_of_carry`（`V3AT1QnInn.lean`）; `CarryV3`、`inv3V3_of_parts`（`WfExQ2.lean`）; `RootP`（`V3RootPN.lean`）; `WfQnA8.StepT1B`

## Tree

子はない。この補題は葉である。

## Points

- 欄 `step`（`StepT1B PnV3`、`N` での `Inv3V3` の 23 欄すべて）を置き換えたもの。残りの 14 欄は `stepT1B_of_carry` で片づく（親の README）。`q = r` で `expStepQ_V3` がしている分け方と同じである。
- 実測（86 集合の監査。すべての `M[n]` の真の評価で。`n = 2, 3`、源 4,384,740 個）: `vs` 304,387,097、`fc` 119,125,990、`fo` 304,387,097、`kd` 65,064,395、`td` 168,381,707、`ph` 12,812,342、`fc3` 48,593,327、`vra` 227,180,790、`rootP` 8,769,480 件、失敗 0。
- 悪い呼び出しのない行列（`graftQ1`〜`graftQ3` 以外のすべての集合）で中身があるのは、束のうちこの欄だけである。
- 悪い呼び出しがない場合（このとき `σ` はすべての列で `glueZ`）の材料。`glueZ` 用の古い生産者は `M` の不変条件の欄を 1 つずつ取り、それらはどれも `Inv3V3` の欄である: `expStep_frameClosed_t1S`、`expStep_frameOT_t1`、`expStep_bumpDec_t1`、`expStep_rootP_t1`、`G.expStep_ph3c_t1S`、`G.expStep_fc3_t1S`（古い不変条件用に `expStep_core_inv3V2`（`V3ExpInv2.lean`）で組み立ててある）、そして `expStep_frameMapT1` と `vsmallRAll_of_mapT1`（`V3T1VSRAll.lean`）。`VSmallF` にはそこで残りがあった（`expStep_vsmallFS`、`V3ExpT1A.lean`）。これらは `ExpStepT1At`（`V3Good3N.lean`）の形で述べてあり、その仮定には `o_{M[n-1]}(r) = ζ_{n-2}`、`D` の上の上界 `fsD(o(c), ζ) ≤ o(c)`、穴のデータ `HoleData` が入る。`StepT1Carry` は（`StepT1B` と同じく）これらを与えない。道（試していない）: これらを標準の評価について別に証明し（`M[n-1]` の評価は `cons_unique` で一意; `o_{M[n]}(r) = ζ_{n-1}` は `r` での貼り合わせとの一致（`r` は `hrB_of` により閉包の外）と `fsD_here` から出る）、古い生産者を当てる。
- 悪い呼び出しがある場合、閉包の上の値は貼り合わせではない。それらについての事実はエンジン（`ResT1B`）から来るが、エンジンは段の仮定ではない。この場合の道は分かっていない。
- `q = r` では同じ 8 欄が `DQ` の貼り合わせについて証明されている（`WfExQ4`〜`WfExQ11`、`expStepQ_V3f`）。`vs` には残り `VSFResQ` がある。
