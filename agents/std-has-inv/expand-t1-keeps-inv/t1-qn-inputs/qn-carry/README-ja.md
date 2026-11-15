[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-carry

種の段に悪い呼び出しがあるとき: `M[n]` での、運ぶ 8 欄と根の順序（`carry`、`StepT1Carry`）

Status: 🚨 未証明

## Lemma

型 `t = 1` で `P_0(x) ≠ r` の段で、種の段 `ζ_0` での悪い呼び出しになる列があるとする。`n ≥ 2`、`B` を `ζ_{n-2}` での悪い呼び出しの集合、`ρP` を `M[n-1]` の評価で `Good3` と `Inv3V3` をみたすもの、`σ` を `N = M[n]` の評価で `Good3` をみたし、`B` の閉包の外のすべての呼び出しで貼り合わせ（`ζ_{n-2}` での `glueZ`）に一致するものとする。このとき `σ` は `N` で `CarryV3` の 8 欄（`vs`: `VSmallF`、`fc`: `FrameClosed`、`fo`: `FrameOT`、`kd`: `BumpKidsDec`、`td`: `BumpTermDec`、`ph`: `PH3cG`、`fc3`: `FC3`、`vra`: `VSmallRAll`）と `RootP N σ`（根の `o` が左から右へ増えない）をみたす。

Lean: `QnBadRes7`（`V3AT1QnVlt.lean`）と `QnBadRes`（`V3AT1QnKids.lean`）の欄 `carry`; `carry_clean`（`V3AT1QnCarry.lean`）; `StepT1Carry`、`stepT1B_of_carry`（`V3AT1QnInn.lean`）; `CarryV3`、`inv3V3_of_parts`（`WfExQ2.lean`）; `RootP`（`V3RootPN.lean`）; `WfQnA8.StepT1B`

## Tree

子はない。この補題は葉である。

## Points

- `StepT1Carry` は欄 `step`（`StepT1B PnV3`、`N` での `Inv3V3` の 23 欄すべて）を置き換えたもの。残りの 14 欄は `stepT1B_of_carry` で片づく（親の README）。`q = r` で `expStepQ_V3` がしている分け方と同じである。
- 種の段に悪い呼び出しがなければ `StepT1Carry` は証明済み（`carry_clean`、親の README）。残るのは、種の段に悪い呼び出しがある場合である。86 集合の中でそういう源は `graftQ1`、`graftQ2`、`graftQ3` にしか現れない。
- 実測（86 集合の監査。すべての `M[n]` の真の評価で。`n = 2, 3`、源 4,384,740 個、悪い呼び出しの有無を問わない）: `vs` 304,387,097、`fc` 119,125,990、`fo` 304,387,097、`kd` 65,064,395、`td` 168,381,707、`ph` 12,812,342、`fc3` 48,593,327、`vra` 227,180,790、`rootP` 8,769,480 件、失敗 0。
- 悪い呼び出しがあると、閉包の上の値は貼り合わせではない: 悪い呼び出し `i` での真の値は `v_N(i) = V_i + A[ζ]`（窓の項がもう吸収されない）で、変化は `o(i)`、`o(P_0(i))`、その祖先へ上っていく。これらの値についての事実は閉包の上のエンジン（`ResT1B`、`engine_t1B`: 値が `◁` で下がる）から来るが、エンジンは段の仮定ではない。この場合の道は分かっていない。
- 部分的な道（Lean には書いていない）: その段自身の集合 `B` が空である段 `n`（窓が狭くなるので、種の段に悪い呼び出しがあっても起こりうる）では、`qn_glue` と、`carry_clean` の生産者のうち `M[n-1]` の枠の写像を使わない 7 個（`fc`、`fo`、`kd`、`td`、`ph`、`fc3`、`rootP`）がそのまま使える。`vra` と `vs` には `M[n-1]` での `FrameMapT1` と穴の情報が要るが、そこでは評価が貼り合わせでない。
- `q = r` では同じ 8 欄が `DQ` の貼り合わせについて証明されている（`WfExQ4`〜`WfExQ11`、`expStepQ_V3f`）。`vs` には残り `VSFResQ` がある。
