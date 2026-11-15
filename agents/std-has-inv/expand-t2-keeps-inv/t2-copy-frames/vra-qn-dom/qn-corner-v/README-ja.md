[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-corner-v

`r` の道の段、`Lc ≠ []`: `s′` の成分のうち `B + g′` の形のもの（`QNCornerV2`）

状態: 🚨 未証明

## 補題

qn の場合（`CL M r = Lc ++ [q]`、`q ≠ r`。`V = v(r)`、`B = t2B V ρ Lc`、`s′ = qnS M ρ r L q`）。`B ≠ 0` で、`B` の加数の段がすべて `v(q)` より上とする。`u` を `r` の道の段（`PathLvAll M ρ r u`）で `¬ V < u` となるものとする。`g′ ≠ 0`、`g′ < Ω_{v(q)}` で、`B + g′` が `s′` の `u` での成分であるとき:

`B + g′ ≤ Ω_{s′}`、または `V` の `u` での成分 `d` で `B + g′ ≤ d`。

Lean: `QNCornerV2`, `QNNoCorner`, `QNNoCorner.toV`, `qnCornerV_of2` (`V3AQNCorner.lean`); `QNCornerV` (`V3AQNPath.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- `T2VRAQNDom` の残りである: `r` の段での `s′` の成分で、この形でないものは、上界を満たすことが証明されている（親を見よ）。
- 測定: expPt2 に該当なし（`../../../t2-seed-frames/qn-dom-f/qn4_expPt2.log`: `Lc ≠ []` の枠 4,068 個で `QNCornerV` の該当 0 件）。ほかの集合は `../../../t2-seed-frames/qn-dom-f/qn5_*.log`。該当が 0 件なので、主張の上界そのものは集合では試されていない。測ったのは、より強い主張 `QNNoCorner`（`r` の道の段には `B + g′` の形の `s′` の成分がない）である。
- 標準形に該当があるなら、上界は「`V < v(q)` なのに、`V` が `u` で `B + g′ > Ω_{v(q)}` 以上の成分を持つ」ことを言う。だから `T2VRAQNDom` そのものが、ちょうどそういう該当のところで危ない。道の段に成分 `B + g′` を持つ標準形があれば目標の試験になるが、集合にはない。
- `B + g′ ≤ Ω_{s′}` は成り立ちえない（`B ≥ Ω_{v(q)} > Ω_{s′}`）。主張が目標から出るように残してある。
- 証明済みの部分（`V3AQNCorner.lean`）: 段 `V` にはこの形の成分がない（`qn_no_corner_V`、`M` の枠 `(r, Lc, q)` の `VSmallF` から）。`B` の加数が段 `v(q)` にあることはない。あれば `B + g′` の大きさが `ω^S` を超える（`qn_corner_levels`）。
- 項だけならこの形はありうる: `ψ_0(Ω_{Ω_1} + Ω_w)`、`w = ψ_0(Ω_{Ω_1} + Ω_3)` は標準形で、段 `0` に成分 `Ω_{Ω_1} + Ω_3` を持つ。だから証明には行列が要る。
- 該当があるとすれば何か、接ぎ木での探索: `../../../t2-seed-frames/qn-dom-f/qn-corner-f` を見よ。
