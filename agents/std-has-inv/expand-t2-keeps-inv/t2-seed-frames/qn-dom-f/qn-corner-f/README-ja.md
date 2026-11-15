[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-corner-f

`r` の道の段以上の切り口 `u`: `s′` の成分のうち `B + g′` の形のもの（`QNCornerF2`）

状態: 🚨 未証明

## 補題

qn の場合（記法は親と同じ: `V = v(r)`、`B = t2B V ρ Lc`、`s′ = qnS M ρ r L q`）。`B ≠ 0` で、`B` の加数の段がすべて `v(q)` より上とする。`u` を `¬ V < u` となる切り口で、`r` の道の段 `u_0`（`PathLvAll M ρ r u_0`、`u_0 ≤ u`）以上のものとする。`g′ ≠ 0`、`g′ < Ω_{v(q)}` で、`B + g′` が `s′` の `u` での成分であるとき:

`B + g′ ≤ Ω_{s′}`、または `B` の `u` での成分 `d` で `B + g′ ≤ d`、または `V` の `u` での成分 `d` で `B + g′ ≤ d`。

Lean: `QNCornerF2`, `QNNoCorner`, `QNNoCorner.toF`, `qnCornerF_of2` (`V3AQNCorner.lean`); `QNCornerF` (`V3AQNPath.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- `../../../t2-copy-frames/vra-qn-dom/qn-corner-v` と同じ問いで、道の段そのものではなく、道の段より上の切り口でのもの。切り口 `u` での成分 `B + g′` は、道の段 `u_0 ≤ u` でも成分である（`comps_mono`）。だから道の段に `B + g′` の形の成分がなければ（`QNNoCorner`）、両方が成り立つ（`QNNoCorner.toF`・`QNNoCorner.toV`・`qn_targets_of_noCorner`）。
- 測定: expPt2 に該当なし（`../qn4_expPt2.log`: `Lc ≠ []` の枠 4,068 個で `QNCornerF` の該当 0 件）。ほかの集合は `../qn5_*.log`。該当が 0 件なので、主張の上界そのものは集合では試されていない。測ったのは `QNNoCorner` である。
- `B + g′ ≤ Ω_{s′}` は成り立ちえない（`B ≥ Ω_{v(q)} > Ω_{s′}`）。主張が目標から出るように残してある。
- 証明済みの部分（`V3AQNCorner.lean`）: 段 `V` にはこの形の成分がない（`qn_no_corner_V`）ので、残りは本当の道の段だけ。`B` の加数が段 `v(q)` にあることはない（`qn_corner_levels`）。
- 該当があるとすれば: `ω^S` の中の部分項 `ψ_w(B + g′)`。たとえば、`q` の前の bump 子の下の列 `d` で、引数がちょうど `B` の加数で始まるもの。つまり `d` の最初の数える子が、`r` の前の数える子 `Lc` と同じ値を持つ。qn の配置の標準形にこれがありうるかは分かっていない。`r` と `q` より前の子の写しを、`q` の新しい bump 子の下に接いだ行列は、`q` が upgrade の行き先のときだけ標準形になる（そのとき `q` は数えられず、配置は qn でなく C）: `../graft_corner.py`、基 695 個、変種ごとに標準形の接ぎ木が約 300 個、qn の配置のものは 0 個。
