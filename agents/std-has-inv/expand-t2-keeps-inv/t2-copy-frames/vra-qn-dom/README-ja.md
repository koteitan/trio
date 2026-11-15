[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-qn-dom

qn の場合: `r` の段での `s′ = v_N(q)` の成分（`T2VRAQNDom`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

qn の場合（`CL M r = Lc ++ [q]`、`q ≠ r`）。`V = v(r)`、`B = t2B V ρ Lc`、`s′ = qnS M ρ r L q` とする。`M` での `r` の段 `u`（`LevAt M ρ r u`）で `¬ V < u` となるものと、`s′` の段 `u` の成分 `g` について:

`g ≤ Ω_{s′}`、または `g ≤ B`、または `V` の段 `u` の成分 `d` で `g ≤ d`。

- `Lc = []` のときは、未証明の補題を使わずに証明されている: `t2VRAQNDom_nil`（`V3AQNPath.lean`）。
- `Lc ≠ []` のときは、下の子から証明されている: `t2VRAQNDom_of_corner2`、最上位の定理の仮定 `hQNd` の形では `hQNd_of_corner2`（`V3AQNCorner.lean`）。

Lean: `T2VRAQNDom` (`V3T2VRASeed.lean`), `LevAt` (`V3T2VRA.lean`); `qn_levels_lt`, `t2VRAQNDom_nil`, `t2VRAQNDom_of_corner`, `hQNd_of_corner` (`V3AQNPath.lean`); `qn_no_corner_V`, `qn_corner_levels`, `t2VRAQNDom_of_corner2`, `hQNd_of_corner2` (`V3AQNCorner.lean`); `VSmallRU`, `QNVqDom`, `t2VRAQNDom_of_vqDom`, `hQNd_of_vsmallRU` (`V3AQNUntrig.lean`)

## ツリー

- 🚨 [qn-corner-v](qn-corner-v/README-ja.md) — `r` の道の段、`Lc ≠ []`: `s′` の成分のうち `B + g′` の形のもの（`QNCornerV2`）

## ポイント

- 主張の欄と使う場所。欄は 1 つ。使う場所: `t2VRASeed_of`（`V3T2VRASeed.lean`）が、`N = M[n]` の枠 `(r, Lc, q)` の `VSmallRAll` に使う（`vra_lift` を通して）。`t2SeedQNDom_ofF`（`V3QNDomF.lean`）が、段 `u = V` を `T2SeedQNDom` の第 2 欄に使う。`N` では枠 `(r, Lc, q)` が書き換えるので、主張の全体が要る。
- 方法（詳しくは、Lean のファイルを共有する `../../t2-seed-frames/qn-dom-f`）: `v_M(q) = V + ω^(S+1)`、`o_M(r) = ψ_V(B + Ω_{v(q)})`。`r` のどの段 `u` も、`r` より上の列 `k` の `v(k)` で、`o(k) = ψ_u(B + Ω_{v(q)})`。`r` とその上の列は最後の数える子で、書き換える枠は高い引数をそのまま渡すからである。`o(k)` の標準形から、段 `u` での `v_M(q)` の成分はすべて `B + Ω_{v(q)}` より小さい（`qn_levels_lt`）。`s′ = V + ω^S` の成分は、`V` の成分か、`ω^S` の成分で、後者は `+1` の違いを除いて `v_M(q)` の成分である。`B + Ω_{v(q)}` より小さければ、`≤ B` か、`≤ Ω_{v(q)}` でそのとき `≤ Ω_{s′}`（大きさの比較: `ω^S` の成分の添字は `[s′, v(q))` に入らない）か、`B ≠ 0` で `B + g′` の形。
- `Lc = []` なら `B = 0` で、残りはない。
- `Lc ≠ []` なら `B + g′`（`g′ ≠ 0`、`g′ < Ω_{v(q)}`）の形の成分だけが残る。段 `V` にはない（`qn_no_corner_V`、`M` の `VSmallF` から）。あるところでは、`B` の加数の段はすべて `v(q)` より上（`qn_corner_levels`）。
- 測定: 子を見よ。100 MB 未満の 79 集合: `Lc = []` の枠 236,479 個（証明済み）、`Lc ≠ []` の枠 7,686 個。expPt2: 391,148 個と 4,068 個。
- もう 1 つの道（進めていない）: この主張は、`M` の枠 `(r, Lc, q)` での `VSmallRAll` の結論を、添字 `v_M(q)` について、引き金の前提なしで言ったものである（`M` では `o_M(q) = Ω_{v(q)}` なので枠が書き換えない）。`QNVqDom` がその主張で、`T2VRAQNDom` を出す（`t2VRAQNDom_of_vqDom`）。`VSmallRU` は同じ上界を、すべての枠で引き金の前提なしに言ったもの。`Inv3V3` がこれを持てば `hQNd` が出る（`hQNd_of_vsmallRU`）。`../../t2-seed-frames/qn-dom-f/qn7.py` で測った: 子を見よ。新しい欄を帰納法で運ぶかどうかは、ツリー全体で決めることである。
- 偽の形: `r` の段で、`s′` の成分のうち `V` の成分でないものについて、上界を `g ≤ Ω_{s′}` だけにしたもの（目標から `g ≤ B` を除いた形）。100 MB 未満の 79 集合で失敗 6 件（`../../t2-seed-frames/qn-dom-f/qn6_small_sets.log`、数え上げ `S1`）。最小の例（20 列）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,1,0)(2,1,1)(2,1,1)`。`r` は列 0、`q` は列 12、`V = 0`、`u = 0`、`s′ = ψ_0(Ω_{Ω_1} + 1)`、`g = Ω_{Ω_1} + 1`、`B = Ω_{Ω_{ψ_0(Ω_{Ω_1}+2)}}`。だから `g ≤ B` が要る。`Lc = []` ならこの形は成り立つ（成分 897,235 個で失敗 0。`t2VRAQNDom_nil` が証明しているのはこれである）。
- `../../t2-seed-frames/qn-dom-f` と合わせると `T2SeedQNDom` が出る。
