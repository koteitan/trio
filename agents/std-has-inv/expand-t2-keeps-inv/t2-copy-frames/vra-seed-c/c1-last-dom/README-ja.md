[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-last-dom

C1 の場合: `M` での `r` の段で、`s′ = qnS` の成分は押さえられる（`T2VRACDomT`）

状態: 🚨 未証明

## 補題

C1 の場合: `P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でなく、`upg M (x − 1) = none`。`V = v_M(r)`、`s′ = qnS = V + ω^(1 + x より前の q の子の bump の項)`、`τ` を `M.take x` の評価、`X₁ = t2X1 M r L τ = spArg(v_τ(r), 0, Σ o_τ(d))`（`d` は `M.take x` での `r` の数える子）とする。`M` での `r` の段 `u` で `u ≤ V` のものと、`s′` の段 `u` の成分 `g` について:

`g ≤ Ω_{s′}`、または `g ≤ X₁`、または `g` は `V` の段 `u` の成分以下である。

Lean: `T2VRACDomT`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `qnS`, `t2X1`, `seed_last_CV3` (`V3SeedVF.lean`)。第 2 の道: `C1Lit`, `C1LevT`, `x1_high`, `x1_closed`, `t2VRASeedCLast_of_lit`, `hSC_res_lit` (`V3ACpFSeedCLit.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- この主張には `n` も `M[n]` も現れない。`T2VRAQNDom`（qn の場合、[vra-qn-dom](../../vra-qn-dom/README-ja.md)）の C1 版である: `s′` と段は同じで、状態が `M` での `q` の前の状態でなく `M.take x` の `X₁` になる。
- 使う側: `t2VRASeedCLast_of_dom`。`M[n]` では `o_N(q) = ψ_{s′}(…)` で、`q` の前の状態は `X₁` である（`seed_last_CV3`）。だからこの主張は `q` の枠での `QVRAt` である。段 `u = V` だけの形が `T2SeedCDomR`（`V3CDomR.lean`）で、そこでは第 3 の選択肢は空である。
- `../probe_seedc.py`（欄 DomT）で、100 MB 未満の 79 集合の上限つきの標本（C1 の行列 1,317 個）を測った: `M` での `r` の段の成分 47,942 個で失敗 0。
- `M[n]` で引き金の立つ `q` の枠では、`M[n]` での `r` の段の `s′` の成分はどれも `q` の前の状態以下である（欄 BL）: 95,884 成分で失敗 0。つまり測った範囲では第 2 の選択肢だけで成り立つ。これはすべての成分についての主張ではない: 段 `0`（一般には `r` の段でない）では 113,128 成分のうち 32 個が状態より上にある（欄 B0）。
- `Ytosk/redesign.md` に書かれている C1 の構造（そこで Lean で証明済み。ここでは確かめ直していない）: `x = bump q`。`q` は `r` の最後の子で、`M` でも `M.take x` でも数えない（上げ先で、詰まっている）。`r` の最後の数える子 `c₀` から `q` までの兄弟は同じ列で、`q` より前のどの兄弟 `w` も `v(w) > qnS` である（`decP`・`c_hi_of_decP`・`decPColEq_holds`）。
- `c₀` の枠で、高い部分が 0 でない引き金が立つことはほとんどない（（枠, 段）の対 3,460 個のうち 6 個）。だから `c₀` の枠での `VSmallRAll` からはこの上界は出ない。
- 第 2 の道。1 段は証明済みである（`V3ACpFSeedCLit.lean`）。`T = M.take x` とする。
  - 証明済み（`x1_high`・`x1_closed`）: `X₁` の加数はどれも `Ω_{V+1}` 以上で（`decP` から）、`r` は `T` の最後の列の祖先である。だから `T` での `r` の段 `u` はどれも、`o_T(k) = ψ_u(X₁)` となる列 `k` の `v_T(k)` であり（エージェント QN の補題 `frame_up`・`path_arg`、`V3AQNPath.lean`。`Ytosk.ACpF` に写してある）、`o_T(k)` の標準形から、`X₁` の段 `u` の成分はどれも `X₁` より小さい。
  - すると `M[n]` での `q` の枠は 2 つの残りから出る（`t2VRASeedCLast_of_lit`・`hSC_res_lit`）: `C1Lit`（`T` での `r` の段 `u ≤ V` で、`s′` の成分は `V` か `X₁` の段 `u` の成分である。`M` と `T` だけの主張で、不等式はない）と `C1LevT`（`M[n]` での `r` の段 `u ≤ V` は `T` での `r` の段である）。この道では `T2VRACDomT` も `T2VRAPre` も使わない。
  - `probe_c1.py` で、100 MB 未満の 79 集合の上限つきの標本を測った（集合ごとに行列 1,500 個、C1 の行列 3,105 個。`c1_small_cap1500.log`）: `C1Lit` は 116,092 成分で失敗 0。`C1LevT` は 6,210 件（`n = 2, 3`）で失敗 0。`M` での `r` の段 `u ≤ V` は `T` での `r` の段である: 3,105 件で失敗 0。エージェント QN の接ぎ木の行列（C1 が 1,093 個。`c1_graft3.log`）: `C1Lit` は 18,320 成分で失敗 0、`C1LevT` は 2,186 件で失敗 0。
  - `C1LevT` は易しい向きの逆である: `T` での `r` の値は `M[n]` での値より小さく、`r` の上の枠が書き換わるのは、その状態 `B` が渡される引数（`T` では `X₁`、`M[n]` では `σ^{n−1} X₁`）より小さいときである。`probe_sw.py` で、`r` の道に沿った `r` の上の枠を測った（`sw_small_cap1500.log`。行列 3,105 個で 4,197 枠。道は、状態が `σ² X₁` より小さいあいだたどる）: `B = 0` が 2,681 枠、`0 < B < X₁` が 1,054、`B ≥ σ² X₁` が 441、`X₁ ≤ B < σ² X₁` が 21。この 21 では、状態は `M[3]` の引数より小さく、`T` の引数より小さくない。そこに段 `u ≤ V` は現れない（同じ標本で `C1LevT` は失敗 0）。
- `T2VRACDomT` にも `C1Lit`・`C1LevT` にも、これ以上は手をつけていない。
