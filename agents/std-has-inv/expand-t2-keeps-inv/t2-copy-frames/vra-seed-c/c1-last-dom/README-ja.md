[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-last-dom

C1 の場合: `M` での `r` の段で、`s′ = qnS` の成分は押さえられる（`T2VRACDomT`）

状態: 🚨 未証明

## 補題

C1 の場合: `P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でなく、`upg M (x − 1) = none`。`V = v_M(r)`、`s′ = qnS = V + ω^(1 + x より前の q の子の bump の項)`、`τ` を `M.take x` の評価、`X₁ = t2X1 M r L τ = spArg(v_τ(r), 0, Σ o_τ(d))`（`d` は `M.take x` での `r` の数える子）とする。`M` での `r` の段 `u` で `u ≤ V` のものと、`s′` の段 `u` の成分 `g` について:

`g ≤ Ω_{s′}`、または `g ≤ X₁`、または `g` は `V` の段 `u` の成分以下である。

Lean: `T2VRACDomT`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `qnS`, `t2X1`, `seed_last_CV3` (`V3SeedVF.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- この主張には `n` も `M[n]` も現れない。`T2VRAQNDom`（qn の場合、[vra-qn-dom](../../vra-qn-dom/README-ja.md)）の C1 版である: `s′` と段は同じで、状態が `M` での `q` の前の状態でなく `M.take x` の `X₁` になる。
- 使う側: `t2VRASeedCLast_of_dom`。`M[n]` では `o_N(q) = ψ_{s′}(…)` で、`q` の前の状態は `X₁` である（`seed_last_CV3`）。だからこの主張は `q` の枠での `QVRAt` である。段 `u = V` だけの形が `T2SeedCDomR`（`V3CDomR.lean`）で、そこでは第 3 の選択肢は空である。
- `../probe_seedc.py`（欄 DomT）で、100 MB 未満の 79 集合の上限つきの標本（C1 の行列 1,317 個）を測った: `M` での `r` の段の成分 47,942 個で失敗 0。
- `M[n]` で引き金の立つ `q` の枠では、`M[n]` での `r` の段の `s′` の成分はどれも `q` の前の状態以下である（欄 BL）: 95,884 成分で失敗 0。つまり測った範囲では第 2 の選択肢だけで成り立つ。これはすべての成分についての主張ではない: 段 `0`（一般には `r` の段でない）では 113,128 成分のうち 32 個が状態より上にある（欄 B0）。
- `Ytosk/redesign.md` に書かれている C1 の構造（そこで Lean で証明済み。ここでは確かめ直していない）: `x = bump q`。`q` は `r` の最後の子で、`M` でも `M.take x` でも数えない（上げ先で、詰まっている）。`r` の最後の数える子 `c₀` から `q` までの兄弟は同じ列で、`q` より前のどの兄弟 `w` も `v(w) > qnS` である（`decP`・`c_hi_of_decP`・`decPColEq_holds`）。
- `c₀` の枠で、高い部分が 0 でない引き金が立つことはほとんどない（（枠, 段）の対 3,460 個のうち 6 個）。だから `c₀` の枠での `VSmallRAll` からはこの上界は出ない。
- 証明は試みていない。
