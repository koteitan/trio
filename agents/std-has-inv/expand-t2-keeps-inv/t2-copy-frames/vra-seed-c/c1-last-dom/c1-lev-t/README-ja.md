[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lev-t

C1 の場合: `M[n]` での `r` の道の段 `u ≤ V` は、`M.take x` での `r` の段（`C1LevT`）

状態: 🚨 未証明

## 補題

C1 の場合、`n ≥ 2`、`σ` は `Good3` を持つ `N = M[n]` の値、`τ` は `T = M.take x` の値。`N` での `r` の道の段 `u` で `u ≤ V = v_M(r)` のものは、すべて `T` での `r` の段（`LevAt T τ r u`）。（自分の段 `v_N(r) = V = v_T(r)` には何も要らない。）

Lean: `C1LevT`、`t2VRASeedCLast_of_lit`、`hSC_of_lit`（`V3ACpFSeedCLit.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測定（`../probe_c1.py`、欄 `levNT`）: 79 集合の標本で 6,210 件、エージェント QN の接いだ行列で 2,186 件、その第 2 世代で 196 件（`../c1_small_cap1500.log`、`../c1_graft3.log`、`../c1_gen2.log`）、`tmp/claude/ext1x_t2.pkl` で 2,952 件、`tmp/claude/expP_t2_C.pkl` で 184,776 件（`agents/std-has-inv` の `t2leaves_ext1x_t2.log`、`t2leaves_expP_t2_C.log`）: 失敗 0。
- 易しい向きの逆: `T` での `r` の値は `M[n]` での値より下で、`r` より上の枠は、状態が渡される引数（`T` では `X₁`、`M[n]` では `σ^{n−1} X₁`）より下のとき書き換わる。`../probe_sw.py`（`../sw_small_cap1500.log`）で測った: `r` より上の道で、`B = 0` が 2,681 枠、`0 < B < X₁` が 1,054、`B ≥ σ² X₁` が 441、`X₁ ≤ B < σ² X₁` が 21。この 21 では段 `u ≤ V` は現れない。
- ただ 1 つの使う側 `t2VRASeedCLast_of_lit` が `T` での `r` の段 `u₀` を要るのは `x1_closed` を使うためだけで、`u₀` での `x1_closed` はすべての `u ≥ u₀` に移る（`comps_mono`）。`c1Lit_top`・`c1LitU_of` は `C1Lit` の段の前提を使わない。なので弱い形「`M[n]` での `r` の道の段 `u ≤ V` は、`T` での `r` のある段以上」で足りる。測定（`../probe_levtw.py`、`../levtw_ext1x_t2.log`、`../levtw_graft_family.log`）: `ext1x_t2` では `M[n]` での `r` の道の段 `u ≤ V` はまったく現れない（そして C1 のすべての行列で `0` は `T` での `r` の段）。接いだ族では 8,686 の道の段のすべてで強い形が成り立ち、`0` が `T` での `r` の段なのは C1 の行列 5,806 個のうち 2,553 個。なので弱い形は、測った範囲では得にならない。
- 証明は試していない。
