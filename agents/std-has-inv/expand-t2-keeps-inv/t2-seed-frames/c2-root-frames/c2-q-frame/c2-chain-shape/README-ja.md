[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-shape

C2 の場合: `c₀` から `q − 1` への行 0 の道は、`M` でも `M[n]` でも、数える段と bump の段だけでできている（`C2ChainShape`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`N = M[n]`（`G2 M r L n`）、`CL_M(r) = pre ++ [c₀]`。このとき `c₀ ≠ q − 1` で、`c₀` から `q − 1` への鎖（`ChainPath M N (q − 1) c₀`）があり、その段は次のどちらか:
- 数える段 `a → b`: `b` は `M` でも `N` でも `a` の最後の数える子（`CountLink`）。
- bump の段 `a → c`: `a` の最後の子 `j` は `M` でも `N` でも bump の子で、`c` は `M` でも `N` でも `j` の最後の子（`BumpLink`）。

Lean: `C2ChainShape`、`ChainPath`、`CountLink`、`BumpLink`（`V3C2ChainAsm.lean`、名前空間 `Ytosk.AC2`）。最上位の定理 `translation_order_res48`・`translation_surj_res58` の仮定 `hC2Path`。

## ツリー

子はない。この補題は葉である。

## ポイント

- 測った（2026-11-20。`../probe_chainres.py`、`../probe_chainres_n3.log`。手元の C2 の 9 集合、C2 の行列 8,133 個、`n = 2, 3`）: 16,266 組のすべてがこの形。数える段 12,322、bump の段 8,384。前に（`../probe_chaincut.py`）: 変わる列はすべて `c₀` の部分木にある。
- [c1-untop-path](../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/c1-untop-path/README-ja.md)（C1、トップでない `c₀`）の C2 版で、`N` での形も求める。
- 証明は試していない。
