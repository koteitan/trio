[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-last-frame

C2 の場合: `M[n]` での `q` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedCLast2`）

状態: 🚨 未証明

## 補題

C2 の場合: `P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でなく、`upg M (x − 1) = some k`。`n ≥ 2`、`σ` を `N = M[n]` の評価で `Good3` を満たすものとする。`N` での `r` のすべての段 `u` について:

`QVRAt (v_M(r)) ((CL M r).map o_N) (o_N(q)) u`。

つまり: `q` の枠で引き金が立ち（`B < y` かつ `Ω_{v(r)} < o_N(q) = ψ_s(y)`。`B` は `M` での `r` の数える子の、`N` での値から作った状態）、`y` の高い部分が `0` でないなら、段 `u ≤ v(r)` での `s` の成分は `Ω_s` 以下か、`B` 以下か、`v(r)` の段 `u` の成分以下である。

Lean: `T2VRASeedCLast2`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `T2VRASeedCLast` (`V3ACpFSeedCLast.lean`), `T2C2Kids` (`V3VRAPreC.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 接いだ族で（2026-11-17、計画のステップ 3。`agents/std-has-inv/probe_others_graft.py` と `../probe_seedc.py`、`surj_graft.log`）: 補題は成り立つ（C2: `q` の枠 24 個、そのうち前件が立つもの 12 個。C1 の `LastM`: 16,094 件、前件が立つもの 7,910 件。失敗 0）。下の観察 B0（段 `0` の成分はすべて `B` 以下）はそこで偽: C2 で成分 6 個、C1 で 2,874 個。補題が読む欄 BL（`N` での `r` の段）には失敗がない。
- C2 の配置での `T2VRASeedC` の最後の枠である（`T2C2Kids` により `CL_N(r) = CL_M(r) ++ [q]`、`v_N(r) = v_M(r)`）。
- `../probe_seedc.py` で、100 MB 未満の 79 集合の上限つきの標本（C2 の行列 291 個、`n = 2, 3`）を測った: （枠, 段）の対 922 個、前提が成り立つのは 882 個、失敗 0。`o_N(q)` の添字はどの場合も `qnS` である。
- 引き金の立つ枠では、添字の成分はどれも状態 `B` 以下である: `N` での `r` の段の成分 49,466 個（欄 BL）、段 `0` の成分 53,842 個（欄 B0）、どちらも失敗 0。
- `M` だけの主張には帰着していない。C2 では `N` での `q` の前の状態は、`M` の状態でも `M.take x` の状態でもない（8 集合の標本の C2 の行列 72 個、`n = 2, 3` で確かめた: どの場合も両方と違う。`CL_{M.take x}(r) = CL_M(r)`、`v_{M.take x}(r) = v_M(r)` は成り立つ）。`M` での `r` の最後の数える子は `N` で添字を保って引数は大きくならず、その前の子は値を保つ（`T2C2Kids`）。だから c1-last-dom の `M.take x` を通る道は、そのままでは使えない。
- 証明は試みていない。
