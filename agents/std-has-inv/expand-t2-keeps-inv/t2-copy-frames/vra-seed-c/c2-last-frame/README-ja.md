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

- 2026-11-20 の C2 の接ぎ木で（C2 の行列 19,381 個: `../../../t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` の `graft_c0dup.json`、`graft_pathdup.json`、`graft_gen2.json` と接頭辞の 2 世代。`agents/std-has-inv/probe_others_graft.py` に `../probe_seedc.py`、`probe_c2lit.py`。ログ `agents/std-has-inv/c2leaves_c2grafts.log`）: `LastM` 52,660 件（生きているもの 20,030）、最後・前・`c₀` の枠での `QVRAt`、欄 `BL`（成分 353,562）: 失敗 0。失敗するのは、より強い観察 `B0`（レベル 0 のすべての成分）だけで、成分 990,590 個のうち 14,360 個。2026-11-17 の接ぎ木の族と同じ。
- **C1 の見方で測った（2026-11-19。`probe_c2lit.py`、`run_c2lit_sets.py`。ログ `c2lit_graft_family.log`、`c2lit_sets_cap2000.log`）。** `qnS = V + W` と書く。接いだ族（C2 の行列 8 個）と、100 MB 未満の集合から段 `t = 2` の行列を 2,000 個ずつ取った標本（C2 の行列 922 個、組 `(M, n)` 1,844 個）で: `v_N(q) = qnS`、`N` での `q` の枠はいつも書き換わり、`N` での `r` の段 `u ≤ V` の `W` の成分 158,806 個はすべて、`q` の前の状態 `B_N` の成分そのもの。なので C1（`../c1-last-dom`、`C1Lit`）と同じく、添字の成分は状態の成分として字のまま現れる。C1 にあって C2 にないもの: C1 では状態 `X₁` は `o_T(r)` の引数全体なので、`r` の段でのその成分は `X₁` より下（`x1_closed`）。C2 の `B_N` は最後の子 `q` の前の状態で、引数ではないので、`g ≤ B_N` には別の理由が要る。
  - 同じ標本で測った: `B_N` は `N` での `r` の段 `u ≤ V` のすべてで閉じている（`B_N` の段 `u` の成分はすべて `≤ B_N`。2,908 組、例外なし）。`c₀` が `M` でトップなら、`W` は `v_N(c₀) = v_M(c₀)` の部分項（1,844 組のうち 1,728。さらに `c₀` がトップでない 8 組。残る 108 組では `c₀` はトップでなく、`W` は `B_N` の別の所にある）。なので補題は 3 つの部分から出る: `M` で読んだ `c1Lit_top` の鎖に沿う字のままの包含、`B_N` が `o_N(c₀)` で終わるという形の事実、`N` での `r` の段での `B_N` の閉じ方。最後の部分には `x1_closed` のような証明がない。試していない。
- `tmp/top/std_b.pkl`（長さ 14 までの標準形 7,410,825 個）には C2 の場合の行列が 1 つもない（`probe_c2lit.py`、`c2lit_std_b.log`、2026-11-20）。C2 にはもっと長い行列が要るので、この生成集合ではこの補題を試せない。`std_b` より下の長さ 10 までの領域（3,227,924 個、`c2lit_std_low10.log`）にもない。
- 接いだ族で（2026-11-17、計画のステップ 3。`agents/std-has-inv/probe_others_graft.py` と `../probe_seedc.py`、`surj_graft.log`）: 補題は成り立つ（C2: `q` の枠 24 個、そのうち前件が立つもの 12 個。C1 の `LastM`: 16,094 件、前件が立つもの 7,910 件。失敗 0）。下の観察 B0（段 `0` の成分はすべて `B` 以下）はそこで偽: C2 で成分 6 個、C1 で 2,874 個。補題が読む欄 BL（`N` での `r` の段）には失敗がない。
- C2 の配置での `T2VRASeedC` の最後の枠である（`T2C2Kids` により `CL_N(r) = CL_M(r) ++ [q]`、`v_N(r) = v_M(r)`）。
- `../probe_seedc.py` で、100 MB 未満の 79 集合の上限つきの標本（C2 の行列 291 個、`n = 2, 3`）を測った: （枠, 段）の対 922 個、前提が成り立つのは 882 個、失敗 0。`o_N(q)` の添字はどの場合も `qnS` である。
- 引き金の立つ枠では、添字の成分はどれも状態 `B` 以下である: `N` での `r` の段の成分 49,466 個（欄 BL）、段 `0` の成分 53,842 個（欄 B0）、どちらも失敗 0。
- `M` だけの主張には帰着していない。C2 では `N` での `q` の前の状態は、`M` の状態でも `M.take x` の状態でもない（8 集合の標本の C2 の行列 72 個、`n = 2, 3` で確かめた: どの場合も両方と違う。`CL_{M.take x}(r) = CL_M(r)`、`v_{M.take x}(r) = v_M(r)` は成り立つ）。`M` での `r` の最後の数える子は `N` で添字を保って引数は大きくならず、その前の子は値を保つ（`T2C2Kids`）。だから c1-last-dom の `M.take x` を通る道は、そのままでは使えない。
- 証明は試みていない。
- **新しい C2 の行列（2026-12-11。`agents/std-has-inv/c2leaves_ext1.log`）。** 同じ probe（`probe_others_graft.py` と `../probe_seedc.py`、`probe_c2lit.py`）を `../../../t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` の `ext1_c2_prefix.json` と `ext1_c2_gen2.json` の C2 の行列 7,193 個（接頭辞に 1 列足したもの、2 世代）に使った: `LastM` 16,574 件（生きているもの 3,290）、最後・前・`c₀` の枠での `QVRAt`、欄 `BL`（成分 14,176）で失敗 0。偽になるのは前と同じく観察 `B0` だけ（成分 242,490 のうち 240）。
