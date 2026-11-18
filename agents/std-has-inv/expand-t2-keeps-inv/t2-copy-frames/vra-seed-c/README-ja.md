[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-seed-c

C の場合: `M[n]` での `r` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedC`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C の場合（`P_0(x) = q ≠ r` で、`q` は `r` の最後の数える子でない）、`n ≥ 2`、`σ` を `N = M[n]` の評価で `Good3` を満たすものとする。`N` での `r` のすべての枠（`CL N r = Lc ++ c :: R`）と、`N` での `r` のすべての段 `u` について: `QVRAt (v_N(r)) (Lc.map o_N) (o_N(c)) u`。

Lean: `T2VRASeedC`, `T2SVc0`, `t2VRASeedSVC_of` (`V3T2VRASV.lean`)。帰着: `t2VRASeedC_of_last`, `hSC_of_last` (`V3ACpFSeedCLast.lean`), `t2VRASeedCLast_of_dom`, `hSC_of_dom` (`V3ACpFSeedCDom.lean`), `hSC_res` (`V3ACpFChain.lean`), `t2VRASeedCLast_of_lit`, `hSC_res_lit` (`V3ACpFSeedCLit.lean`)

## ツリー

- 🟡 [c1-last-dom](c1-last-dom/README-ja.md) — C1 の場合: `M[n]` での `q` の枠は `VSmallRAll` の条件を満たす。`X₁` に現れる `qnS` の成分と、`M.take x` での `r` の段から（`C1Lit`、`C1LevT`）
- 🚨 [c2-last-frame](c2-last-frame/README-ja.md) — C2 の場合: `M[n]` での `q` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedCLast2`）

依存（子ではない）: [t2-below](../../t2-below/README-ja.md)、[sibling-v-le](../../sibling-v-le/README-ja.md)、[t2-seed-frames](../../t2-seed-frames/README-ja.md)、[c2-kids](../../c2-kids/README-ja.md)

## ポイント

- sv の場合の部分は証明済みである（`t2VRASeedSVC_of`。`T2SVc0` から）。
- この主張を使う側。
  - `t2VRASeedSVC_ofV3U`、続いて `t2VRASeed_ofV3` と `vsmallRAll_expand_t2V3U2`: `r` の枠での `VSmallRAll (M[n])`。`N` での `r` のすべての枠とすべての段を読む。
  - `t2SeedCDomR_of`（`V3CDomVRA.lean`）: `n = 2`、`q` の枠、段 `u = V` だけ。種の束の欄 `cDom` を与える（`seedVFResV3R8_of`）。
- `N` での `r` の枠。`N` での `r` の数える子は `M` のものに `q` が続いたもので、`v_N(r) = v_M(r)`、`M` の最後の子より前の子は値を保ち、`M` の最後の子は添字を保って引数は大きくならない。C1（`x − 1` からの上げがない）では `seed_C_dataV3`・`cl_C`・`t2SVc0_ofV3`、C2 では残り `T2C2Kids`（c2-kids から）である。`N` での `r` の段は `M` での `r` の段である（`T2VRAPre`。`hPre_of` から）。
- 帰着（Lean で証明済み、`hSC_res`、公理は `propext`・`Classical.choice`・`Quot.sound`）: `translation_order_res30` の仮定 `hSC` は、その仮定 `hBXU2`（t2-below）・`hSib3`（sibling-v-le）・`hVF21`（t2-seed-frames）・`hK6`（c2-kids）と、子の 2 つの新しい残りから出る。
  - `t2VRASeedC_of_last`: `r` の枠は、最後の枠（子 `q`）のほかは、`M` の枠か、`M` の最後の枠を下げたものである。そこでの `QVRAt` は `VSmallRAll M` から出る（`vra_lift_sv` の議論。最後の枠を `N` の段で与える形 `vra_lift_lastN`）。残るのは `q` の枠 `T2VRASeedCLast` である。逆に `T2VRASeedCLast` は `T2VRASeedC` の一場合である（`t2VRASeedCLast_of`）。
  - `t2VRASeedCLast_of_dom`: C1 では `q` の枠は式で書ける（`seed_last_CV3`）: `o_N(q) = ψ_{s′}(…)`、`s′ = qnS` で、`q` の前の状態は `M.take x` の `X₁ = t2X1 M r L τ` である。だから C1 の部分は `M` と `M.take x` だけの主張になる（c1-last-dom）。C2 の部分は `M[n]` についての主張のままである（c2-last-frame）。
  - 使った鎖の事実（`T2BelowAtV3U`・`SeedPFResV3`・`C2Kids`）は、最上位の定理の仮定から `hSC` なしで出る（`V3ACpFChain.lean` の `chain_hBXU`・`chain_hPF`・`chain_hK`）。鎖の中で `hSC` を使う段は 1 つだけで（`seedVFResV3R8_of`）、欄 `pf` をそのまま通す。
- `probe_seedc.py` で、100 MB 未満の 79 集合の上限つきの標本を測った（集合ごとに型 `t = 2` の行列 600 個。C1 の行列 1,317 個、C2 の行列 291 個。`n = 2, 3`。`seedc_small_cap600.log`）:
  - 形（`CL_N(r) = CL_M(r) ++ [q]`、`v_N(r) = v_M(r)`）: 3,216 件で失敗 0。`N` での `r` の段は `M` での `r` の段: 失敗 0。`o_N(q)` の添字は `qnS`: 失敗 0。
  - `QVRAt`: すべての枠と段で失敗 0。前提（引き金、`hi(y) ≠ 0`、その段に成分がある）が成り立つのは、子 `q` の（枠, 段）の対 3,474 個、`M` の最後の子の 6 個、その前の子の 12 個である。この主張の中身は `q` の枠である。
- `T2VRASeedC` の以前の測定: 86 集合で失敗 0、72.2 万件（`Ytosk/redesign.md`）。
- 同じ測定を集合ごとに行列 3,000 個で行った（C1 の行列 5,850 個、C2 の行列 1,302 個。`seedc_small_cap3000.log`）: 形・段・添字・`QVRAt` のどれも失敗 0。
- 100 MB 以上の集合（expPt2・ext2・ext2n2・std_b・t2ext のそれぞれから型 `t = 2` の行列 1,500 個。`../fd-shift/probe_big.py`・`../fd-shift/big_cap1500.log`）: C1 の行列 119 個、C2 はなし。`QVRAt`、`T2VRACDomT`（2,484 成分）、`C1Lit`（2,484 成分）、`C1LevT`（238 件）のどれも失敗 0。
- 同じ測定を集合ごとに行列 6,000 個で（`../fd-shift/big_cap6000.log`）: C1 の行列 524 個、C2 はなし。`QVRAt`、`T2VRACDomT`（10,052 成分）、`C1Lit`（10,052 成分）、`C1LevT`（1,048 件）のどれも失敗 0。
- エージェント QN は、展開で `VSmallRAll` が破れる標準形（接ぎ木、26 列以上）を qn の配置で見つけた（`../vra-qn-dom/README-ja.md`）。そのエージェントの接ぎ木の行列 4,793 個（`../../t2-seed-frames/qn-dom-f/graft3_matrices.txt`。うち C1 が 1,093 個、C2 が 8 個）で、このディレクトリの主張は失敗 0 である（`probe_txt.py`・`seedc_graft3.log`）。これらの接ぎ木の第 2 世代（そのエージェントの `graft5.py` と同じ作り方の標準形 416 個、`../vra-copy-esc/gen2.py`。うち C1 が 98 個。`seedc_gen2.log`）でも同じである。
- C1 の部分のもう 1 つの帰着が c1-last-dom にある: `q` の枠を、成分の包含と段についての主張から出す。標準形を通る段は証明済みである（`hSC_res_lit`）。
