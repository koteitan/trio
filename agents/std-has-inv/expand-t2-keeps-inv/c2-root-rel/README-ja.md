[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-rel

C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`。`V = v_M(r)` とすると、

`spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))` は、`spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))` と等しいか、それに対して `◁` である。

`hC2R4_of` は、`translation_order_res30` の仮定 `hC2R4` を、`C2Kids6`（`../c2-kids`）と 2 つの残り `C2LastShape`・`C2LastRw` から証明する。`hSh_of_v` は、`C2LastShape` を `T2BelowAtV3U2`（`../t2-below`）と残り `C2LastV` から証明する。未証明の主張は下の 2 つの子である。

Lean: `T2C2RootRel4` (`V3CanonBump.lean`), `t2C2RootRel3_of4`; `C2LastShape`, `C2LastRw`, `C2LastV`, `C2At`, `t2C2RootRel4_of`, `frameShape_below`, `c2LastShape_of_v`, `hSh_of_v`, `hC2R4_of`, `kids_field2_of_shape`, `t2C2Root_psi_of` (`V3AC2Root.lean`, 名前空間 `Ytosk.AC2`)

## ツリー

- 🚨 [c2-last-v](c2-last-v/README-ja.md) — C2 の場合: `r` の最後の数える子 `c0` の添字は `M[n]` で増えない（`C2LastV`）
- 🚨 [c2-last-rw](c2-last-rw/README-ja.md) — C2 の場合: `r` での `c0` の枠が `M` で書き換えるときの、`c0` のあとの状態（`C2LastRw`）

依存（子ではない）: [c2-kids](../c2-kids/README-ja.md), [t2-below](../t2-below/README-ja.md)

## ポイント

- 記法: `CL M r = Lc0 ++ [c0]`（`t2_qn_struct` により `CL M r ≠ []`）、`B` = `c0` の前の状態（`T2C2Kids` により `M` と `N` で同じ）、`o_M(c0) = ψ_s(y)`、`o_N(c0) = ψ_s'(y')`。補題の 2 つの状態は `step(V, B, s', y')` と `step(V, B, s, y)` である（`spArg_snoc`）。
- 求めるのは `CL M r` の全体のリストだけ。短い接頭辞は `Lc0` の中にあり、そこでは `../c2-kids` が値の一致を与える（`t2C2RootRel3_of4`）。
- 主張の欄と、それを使う場所。欄は 1 つ。使うのは `seedFO_C2_of`（`V3SeedFOC2.lean`、`T2C2RootRel3`・`T2C2RootRel` を経由）だけで、`qFO_of_state_lhd` により `ψ_V(状態)` が標準形であること（`N` での `r` の枠の `QFO`）を得るために読む。
- `C2LastShape M ρ r L q`: `o_N(c0)` は `o_M(c0)` と等しいか、それに対して `◁`。さらに `v_N(c0) ≠ v_M(c0)` ならば `o_M(c0) = ψ_{v_M(c0)}(0)` かつ `v_N(c0) ◁ v_M(c0)`。これは `r` の枠（`../t2-seed-frames/c2-root-frames`）でも必要な主張で、`T2C2Kids6` の第 2 欄も導く（`kids_field2_of_shape`。`lhd_sub_drop`: 添字を下げる `◁` は引数が 0）。
- 証明済み（`t2C2RootRel4_of`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）: `c0` の枠が `M` で書き換えない（「`B < y` かつ `Ω_V < ψ_s(y)`」でない）ならば、`N` でも書き換えない（`T2C2Kids` の第 2 欄: `y' ≠ 0` ならば `s' = s`、`y' ≤ y`）。そして `lhdE_step_nn'` が子の関係を状態の関係に移す。
- 証明済み（`c2LastShape_of_v`）: `C2LastShape` を `C2LastV` と `T2BelowAtV3U2` から。`c0` は種の列でないので、`x` より下のエンジン（`t2BelowXS_V3U`。低い展開の `Good3` は `good3_expand_t2V3` から）が枠の形 `FrameShapeXU M N ρ σ c0` を与える。`v_N(c0) = v_M(c0)` の場合は、`c0` の値は等しい（子が同じ）か `◁`（`c0` の最後の数える子が下がるときは `o_frame_lhdS`。悪い親の 2 つの場合は形の中に書いてある）。残りの場合は `c0` が `M` でも `N` でも数える子を持たず、`o(c0) = ψ_{v(c0)}(0)` で、`lhd_psi_sub` が `v_N(c0) ◁ v_M(c0)` を値に移す。
- 書き換える場合は、項だけでは子の関係から出ない。`◁` の厳密な判定（`tools/lhd_exact.py`）で確かめた: `s = 0`、`y' = Ω_1 + 1`、`y = Ω_1·2` のとき、`ψ_s(y') ◁ ψ_s(y)` は成り立つが、`H(s, y') = Ω_1 + ψ_0(Ω_1 + 1)` は `H(s, y) = Ω_1·2` に対して `◁` でない（`ψ` の下の関係 `ψ_0(H(s, y')) ◁ ψ_0(H(s, y))` は成り立つ）。`ψ_V` の下の関係はすべての場合に成り立つ（`t2C2Root_psi_of`、`node_lhdD` による）。そのため、引数どうしの関係の書き換える場合を `C2LastRw` として残した。
- 測定で失敗 0（`T2C2RootRel4`・`C2LastShape`・`C2LastRw`・`C2LastV`（`C2LastShape` の一部として）・`T2C2Kids` の各欄。`probe_c2res.py`、`◁` は厳密な判定）: 86 集合の C2 の行列 2,462 個と `n = 2, 3, 4`（7,386 組。ログ `probe_c2res_86sets.log`）、`../c2-kids` の担当が生成した C2 の行列 1,028 個と `n = 2, 3`（`probe_c2res_genup.log`）、ここで記録済みの行列を乱択で作り変えて生成した新しい標準形の C2 の行列 869 個（`gen_c2.py`、標準形の判定は yaBMS の `bms -s`。`gen_c2_s11.json`、`probe_c2res_gen_s11.log`）。
- 86 集合の C2 の行列の構造の測定（`../t2-seed-frames/c2-root-frames/probe_c2trig.log`）: 2,462 個のうち 2,460 個で `Lc0 = []`。`q` へ上げるのは `q − 1` だけ。`q − 1` は `c0` の子（170）か孫（2,292）。`o_N(c0) ≠ o_M(c0)` がいつも成り立つ。`c0` の枠が `M` で書き換えるのは、`N` で書き換えるときにちょうど一致する（書き換える 516 組、書き換えない 6,870 組）。生成した集合には、長さ 1〜3 の `Lc0` と、高い部分が 0 でない書き換えの枠が加わる。
