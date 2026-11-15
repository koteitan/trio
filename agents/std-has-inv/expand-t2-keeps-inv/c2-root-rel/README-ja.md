[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-rel

C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`。`V = v_M(r)` とすると、

`spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))` は、`spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))` と等しいか、それに対して `◁` である。

`hC2R4_of_rwHi` は、`translation_order_res30` の仮定 `hC2R4` を、`C2Kids6`（`../c2-kids`）、`T2BelowAtV3U2`（`../t2-below`）、残り `C2LastRwHi`（下の子）から証明する。`C2Kids6` は証明済み（`hK6_holds`、`../c2-kids`）なので、未証明なのは `T2BelowAtV3U2` と `C2LastRwHi` である。`hC2R4_of_below_hi` の仮定はちょうどこの 2 つである。

Lean: `T2C2RootRel4` (`V3CanonBump.lean`), `t2C2RootRel3_of4`; `C2LastShape`, `C2LastRw`, `C2LastV`, `C2At`, `t2C2RootRel4_of`, `t2C2Root_psi_of`, `kids_field2_of_shape`, `frameShape_below`, `bumpInfo_below`, `c2LastShape_of_v`, `c2LastV_holds`, `c2LastShape_holds`, `hSh_holds`, `kids_field2_holds`, `lhdE_step_same_hi`, `C2LastRwHi`, `c2LastRw_of_hi`, `hRw_of_hi`, `C2NoCross`, `argRel_subtree`, `c2LastRwHi_of_noCross`, `hHi_of_noCross`, `hC2R4_of`, `hC2R4_of_rw`, `hC2R4_of_rwHi` (`V3AC2Root.lean`, 名前空間 `Ytosk.AC2`); `hK7_of_below`, `hK6_of_below`, `hC2R4_of_below`, `hC2R4_of_below_hi` (`V3AC2Kids.lean`)

## ツリー

- 🚨 [c2-last-rw](c2-last-rw/README-ja.md) — C2 の場合: `r` での `c0` の枠が `M` で書き換え、高い部分が変わるときの、`c0` のあとの状態（`C2LastRwHi`）

依存（子ではない）: [t2-below](../t2-below/README-ja.md)

## ポイント

- 記法: `CL M r = Lc0 ++ [c0]`（`t2_qn_struct` により `CL M r ≠ []`）、`B` = `c0` の前の状態（`T2C2Kids` により `M` と `N` で同じ）、`o_M(c0) = ψ_s(y)`、`o_N(c0) = ψ_s'(y')`。補題の 2 つの状態は `step(V, B, s', y')` と `step(V, B, s, y)` である（`spArg_snoc`）。
- 求めるのは `CL M r` の全体のリストだけ。短い接頭辞は `Lc0` の中にあり、そこでは `../c2-kids` が値の一致を与える（`t2C2RootRel3_of4`）。
- 主張の欄と、それを使う場所。欄は 1 つ。使うのは `seedFO_C2_of`（`V3SeedFOC2.lean`、`T2C2RootRel3`・`T2C2RootRel` を経由）だけで、`qFO_of_state_lhd` により `ψ_V(状態)` が標準形であること（`N` での `r` の枠の `QFO`）を得るために読む。
- 以下の Lean の結果はすべて緑で、公理は `propext`・`Classical.choice`・`Quot.sound`。
- `C2LastShape M ρ r L q`: `o_N(c0)` は `o_M(c0)` と等しいか、それに対して `◁`。さらに `v_N(c0) ≠ v_M(c0)` ならば `o_M(c0) = ψ_{v_M(c0)}(0)` かつ `v_N(c0) ◁ v_M(c0)`。**`T2BelowAtV3U2` だけから証明済み**（`c2LastShape_holds`、`hSh_holds`）。`r` の枠（`../t2-seed-frames/c2-root-frames`）でも必要な主張である。
  - `C2LastV`（`v_N(c0)` は `v_M(c0)` と等しいか `◁`。`c2LastV_holds`）。`P_1(c0) = r`: `q` は `c0` より後ろの兄弟で、兄弟は増えず（`SibDec`、`sib_le_lt`）、`q` の行 1 は `x` の行 1 に等しく、それは `r` の行 1 より大きい。`v_N(r) = v_M(r)`（`C_root`）。`c0` の行 2 が 0 のとき、`c0` はどこへも上げない（上げ先が `c0 + 1` ならそれは大きい兄弟になる。祖先への上げ先は `r` 以前にある）ので、両方で `v(c0) = v(r) + 1`。`c0` の行 2 が 1 のとき、`x` より下のエンジンが `BumpInfo M N ρ σ c0` を与える（`t2BelowXS_V3U`、`bumpInfo_below`）: bump の項が同じか、最後の bump の子の最後の子 `k` が `◁` で下がる。後者では `v_bump_lhdW` が使える（入力は `g_brel` で作る。`deps_lhd_otXU` の `vbump` の場合と同じ。`lhd_sub_of_psi` は `lhd_psi_sub` の逆）。`c0` での吸収 `AbsAt` は `T2BelowAtV3U2` の欄 `AbsWNxU` から出る: 悪い形の 2 つは `c0` では起こらない（`BadAbsShape` は `CL N r = Lc ++ [c0]` を求めるが `CL N r` は `q` で終わる。`UpgAbsShape` は親が `c0` を数えないことを求める）。
  - `C2LastV` から `C2LastShape` へ（`c2LastShape_of_v`）: `c0` は種の列でないので、エンジンが枠の形 `FrameShapeXU M N ρ σ c0` を与える（`frameShape_below`。低い展開の `Good3` は `good3_expand_t2V3` から）。`v_N(c0) = v_M(c0)` の場合は、`c0` の値は等しい（子が同じ）か `◁`（`c0` の最後の数える子が下がるときは `o_frame_lhdS`。悪い親の 2 つの場合は形の中に書いてある）。残りの場合は `c0` が `M` でも `N` でも数える子を持たず、`o(c0) = ψ_{v(c0)}(0)` で、`lhd_psi_sub` が `v_N(c0) ◁ v_M(c0)` を値に移す。
- `C2Kids6` は `T2BelowAtV3U2` からも出る（`hK6_of_below`、`V3AC2Kids.lean`）: 第 2 欄は `C2LastShape` から出る（`kids_field2_of_shape`、`kids_field2_holds`: `lhd_sub_drop` により、添字を下げる `◁` は引数が 0）。第 1 欄は `V3AQSC2KidsF1.lean` で証明されている（`hK6_of_K7`）。これとは別に、`../c2-kids` が未証明の補題を使わずに `C2Kids6` を証明している（`hK6_holds`、`≤` による鎖のエンジン）。その系 `c2_last_oRel`・`c2_last_v` は `C2LastShape`・`C2LastV` の `≤` の形である。ここの `◁` の形には `T2BelowAtV3U2` が要る。
- 証明済み（`t2C2RootRel4_of`）: `c0` の枠が `M` で書き換えない（「`B < y` かつ `Ω_V < ψ_s(y)`」でない）ならば、`N` でも書き換えない（`T2C2Kids` の第 2 欄: `y' ≠ 0` ならば `s' = s`、`y' ≤ y`）。そして `lhdE_step_nn'` が子の関係を状態の関係に移す。
- 書き換える場合は、項だけでは子の関係から出ない。`◁` の厳密な判定（`tools/lhd_exact.py`）で確かめた: `s = 0`、`y' = Ω_1 + 1`、`y = Ω_1·2` のとき、`ψ_s(y') ◁ ψ_s(y)` は成り立つが、`H(s, y') = Ω_1 + ψ_0(Ω_1 + 1)` は `H(s, y) = Ω_1·2` に対して `◁` でない（`ψ` の下の関係 `ψ_0(H(s, y')) ◁ ψ_0(H(s, y))` は成り立つ）。`ψ_V` の下の関係はすべての場合に成り立つ（`t2C2Root_psi_of`、`node_lhdD` による）。そのため、引数どうしの関係の書き換える場合は別の主張 `C2LastRw` になる。
- 証明済み（`lhdE_step_same_hi`、`c2LastRw_of_hi`）: `o_N(c0)`・`o_M(c0)` の引数 `y'`・`y` の `Ω_{s+1}` での高い部分が同じときの `C2LastRw`。残るのは、高い部分が違う書き換えの組だけで、それが残り `C2LastRwHi`（`c2-last-rw`）である。これは、またがない条件 `C2NoCross` から出る（`c2LastRwHi_of_noCross`、`c0` の部分木に沿った帰納法）。`C2NoCross` は十分条件で、測定で失敗 0。
- 測定で失敗 0（`T2C2RootRel4`・`C2LastShape`・`C2LastRw`・`C2LastRwHi`・`C2LastV`・`T2C2Kids` の各欄。`probe_c2res.py`、`probe_c2v.py`、`◁` は厳密な判定）: 86 集合の C2 の行列 2,462 個と `n = 2, 3, 4`（7,386 組。ログ `probe_c2res_86sets.log`）、生成した C2 の行列 3,001 個と `n = 2, 3`（6,002 組。ログ `probe_c2res_gen.log`）。内訳は、`../c2-kids` の担当の 1,028 個と、ここで記録済みの行列を乱択で作り変えて生成した新しい標準形の C2 の行列 869 + 1,260 個（`gen_c2.py`、標準形の判定は yaBMS の `bms -s`。`gen_c2_s11.json`、`gen_c2_s12.json`）。
- 第 3 世代（`gen_c2_s13.json`、ログ `gen_c2_s13.log`: はじめの 2 世代から `gen_c2.py` で作った新しい標準形の C2 の行列 1,441 個。うち 19 個は `Lc0 ≠ []`。`n = 2, 3`、2,882 組。ログ `probe_c2res_gen_s13.log`）: `T2C2RootRel4`・`C2LastShape`・`T2C2Kids` の各欄・`C2LastRw`（書き換える組 734）・`C2LastRwHi`（18 組）で失敗 0。
- 接ぎ木で作った C2 の行列（`graft_c2.py`。`../t2-seed-frames/qn-dom-f` で qn の場合の反例を見つけた方法: C2 の行列から最後の列を除くと、`t = 1` で、悪い根が `r` より上の展開になり、`r` とその子の上昇した写しが `q` のブロックの中に入る。展開を任意の位置で切り、行 2 が 0 の列 1 つと `bump(q)` を足し、標準形の C2 の行列を残す）。集合 a: 86 集合の C2 の行列のうち短い 150 個から 9,471 個（`graft_c2.py 150 60 graft_c2_a.json ../t2-seed-frames/c2-root-frames/c2mats.json`。出力は保存していない。ログ `probe_c2res_graft_a.log`）。集合 b: 4,885 個。土台は `sel_bases.py` で選んだ: `C2LastRwHi` の該当例を持つ 18 個（`bases_hi.json`。800 個、`graft_c2_hi.json`）、`c0` の枠が書き換えるもののうち短い 100 個（2,807 個。保存していない。`graft_c2.py 100 64 graft_c2_rw.json bases_rw.json`）、`Lc0 ≠ []` のもののうち短い 60 個（1,278 個、`graft_c2_lc.json`）。ログ `graft_c2_*.log`。`n = 2, 3`（28,712 組）で、`T2C2RootRel4`・`C2LastShape`・`T2C2Kids` の各欄・`C2LastRw`（書き換える組 7,214。すべて集合 b）・`C2LastRwHi`（1,600 組。すべて集合 b）の失敗 0（ログ `probe_c2res_graft_a.log`・`probe_c2res_graft_b.log`）。だからこの補題は、qn の場合の支配の主張や `../t2-seed-frames/c2-root-frames/c2-q-frame` の以前の残りが破れる接ぎ木の行列でも成り立つ。
- `c0` の構造の測定（`probe_c2v.log`、C2 の行列 4,959 個、`n = 2, 3`、9,918 組）: `c0` の行 1 と行 2 は 0 でない、`P_1(c0) = r`、`c0` はどこへも上げない、`c0` の列は `q` の列と同じ。`v(c0)` が変わるのは 6,886 組で、そのとき変わる bump の項はちょうど 1 つ（`c0` の最後の子の項）、変わる孫も 1 つ（最後の孫）。`c0` での `AbsAt` はすべての組で成り立つ。「すべての `i ≤ r` で `v_N(i) = v_M(i)`」は偽（5,810 組）: `r` の真の祖先の添字は変わりうる。
- 86 集合の C2 の行列の構造の測定（`../t2-seed-frames/c2-root-frames/probe_c2trig.log`）: 2,462 個のうち 2,460 個で `Lc0 = []`。`q` へ上げるのは `q − 1` だけ。`q − 1` は `c0` の子（170）か孫（2,292）。`o_N(c0) ≠ o_M(c0)` がいつも成り立つ。`c0` の枠が `M` で書き換えるのは、`N` で書き換えるときにちょうど一致する（書き換える 516 組、書き換えない 6,870 組）。生成した集合には、長さ 1〜3 の `Lc0` と、高い部分が 0 でない書き換えの枠が加わる。
