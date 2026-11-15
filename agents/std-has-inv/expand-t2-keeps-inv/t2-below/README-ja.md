[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-below

`M[n]` の `x` より前の種の列（`T2BelowAtV3U2`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

型 `t = 2` の歩で、`n ≥ 2`（`1 ≤ m < n` で `M[m]` の `Good3` を仮定）、`x` 以上の列の値が標準形である `N = M[n]` の付値 `σ` について:

1. 種の列 `p` で: `p` の道の段の集合 `U` すべてで `RClaimU U ρ σ p`。`o(p)` の引数が `X` から `X′` に変わるとき `REr X X′`
2. 種の列 `p` で: `o_N(p) ◁ o_M(p)`、`o_N(p)` は標準形、`N` での `p` の数える子の値は左から右へ増えない
3. `q = P_0(x) ≠ r` のとき: `o_N(q)` は標準形、`N` での `q` の数える子の値は左から右へ増えない
4. `AbsWNxU M N x ρ σ` と `NotBumpKidXU M N x ρ σ`（`t0-absorb` と同じ組）

下の 2 つの子から証明済み。`t2Below_of_seedI_absW` は `translation_order_res30` の仮定 `hBXU2` とちょうど同じ型で、`T2AtV3 T2BelowSeedAtI` と `T2AtV3 T2BelowAbsAtW` をとる（`draft_fit.lean` が、その仮定に型が合うことを確かめている）。

Lean: `T2BelowAtV3U2`, `T2BelowResXU2` (`V3T2BelowNarrow.lean`), `T2Seed` (`V3ExpT2BA.lean`), `good_below_of` (`V3ExpT2BX.lean`); `q_group` (`V3ABlwQ.lean`), `t2Below_of_seed_abs` (`V3ABlwSplit.lean`), `seed_dec_notC` (`V3ABlwDec.lean`), `rclaimU_vacuous` (`V3ABlwRw.lean`), `seedFactsD_of_rel` (`V3ABlwRel.lean`), `absAt_of_not_lt` (`V3ABlwAbs.lean`), `seedRel_sv` (`V3ABlwSV.lean`), `hiAt_of_rer`, `svClosed_of_core` (`V3ABlwCore.lean`), `core_of_fs` (`V3ABlwFs.lean`), `seedRelN_of_fs` (`V3ABlwFsN.lean`), `svFs_of_2`, `t2Below_of_seedI_absW` (`V3ABlwFs2.lean`)

## ツリー

- 🚨 [t2-seed-facts](t2-seed-facts/README-ja.md) — 各 `M[n]` の種 `r` で: `o_M(r)` と `o_N(r)` の引数の関係 `SeedRelN`（sv の場合は基本列の基と 1 つずらし `SVFs2`）。C の場合は `r` の数える子の減少も（`T2BelowSeedAtI`）
- 🚨 [t2-absorb](t2-absorb/README-ja.md) — `t = 2` の吸収の入力、`bnd = x`。bump の項が下がる列で（`T2BelowAbsAtW`）

## ポイント

- 種 `p` はいつも `r` である（`par0_q_t2`。`V3ABlwSplit.lean` の `seed_eq_r`）。4 つの群は独立な連言である。
- 欄を使う場所。束を分解するのは 2 か所、`t2BelowXS_V3U`（`V3T2BelowV3U.lean`、`x` より前の列）と `t2_rootV3U`（`V3T2RootV3U.lean`、根の値の降下）である。どちらも欄を `WfT2X3U.lean`・`WfT2R*U.lean` のエンジン（`t2_qr_belowXU`・`t2_sv_belowXU`・`t2_qn_belowXU`・`t2_qr_rootXU`・`t2_sv_rootXU` と qn 用のもの）に渡す。群 1 は `T2HardA` として（`T2HardA.seed` がエンジン `deps_lhd_otXU` の `RClaimU` の基を与え、`T2HardA.re` が `REr` を使う）、群 2 は種の事実として、群 3 は `q ≠ r` のエンジンだけで、群 4 は `hAbs`・`hNB` として使う。ほかの使う側はどれも（`t2BelowAtV3U_of` を通して）束ごと受け取り、この 2 か所に渡す。
- 群 3 は未証明の補題なしで証明した（`q_group`）: `CL_N(q) = [x]`（`C_qframe`）、`v_N(x) = v_N(q) = qnS`（`vr_N`・`vq_eq_gexp`・`qnS_vxs`）なので、`o_N(x) = ψ_s(y)` として `o_N(q) = ψ_s(step s 0 s y)`。これは `step_ot_of_le'` で標準形になる。
- `r` の数える子の減少（群 2 の第 3 欄）は、qr・qn・sv の場合に未証明の補題なしで証明した（`seed_dec_notC`）: `N` での `r` の最後の数える子は `x` か `q` で、それより前の子は値を保ち（`V3SeedFO.lean` の `data_qr`・`data_qn`・`data_sv`）、最後の子の添字はほかの子より小さい（`vx_eq`・`v_x_qr`・`qn_vqlt`・`sv_children_ctxV3`）。
- 群 1 と群 2 は、`o_M(r)` と `o_N(r)` の引数の 1 つの関係に帰着した（`SeedRel`、`seedFactsD_of_rel`）: `t2-seed-facts` を見よ。群 4 が要るのは bump の項が下がる列だけである（`absAt_of_not_lt`）: `t2-absorb` を見よ。
- 欄ごと・場合ごとの測定（`probe_fields.py`、`n = 2, 3`）: 86 集合のうち 100 MB 未満の 79 集合から各 6000 行列を抽出（`fields_small_cap6000.log`: 型 `t = 2` の歩 103,638 個: qr 56,941、qn 31,510、sv 9,186、C1 4,982、C2 1,019。207,276 件）、大きい 7 集合から各 20000 行列を抽出（`fields_big_cap20000.log`: 34,471 歩、68,942 件）。どの欄も失敗 0。`RClaimU` は `tmp/codex/inv3v3_inputs_audit_20261101.py` の十分条件の証明書で確かめた。未解決の件はない。
- ほかのディレクトリの補題との関係: 同じ組 `AbsWNxU`・`NotBumpKidXU` は `expand-t0-keeps-inv/t0-absorb` の補題で、そちらは `bnd = r`、こちらは `bnd = x`。
- 以前のメモ（C の場合）には、「`o(r)` より低い順位の呼び出し」と残りを分ければ、`x` より前の列が種の事実に依存しなくなるが、順位の帰納法の大きな書き直しが要る、とある。行っていない。
