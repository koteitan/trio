[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-mono

`r` より前の呼び出しの値は `M.take x` から `M[n]` で減らない（`t0_mono_eng`、`t0_mono_base`）

状態: ✅ 証明済み

## 補題

型 `t = 0` の歩で: `T = M.take x` と落とす補題の付値 `τ`、`N = M[n]`（`n ≥ 2`）と付値 `σ`、`g = P_0(r)`、`rk` は `M` の呼び出しの順位、`R0` は順位。`j < r` で順位が `R0` 以下の呼び出し `(b, j)` すべてについて、`N` での値が標準形で、`M` での値以下であるとする。このとき `i < r` で順位が `R0` 以下の呼び出し `(b, i)` すべてについて:

`o_T(i) ≤ o_N(i)`（`b = true`）、`v_T(i) ≤ v_N(i)`（`b = false`）。

親が使う帰結: bump 型の列 `i < r` について、`(false, i)` より順位の低い呼び出しが `N` で標準形で `M` での値以下なら、`W_T(i) ≤ W_N(i)`。親は順位についての帰納法の中でこの 2 つの前件を与える（`t0AbsWU_core`）。

2 つの前件なしで全部の列について言う形（`T0BumpMono`: bump 型の列 `i < r` すべてで `W_T(i) ≤ W_N(i)`）は標本すべてで成り立つ。その形では Lean で証明しておらず、今はどの定理も使っていない。

Lean: `t0_mono_eng`, `add_le_step` (`V3AT0OMono.lean`), `t0_mono_base`, `step_mono_mix` (`V3AT0OBase.lean`), `step_mono_state`, `step_mono_child`, `step_mono_leaf` (`V3AT0StepMono.lean`), `bumpW_prefix_le_full`, `bumpW_prefix_le`, `t0_mono_seedG_full`, `t0_mono_seedP_full` (`V3AT0SeedMono.lean`), `T0BumpMono` (`V3T0AbW.lean`), `T0OMonoDep`, `t0BumpMono_of_oMono` (`V3AT0BumpMono.lean`), `T0OMonoR` (`V3AT0AbsStrat.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 証明の方法（`t0_mono_eng`、順位についての強い帰納法。依存の集合 `DepX` の外の呼び出しは `N` での値が `M` での値に等しく、落とす補題の結論から `T` での値以上）:
  - `v`、上げ: `i` は `i + 1` に上げを持ち、`T` でも `N` でも `v(i) = v(i + 1)`（`v_upg_eq`）。`v(r)` は `x` に依存しないので `i + 1 < r`。
  - `v`、bump 型: `v(i) = v(P_1 i) + W(i)` で `v(P_1 i)` は両側で同じ。`W_T(i) ≤ W_N(i)` は `bumpW_prefix_le_full` と、`i` の bump の子の下の呼び出し（順位が低い）から。
  - `o`、`v` が依存: `i` は数える子を持たず、両側で `o(i) = ψ_{v(i)}(0)`。
  - `o`、最後の数える子 `c < r` が依存: 枠は `ψ_a(step(B, o(c)))` で、添字 `a = v_M(i)` と状態 `B` は `T` と `N` で同じ。`T` で `v(c)` が変わるなら `o_T(c)` は葉 `ψ_w(0)` で `B + o_T(c) ≤ B + o_N(c) ≤ step(B, o_N(c))`。変わらないなら `o(c)` の両方の値の添字は `v_M(c)` で、`step_mono_child` が使える。
  - `o`、`g` で数える子が `r`: 基 `t0_mono_base`。
- 基（`t0_mono_base`）: `r` が `M` で `g` の数える子のとき `o_T(g) ≤ o_N(g)`。`Lc` = `r` より前の `g` の数える子。`N` での `g` の数える子は `Lc`、数える途中の写しの根（値 `omid`）、最後の写しの根（値 `o_T(r)`）。
  - `r` が `T` でも数える子のとき: `o_T(g) = ψ_a(step(B, o_T(r)))`、`o_N(g) = ψ_a(step(B₂, o_T(r)))`、`B₂ = spArg(B, 途中の写し) ≥ B`。`step_mono_state`。
  - `r` が `T` で数える子でないとき: `T` での `g` の数える子は `Lc`。`Lc` が空なら `o_T(g) = ψ_a(0)`。そうでなければ `Lc` の最後の元 `dl` について `o_T(g) = ψ_a(step(B′, o_T(dl)))`、`o_N(g) = ψ_a(spArg(step(B′, o_M(dl)), …)) ≥ ψ_a(step(B′, o_M(dl)))`、`o_T(dl) ≤ o_M(dl)` は落とす補題の結論。`step_mono_mix`（葉か、添字が同じ）。
  - どちらの場合も `v_T(g) = v_M(g)`: `v(g)` が変わるなら `g` は `T` で topped だが、`g` の最後の子 `r` は bump の子ではない。
- 基の 2 番目の場合は実際に起こる。`r − 1` が `r` に上げを持ち、`x` を落とすと `r` が topped になるとき、`r` は `M` で数える子（子 `x` があるので topped でない）で、`T` では数える子でない。最小の例: `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(2,0,0)`（標準形。`r = 3`、`g = 0`）。そこでは `o_T(g) = ψ_0(ψ_{ψ_0(1)}(ψ_{ψ_0(1)}(0)))`、`n = 2` の `o_N(g)` は `ψ_0(ψ_{ψ_0(1)}(ψ_{ψ_0(1)}(0)) + ψ_{ψ_0(1)}(0))`（`base_case.py ex`）。
- 測定（`base_case.py`、100 MB 未満の 79 集合、各 2,000 行列までの標本、134,646 行列、`n = 2, 3`。ログ `base_case_cap2000.log`）: `r` が `g` の数える子である歩は 20,625。`T` でも数える子が 20,062、`T` で数える子でないのが 563。`o_T(g) ≤ o_N(g)` は 41,250 件すべてで成り立つ。
- 証明の前の測定（`../omono.py`、16 集合、各 3,000 行列まで。ログ `../omono_cap3000.log`）: `o` が `T`・`M`・`N` で違う列 `e < r` の事例 231,626 件すべてで `o_T(e) ≤ o_N(e)`。`v_T(e) ≤ v_N(e)` は 45,542 件。また（`../absorb.py`、79 集合、各 10,000 行列まで、112,654 歩。ログ `../absorb_cap10000.log`）: `W_T(i) ≤ W_N(i)` は列の事例 2,449,888 件すべてで成り立つ。`W_T(i) ≠ W_M(i)` は 1,224,944 列のうち 139,315 列。
- `N` についての前件が要る理由と、その出どころ。証明は、枠と bump の子の下の `N` での値が標準形であること（`sumN`・`spArg` のため）と、枠では変わる子が前の数える子以下にとどまること（`o_N(c) ≤ o_M(c)`）を使う。既存のエンジン（`t0_otdG2U`）は標準形を `hAbsU` を入力にして出しており、単調性はその `hAbsU` のために使う。この循環は順位で切る: 親は順位についての帰納法を回し、`(false, i)` より低い順位での標準形と上界を順位の上界つきのエンジン `t0_dep_otSU0K`（`V3AT0EngK.lean`）から得て、`R0` = `i` の bump の子の下の呼び出しの順位として `t0_mono_eng` を呼ぶ。
- 同じ主張の以前の形。どれも十分であることを Lean で証明してあり、今は置き換えられている: `T0BumpMono`（`hAbsU_of3` が使う）、`T0OMonoDep`（`t0BumpMono_of_oMono`: 依存する列での `o_T(e) ≤ o_N(e)` と標準形）、`T0OMonoR`（`hAbsU_of_strat`: 同じ主張で、順位より下の標準形を前件にしたもの）。`t0_mono_eng` は `T0OMonoR` の主張を、上界 `val_N ≤ val_M` をもう 1 つの前件として証明する。親はその上界を持っている。
- [t0-seeds](../../t0-seeds/README-ja.md) の 2 つの種の列では、単調性を `N` についての前件なしで先に証明してある（`t0_mono_seedG_full`・`t0_mono_seedP_full`: `r` が `g` の bump の子のときの `g`、`g` が `p` の bump の子のときの `p` での `W_T ≤ W_N` と `v_T ≤ v_N`）。そこでは bump の子の下の値は `x` に依存する列を通らない。
- 一般の道具（`bumpW_prefix_le_full`）: 接頭辞 `N.take k` と付値 `τ`、`N` と付値 `σ` について、`i` の bump の子の子 `e < k` で `τ.o e ≤ σ.o e` で、bump の子の下の値が標準形なら `bumpW (N.take k) τ i ≤ bumpW N σ i`。両方の bump の項も標準形になる。
- `spArg` の 1 歩についての項の補題（`V3AT0StepMono.lean`・`V3AT0OMono.lean`・`V3AT0OBase.lean`）: 状態について単調（`step_mono_state`、大きい方の状態と子が標準形のとき）、添字が同じ子について単調（`step_mono_child`）、葉の子の添字について単調（`step_mono_leaf`）、`B + c ≤ step(B, c)`（`add_le_step`）、葉であるか添字が同じである子について単調（`step_mono_mix`）。
- 偽の形: 添字が違うと、1 歩は子について単調でない。項の総当たり（`mono_terms.py`、両方の枠が標準形、状態の加数は子以上）: 6,206,381 対のうち 20,134 対で偽。例は `v = 0`、状態 `0`、子 `ψ_0(Ω_2) < ψ_1(1)` で、小さい方の子が引き金を引いて大きな `H` になる。添字が同じ 1,842,876 対ではすべて真。状態について単調: 単項の大きさ ≤ 5・`v` の大きさ ≤ 3・状態の大きさ ≤ 5 の 6,684,581 対（`mono_terms_5_3_5.log`）、単項 ≤ 6・`v` ≤ 2・状態 ≤ 5 の 6,779,053 対（`mono_terms_6_2_5_M1.log`）、単項 ≤ 5・`v` ≤ 2・状態 ≤ 6 の 42,901,778 対（`mono_terms_5_2_6_M1.log`）ですべて真。このため証明は、変わる子の添字が違う 2 つの枠を、小さい方が葉でない限り比べない。
- 以前の一般形 `HBumpExt`（`V3BumpExt.lean`）: 標準形 `K` とその接頭辞すべてについて `bumpW (K.take k) τ i ≤ bumpW K σ i`。その 1 列の場合は `bumpW_take_le`（`V3DropPres.lean`）で、長い方の行列の落とす補題の結論から証明されている。`M.take x` と `N` の間の `N` の接頭辞は `inv3V3_all` の帰納法では手に入らないので、1 列ずつ落とす鎖は使えない。ここのエンジンは `M.take x` と `M[n]` を直接比べる。
- ファイル: `gen_obase.py` が `obase_head.lean.in`・`obase_tail.lean.in` と `V3AT0S1.lean` の 132〜224 行（`N` での `g` の数える子とその値）から `draft_V3AT0OBase.lean` を生成する。
