[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-mono

`r` より前の bump 型の列の bump の項は `M.take x` から `M[n]` で減らない（`T0BumpMono`）

状態: 🚨 未証明

## 補題

型 `t = 0` の歩で、`T = M.take x` の付値 `τ`、`n ≥ 2`、`N = M[n]` の付値 `σ`、bump 型の列 `i < r`（行 1・2 が 0 でない）について: `W_T(i) ≤ W_N(i)`。ここで `W(i) = bumpW = ω^(1 + i の bump の項)`。

`T` は `N` の接頭辞 `N.take x` である。

Lean: `T0BumpMono` (`V3T0AbW.lean`), `bumpW_prefix_le`, `t0_mono_seedG`, `t0_mono_seedP` (`V3AT0SeedMono.lean`), `T0OMonoDep`, `t0BumpMono_of_oMono` (`V3AT0BumpMono.lean`), `step_mono_state`, `step_mono_child`, `step_mono_leaf` (`V3AT0StepMono.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 失敗 0 と測定（`../absorb.py`、100 MB 未満の 79 集合、各 10,000 行列まで、112,654 歩、`n = 2, 3`。ログ `../absorb_cap10000.log`）: 列の事例 2,449,888 件。1,224,944 列のうち 139,315 列で `W_T(i) ≠ W_M(i)`。
- [t0-seeds](../../t0-seeds/README-ja.md) の 2 つの種の列では、未証明の補題なしで Lean で証明済み: `r` が bump の子であるときの `g`（`t0_mono_seedG`）、`g` が bump の子であるときの `p`（`t0_mono_seedP`）。そこでは bump の子の下の値が `x` に依存する列を通らない。
- 一般の道具（`bumpW_prefix_le`）: 接頭辞 `N.take k`（付値 `τ`）と `N`（付値 `σ`）について、`i` の bump の子の子 `e < k` で `τ.o e ≤ σ.o e` であり、bump の子の下の値 `σ.o e` が標準形なら、`bumpW (N.take k) τ i ≤ bumpW N σ i`。
- Lean で証明した帰着（`t0BumpMono_of_oMono`）: `T0BumpMono` は `T0OMonoDep` から出る: `o` が `x` に依存する `e < r`（`DepX M x true e`）ごとに、`o_T(e) ≤ o_N(e)` かつ `o_N(e)` は標準形。ほかの列は分かっている: `r` より前で依存しない列は `o_N = o_M ≥ o_T`。最初の写しでは `o_N(r) = omid ≥ o_T(r)`、`o_N(r + q) = o_M(r + q) ≥ o_T(r + q)`。
- `T0OMonoDep` は失敗 0 と測定（`../omono.py`、同じ 16 集合）: `o` が `T`・`M`・`N` で異なる列 `e < r` の事例 231,626 件すべてで `o_T(e) ≤ o_N(e)`。`v_T(e) ≤ v_N(e)` も 45,542 件で成り立つ。
- 避けるべき循環: `T0OMonoDep` は依存する列について「`o_N(e)` は標準形」を含む。既存のエンジン（`t0_otdG2U`）はこれを `hAbsU` を入力にして証明している。`T0OMonoDep` の証明はそれらを呼べない。依存に沿った帰納法を自前で回し（標準形・`◁`・`o_T ≤ o_N` を同時に）、bump 型の列での吸収は順位の低い列から出す必要がある。
- 道（未着手。計画であり、どの段も確かめていない）: `T0OMonoDep` をエンジンの後で証明するのでなく、エンジンの中で証明する。依存のエンジン `t0_dep_lhdU`・`t0_dep_otSU0`（`V3T0DepAbsU.lean`・`V3T0DepAbsUOT.lean`）を写し、2 か所を変える: 各呼び出しでの主張に `τ.o i ≤ σ.o i`・`τ.v i ≤ σ.v i` を足す。入力 `hAbsX`（すべての列について一度に、`AbsAt M N i` か悪い列）を落とす側の形（`AbsDropAt M x ρ τ i` か悪い列）に替える。すると bump 型の列 `i` では、`i` の bump の子の下の、順位の低い呼び出しでの主張を使って、`absAt_of_drop_mono` と `bumpW_prefix_le` から `AbsAt M N i` が出る。新しい単調性の場合分けは `DepX` の構成子ごとに:
  - `ochild` で子が `r`（`g` での基）: `o_T(g) = ψ_{v(g)}(spArg(B, o_T(r)))`、`o_N(g) = ψ_{v(g)}(spArg(spArg(B, omid·m), o_T(r)))`（`t0_S1_core`、`V3AT0S1.lean`）なので、`spArg` の 1 段が状態について単調であることが要る
  - `ochild` で子が `c < r`: 変わるのは最後の数える子だけ。`v(c)` が `x` に依存しなければ、`o(c)` の 2 つの値は添字が同じで、添字が等しいときに 1 段が子について単調であることが要る。`v(c)` が `x` に依存するなら、`c` は数える子を持たず、両側で `o(c) = ψ_{v(c)}(0)`、引き金を引かない葉
  - `ov`: 両側で `o(i) = ψ_{v(i)}(0)`
  - `vpar`・`vupg`: `add` は両方の引数について単調。`vupg` では `v(k)` の最後の加数は `k` の bump の項（`last_v_bumpW`、`V3ExpT1L.lean`）
  - `vbump`: `bumpW_prefix_le`
- この道の 3 つの項の補題は Lean で証明済み（`V3AT0StepMono.lean`）: 1 段は状態について単調（`step_mono_state`。大きい方の状態と子が標準形のとき）、添字が等しい子について単調（`step_mono_child`）、葉の子の添字について単調（`step_mono_leaf`）。
- 1 段についての 2 つの主張の、項の総当たり。Lean の証明より前に行った（`mono_terms.py`、両方の枠が標準形、状態の加数は子以上）:
  - 状態についての単調性: 大きさ 5 以下の単項・大きさ 3 以下の `v`・大きさ 5 以下の状態の 6,684,581 組すべてで成り立つ（`mono_terms_5_3_5.log`）。単項 6 以下・`v` 2 以下・状態 5 以下の 6,779,053 組（`mono_terms_6_2_5_M1.log`）、単項 5 以下・`v` 2 以下・状態 6 以下の 42,901,778 組（`mono_terms_5_2_6_M1.log`）でもすべて成り立つ
  - 子についての単調性: 一般には偽（6,206,381 組のうち 20,134 組。例: `v = 0`、状態 `0`、子 `ψ_0(Ω_2) < ψ_1(1)`。小さい方の子が引き金を引き、より大きい `H` になる）。添字が等しい 1,842,876 組ではすべて成り立つ
  - 作業の規則が求める大きさ 8〜9 には届いていない
- 以前の一般の形 `HBumpExt`（`V3BumpExt.lean`）: すべての標準形 `K` とすべての接頭辞で `bumpW (K.take k) τ i ≤ bumpW K σ i`。その 1 列の場合が `bumpW_take_le`（`V3DropPres.lean`）で、長い方の行列の落とす補題の結論から証明されている。`M.take x` と `N` の間の `N` の接頭辞は `inv3V3_all` の帰納法では使えないので、1 列落としの鎖は使えない。
