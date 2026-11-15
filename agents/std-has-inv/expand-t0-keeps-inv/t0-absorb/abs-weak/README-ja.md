[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# abs-weak

落とす側の吸収が破れる列で: `M[n]` での `AbsAt` か 2 つの形のどちらか（`T0AbsWeakRes`、`T0AbsWeakRes3`）

状態: 🚨 未証明

## 補題

型 `t = 0` の歩で、`τ` が `T = M.take x` の付値、`n ≥ 2`、`σ` が `N = M[n]` の付値、`i < r` が bump 型の列で落とす側の吸収が破れる（`v(P_1 i)` の加数 `q` で `W_T(i) ≤ q < W_M(i)` なのに `q ◁ W_M(i)` でないものがある）とする。このとき `AbsAt M N i` か `BadAbsShape M N ρ σ i` か `UpgAbsShape M N ρ σ i`。

これは `v` が `x` に依存する列 `i`（`DepX M x false i`）で、弱い道の事実 `WkVA (v_T(i)) (v_M(i))`・`WCSP2 M ρ i (v_T(i))`・`CL M i = []` を前件にして証明すれば足りる（`T0AbsWeakRes3`。`hT0_of_R3` が `HDropInputsV3`・この主張・種の 2 つの残りから `hSeeds` と `hAbsU` を出す）。

Lean: `T0AbsWeakRes`, `AbsDropAt` (`V3AT0Abs.lean`), `T0AbsWeakRes2`, `weak_of_absDrop_fail` (`V3AT0AbsWeak.lean`), `T0AbsWeakRes3`, `bumpW_N_eq_nodep`, `absAt_of_bumpW_eq`, `t0AbsWeakRes2_of3`, `hT0_of_R3` (`V3AT0AbsDep.lean`), `hAbsU_of_seeds_weak`, `hAbsU_of_seeds_weak2` (`V3AT0AbsFin.lean`), `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape` (`V3AbsUpgShape.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 主張は `T0AbsWU` の第 1 欄を、落とす側が破れる列に制限したもの。その欄は 86 集合すべてで失敗 0 と測定されている（親を見よ）。
- 前件が成り立つ回数（`../absorb.py`、100 MB 未満の 79 集合、各 10,000 行列まで、112,654 歩）: 落とす側の吸収が破れる列は 23 個（`n = 2, 3` で 46 件）で、この標本では `t0-seeds` の種の列は 1 つもない。44 件では `AbsAt M N i` が成り立ち `BadAbsShape` も成り立つ。2 件では `AbsAt` が破れ `BadAbsShape` が成り立つ。先行の標本（`../absorb_cap3000.log`）には、`AbsAt` が成り立ち `UpgAbsShape` が成り立つ事例も 2 件ある。79 集合の全行列では、落とす側が破れる種の列が 1 つある（`t0-seeds` の 38 列の行列）。そこでは `AbsAt M N` が成り立つ。
- 多くの件では、破れる加数は `W_N(i)` より小さく、`AbsAt` の窓は空になる: 落とす側が破れていても `AbsAt` は成り立つ。
- 86 集合すべてで、`t = 0` で `AbsAt M N i` が破れるのは 2 件（39 列と 38 列の行列、`n = 2`。`tmp/codex/inv3v3_inputs_full_20261101.jsonl`）。どちらも破れる列 `i` は `g = P_0(r)` の 2 段上: `i` の bump の子が `g` の親。落とす側が破れる最小の行列（37 列）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(15,0,0)`、`i = 32`。
- そういう列で落とす補題の入力が与えるもの。Lean で証明済み（`weak_of_absDrop_fail`）: `HDropInputsV3` の欄 `ab`（`BumpAbsCB2`。`t = 0` では `v(x) = 0` なのでその側条件は成り立つ）には 2 つの選択肢がある。落とす側の吸収か、`i` での `PV2` の弱い道。だから落とす側が破れる所では `WkVA (v_T(i)) (v_M(i))` と `WCSP2 M ρ i (v_T(i))` が成り立ち、`i` は `M` で数える子を持たない（`CL M i = []`: `CntX` のほかの選択肢は `i = x − 1` を要するか、数える子として `x` だけを許し、`x` は `r` の子である）。最後の事実は 2 つの形に共通の 1 欄。形のほかの欄は導けていない。`T0AbsWeakRes2` は `T0AbsWeakRes` にこの 3 つの事実を前件として足したもので、`hAbsU_of_seeds_weak2` は `HDropInputsV3`・`hSeeds`・`T0AbsWeakRes2` から `hAbsU` を証明する。
- 効くのは `v` が `x` に依存する列だけ。Lean で証明済み（`bumpW_N_eq_nodep`・`t0AbsWeakRes2_of3`）: `v(i)` が `x` に依存しない（`¬ DepX M x false i`）なら、`i` の bump の子の下の `o` はどれも `x` に依存せず、`i = g` のときは列 `r` が `g` の bump の子でないので写しの根の項は `0`。だから `W_N(i) = W_M(i)` で、`AbsAt` の窓 `[W_N, W_M)` は空。bump 型で `DepX M x false i` の列では構造が分かっている（`dv_shape`、`V3StructT1.lean`）: `v(P_1 i)` は `x` に依存せず、`i` の最後の子 `j` が bump の子で、`j` の最後の子 `k` の `o` が `x` に依存し、bump の子の下のほかの列は依存しない。
- 測定（`weak_dep.py`、100 MB 未満の 79 集合、各 10,000 行列まで、534,616 行列、112,654 歩、`n = 2, 3`。ログ `weak_dep_cap10000.log`）: 落とす側の吸収が破れる列を持つ歩は 23、事例は 46 件。46 件すべてで `W_N(i) ≠ W_M(i)` かつ `v_N(i) ≠ v_M(i)`（測定した破れる列はどれも `v` が `x` に依存する）で、`T0AbsWeakRes3` の結論が成り立つ: `AbsAt` かつ `BadAbsShape` が 44 件、`AbsAt` でなく `BadAbsShape` が 2 件（38 列の行列 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,2,0)(12,2,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,2,0)(15,0,0)`、`n = 2`、`i = 33`、`r = 36`）。
- 未証明のまま残した理由。前件は値についての主張: `v(P_1 i)` の加数 `q` で、`q ◁ W_M(i)` でないのに `W_M(i)` に吸収されるもの。2 つの形は 36 列の行列のまわりの族での測定で見つけたもの（`WfAbsWEta.lean`）で、落とす補題の入力にも構造の補題にも、そういう加数を `P_0(i) = P_1(i)` やその親の数える子と結びつけるものがない。落とす側の同じ主張は [drop-keeps-inv](../../../drop-keeps-inv/README-ja.md) の欄 `ab` で、そこでは入力である。
- 調べていないこと: `AbsAt M N i` が破れるとき、これらの列で形のどちらかが成り立つ理由。測定した事例では、落とす側が破れる列のほとんどで `BadAbsShape` が成り立つ。`AbsAt M N i` が成り立つときもそうである。
