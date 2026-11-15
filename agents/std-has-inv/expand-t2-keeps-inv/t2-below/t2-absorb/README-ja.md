[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-absorb

`t = 2` の吸収の入力、`bnd = x`。bump の項が下がる列で（`T2BelowAbsAtW`）

状態: 🚨 未証明

## 補題

型 `t = 2` の歩で、`n ≥ 2`、`t2-below` と同じ `N = M[n]` の付値 `σ` について。`v_N(r) = v_M(r)`、種 `r` での事実（`SeedFacts`）、`q` の事実は仮定として与えられる。`W_M(i) = bumpW M ρ i`、`W_N(i) = bumpW N σ i` と書く（`v(i)` の加数 `ω^(1 + bump の項)`）。

- 行 1 と行 2 が 0 でなく `W_N(i) < W_M(i)` である列 `i < x` のすべてで: `AbsAt M N ρ σ i`、または `BadAbsShape M N ρ σ i`、または `UpgAbsShape M N ρ σ i`。`AbsAt` は、`v(P_1(i))` の加数 `t` で `ψ_0(2) ≤ t` かつ `W_N(i) ≤ t < W_M(i)` であるものがすべて `t ◁ W_M(i)` を満たすこと
- `NotBumpKidX M N x ρ σ`: 悪い形の列 `i < x` で吸収が破れるなら、`m = P_0(i)` は bump の子でない

Lean: `T2BelowAbsAtW`, `absAt_of_not_lt`, `t2Below_of_seedE_absW` (`V3ABlwAbs.lean`)。以前の形 `T2BelowAbsAt` (`V3ABlwSplit.lean`)。`AbsAt`, `BadAbsShape` (`WfAbsWEta.lean`), `UpgAbsShape`, `AbsWNxU`, `NotBumpKidXU` (`V3AbsUpgShape.lean`), `NotBumpKidX` (`WfT2X3.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 形 `T2BelowAbsAt`（bump 型のすべての列 `i < x` での `AbsWNxU` と `NotBumpKidXU`）はこの形から出る（`t2BelowAbsAt_of_W`）: `W_N(i)` が `W_M(i)` より小さくない列では、`AbsAt` が述べる加数がない（`absAt_of_not_lt`）。`NotBumpKidXU` は `NotBumpKidX` から出る（`notBumpKidXU_of`）。
- 測定（`../probe_abs.py`、`../abs_small_cap6000.log`。100 MB 未満の 79 集合、各集合から 6000 行列を抽出、`n = 2, 3`）: bump 型の列 `i < x` が 4,799,784 件。
  - `W_N(i) = W_M(i)` が 4,328,994 件、`W_N(i) < W_M(i)` が 470,790 件、`W_N(i) > W_M(i)` は 0 件。
  - 470,790 件のうち、470,032 件では `v(P_1(i))` の加数が `[W_N(i), W_M(i))` に 1 つもなく、`AbsAt` は確かめるものなしに成り立つ。110 件ではそのような加数があり、すべて `◁` を満たす（qn の場合の `i = q` で 36 件、qr の場合の `r` の行 0 での真の祖先で 74 件）。648 件で `AbsAt` が破れる。
  - 破れる 648 件はすべて qr の場合で、`i` は `r` の行 0 での真の祖先である。647 件は `BadAbsShape`、1 件は `UpgAbsShape`。そのすべてで `NotBumpKidXU` は成り立つ。見つかった最小の行列は 36 列（`BadAbsShape`）と 42 列（`UpgAbsShape`）で、ログにある。
  - sv・qn・C1・C2 の場合には吸収は一度も破れない（2,463,786 列で 0 件）。そこでは `NotBumpKidX` に該当する件がない。
  - 大きい 7 集合（各 20000 行列を抽出、`../fields_big_cap20000.log`）では、どの列でも吸収は破れない。
- `W` が下がる列（`../probe_abs2.py`、`../abs2_small_cap6000.log`）で、`v(P_1(i))` の加数 `t ≥ ψ_0(2)` を見ると: 356,552 件ではすべて `≥ W_M(i)`。113,480 件では `W_N(i)` より小さいものがあり、`[W_N(i), W_M(i))` には 1 つもない。758 件では `[W_N(i), W_M(i))` に 1 つある（qn 36 件、qr 722 件）。
- `M` の不変条件ではない: 「`v(P_1(i))` の加数 `t ≥ ψ_0(2)` に `W_M(i)` より小さいものはない」は、測定した歩の bump 型の列 `i < x` 2,399,892 個のうち 144,864 個で破れる。
- `t = 0` での同じ組（`bnd = r`）は補題 `expand-t0-keeps-inv/t0-absorb` である。
- 以前の偽の形（Lean のソースに記録がある）: `AbsWN M M[n]`（36 列の行列、`WfAbsWCex.not_absAt`）と、選択肢 `UpgAbsShape` のない `AbsWNx`（41 列の行列、`V3T2AbsXFalse.lean`）。
- 証明は試していない。証明がすべきこと: `N` で bump の項が変わる列 `i < x` を記述する（測定した位置: `q`、`q` の行 0 での祖先、そのほかの列）。そして、上の形を除いて `v(P_1(i))` の加数が `[W_N(i), W_M(i))` に入らないことを示す。
