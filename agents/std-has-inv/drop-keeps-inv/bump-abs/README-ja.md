[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-abs

変わる bump の項で、`v(P_1 i)` の加数は `◁` で吸収される、または弱い道が成り立つ（`HBumpAbs`）

状態: 🚨 未証明

## 補題

`M` を `Inv3V3 M ρ rk` を満たす標準形（`≠ SRO`、長さ `≥ 2`）、`x` をその最後の列とする。このとき `BumpAbsCB2 M x ρ` が成り立つ。すなわち、`M.take x` のすべての付値 `σ′`（`Cons`）と、行 1・行 2 が 0 でない列 `i` で

- `i` の bump の子で `x` をただ 1 つの子に持つものがない（`v(x) = 0` の場合を除く）
- `i` で最後の列を除く補題が強い道を通る（`StrongG M x ρ i`）、または `x` の親が bump の子でない、または `v(x) = 0`

を満たすものについて、次のどちらかが成り立つ。`W = bumpW M ρ i` を `M` での `i` の bump の項、`W′ = bumpW (M.take x) σ′ i` を `M.take x` での bump の項とする。

- 強い場合: `v(P_1 i)` の加数 `r` で、`r < W` かつ `r < W′` でないものは、すべて `r ◁ W`。
- 弱い道: `WkVA (σ′.v i) (ρ.v i)`（`1 ≤ σ′.v i < ρ.v i`、標準形）、`WCSP2 M ρ i (σ′.v i)`、`CntX M ρ i`。

Lean: `HBumpAbs` (`V3ADrDrop.lean`), `BumpAbsCB2` (`WfSdH4.lean`), `StrongG`, `XParNB`, `bumpW` (`V3BumpDrop.lean`), `CntX` (`V3DropMain.lean`), `WCSP2` (`WfDrE1.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 使う場所: 1 か所。`bump_relB2`（`WfSdP2.lean`）で、`v` が変わる bump 型の列 `i < x` での `v` の段の強い場合、bump の項が `ε_0` 未満でないとき。`σ′ = ρ′`、ガードは `StrongG` で呼ぶ。`ε_0` 未満では吸収は自動的に成り立つ（`lhd_lt_small`）。
- 主張はこの使い方より広い。すべての `σ′` とすべての `i`（`σ′` が任意になる `i ≥ x` も）について言い、「`x` の親が bump の子でない」と `v(x) = 0` のガードを持つが、今の最後の列を除く補題はこれらを使わない。帰納法には `σ′ = ρ′`・`i < x`・`ChgX M x false i`・`StrongG` の形で足りる。しかしこれで残りを置き換えることはできない。`DropInputsV3` の欄 `ab` は元の形のまま作らなければならず（ほかのファイルが欄を直接使う。例: `V3AT0S2W.lean`）、`v′(i) ⊴ v(i)` のとき最後の列を除く補題の結論から吸収は出ない。
- 事例には `W′ ≠ W` が要る（`r < W` で `r < W′` でない加数 `r`）。
- 実測（`probe_inputs.py`。100 MB 未満の 79 集合のそれぞれから最大 3,000 個の無作為な標本、195,821 行列。例外 0）: ガードを通る組 `(M, i)` は 3,796,711 個。そのうち上のような加数 `r` を持つのは 5,085 個。強い場合 4,292、弱い道 793。`x` の型ごとでは `t = 2` が 2,718、`t = 1` が 2,347、`t = 0` が 20。`i = x` の事例はない。
- 以前に見つかった偽の形（`V3BumpDrop.lean`・`WfSdH4.lean` のコメント）: `W` より小さいすべての加数 `r ≥ ω^2` についての吸収（`BumpAbsS`。T0Ext で偽。`r = ω^2` が `W′ = Ω_1` に吸収される）。ガードのない形（`x` でのつぶれが上げを通って弱く `v(i)` に届く）。`WCSP2` の代わりに `WCSP` を使う弱い道（graftE で偽）。
- 以前の測定: `tmp/wf/WfSdH/abcb2.py`。
