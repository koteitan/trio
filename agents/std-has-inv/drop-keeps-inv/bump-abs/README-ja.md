[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-abs

変わる bump の項で、`ε_0` 以上かつ葉の bump の子が消える場合を除いて、`v(P_1 i)` の加数は `◁` で吸収される、または弱い道が成り立つ（`HBumpAbs`）

状態: 🚨 未証明

## 補題

`M` を `Inv3V3 M ρ rk` を満たす標準形（`≠ SRO`、長さ `≥ 2`）、`x` をその最後の列とする。このとき `BumpAbsR M x ρ` が成り立つ。すなわち、`M.take x` のすべての付値 `σ′`（`Cons`）と、行 1・行 2 が 0 でない列 `i` で

- `i` の bump の子で `x` をただ 1 つの子に持つものがない（`v(x) = 0` の場合を除く）
- `i` で最後の列を除く補題が強い道を通る（`StrongG M x ρ i`）、または `x` の親が bump の子でない、または `v(x) = 0`
- 「`x` が `i` の bump の子で、`M.take x`（`σ′`）での `i` の bump の項がすべて `M` でのものと同じ」ではない
- `M` での `i` の bump の項 `W` が `ε_0` 未満でない

を満たすものについて、次のどちらかが成り立つ。`W = bumpW M ρ i` を `M` での `i` の bump の項、`W′ = bumpW (M.take x) σ′ i` を `M.take x` での bump の項とする。

- 強い場合: `v(P_1 i)` の加数 `r` で、`r < W` かつ `r < W′` でないものは、すべて `r ◁ W`。
- 弱い道: `WkVA (σ′.v i) (ρ.v i)`（`1 ≤ σ′.v i < ρ.v i`、標準形）、`WCSP2 M ρ i (σ′.v i)`、`CntX M ρ i`。

`bumpAbsCB2_of_R` で、これから入力 `ab`（`BumpAbsCB2`。最後の 2 つの条件のない同じ主張）が出る。

Lean: `HBumpAbs`, `BumpAbsR`, `bumpAbsCB2_of_R`, `bumpAbs_lost` (`V3ADrDrop.lean`), `BumpAbsCB2` (`WfSdH4.lean`), `StrongG`, `XParNB`, `bumpW` (`V3BumpDrop.lean`), `CntX` (`V3DropMain.lean`), `WCSP2` (`WfDrE1.lean`), `lhd_omega_succ`, `single_between` (`V3T2Q.lean`), `lhd_lt_small` (`V3DropAsm.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 接いだ族で（2026-11-17。`agents/std-has-inv/probe_others_graft.py` を通した `../probe_ab.py`、`dropleaves_graft.log`）: 8,421 件、そのうち 2,082 件が弱い道（`v′(i)` が `⊴ v(i)` でない。`x` は bump 子の下か子）、残りは強い形。この probe は分類するだけで失敗の数を持たない。この補題が与える落とす補題の入力 `ab` は、そこで失敗 0（`drop_inputs_graft.log`）。
- 使う場所: 1 か所。`bump_relBI`（`WfSdP2.lean` の `bump_relB2` の写し）で、`v` が変わる bump 型の列 `i < x` での `v` の段の強い場合、bump の項が `ε_0` 未満でないとき。`σ′ = ρ′`、ガードは `StrongG` で呼ぶ。`ε_0` 未満では吸収は自動的に成り立つ（`lhd_lt_small`）。
- 証明済み: `W < ε_0` の場合。より小さい標準形の項はすべて `◁ W`（`lhd_lt_small`）。
- 証明済み（`bumpAbs_lost`）: `x` が `i` の bump の子で、`i` のそれより前の bump の項が変わらない場合。`x` は子を持たないので、その bump の項は `1`。`i` の bump の項は `M` で `W = ω^(S+1)`、`M.take x` で `W′ = ω^S`。`ω^S ≤ r < ω^(S+1)` の加数 `r` は `ω^S` であり（`single_between`）、`ω^S ◁ ω^(S+1)`（`lhd_omega_succ`）。
- 主張は使い方より広い。すべての `σ′` とすべての `i`（`σ′` が任意になる `i ≥ x` も）について言い、「`x` の親が bump の子でない」と `v(x) = 0` のガードを持つが、今の最後の列を除く補題はこれらを使わない。帰納法には `σ′ = ρ′`・`i < x`・`ChgX M x false i`・`StrongG` の形で足りる。しかしこれで残りを置き換えることはできない。`DropInputsV3` の欄 `ab` は元の形のまま作らなければならず（ほかのファイルが欄を直接使う。例: `V3AT0S2W.lean`）、`v′(i) ⊴ v(i)` のとき最後の列を除く補題の結論から吸収は出ない。
- 事例には `W′ ≠ W` が要る（`r < W` で `r < W′` でない加数 `r`）。
- 元の形での実測（`probe_inputs.py`。100 MB 未満の 79 集合のそれぞれから最大 3,000 個の無作為な標本、195,821 行列。例外 0）: ガードを通る組 `(M, i)` は 3,796,711 個。そのうち上のような加数 `r` を持つのは 5,085 個。強い場合 4,292、弱い道 793。`x` の型ごとでは `t = 2` が 2,718、`t = 1` が 2,347、`t = 0` が 20。`i = x` の事例はない。
- `i < x` の事例の分類（`probe_ab.py`。同じ標本。ログ `log_ab_cap3000.txt`）: 数はこの一覧の最後を見る。
- 以前に見つかった偽の形（`V3BumpDrop.lean`・`WfSdH4.lean` のコメント）: `W` より小さいすべての加数 `r ≥ ω^2` についての吸収（`BumpAbsS`。T0Ext で偽。`r = ω^2` が `W′ = Ω_1` に吸収される）。ガードのない形（`x` でのつぶれが上げを通って弱く `v(i)` に届く）。`WCSP2` の代わりに `WCSP` を使う弱い道（graftE で偽）。
- 以前の測定: `tmp/wf/WfSdH/abcb2.py`。
- 数（79 集合。`i < x` の事例は 5,085 件）。`x` が `i` の bump の子で、それより前の bump の項が変わらないのは 2,191 件（証明済みの場合。すべて強い場合）。この場合の外の事例は 2,894 件: 強い場合 2,101、弱い道 793。`x` が `i` の bump の子より下にあるのは 2,880 件、bump の子の子なのは 9 件、bump の子で前の bump の項が変わるのは 5 件、そのほかの位置は 0 件。ガード `StrongG` が成り立たない事例は 0 件。
- `ε_0` についての数（`probe_small.py`。79 集合。ログ `log_small_cap1000.txt`）。葉の bump の子が消える場合の外で、`W < ε_0` の事例は 1 件（証明済み）。残り `BumpAbsR` の事例は 991 件: 強い場合 696、弱い道 295。
