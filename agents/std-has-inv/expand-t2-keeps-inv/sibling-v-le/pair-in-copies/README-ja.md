[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-in-copies

型 `t = 1` の歩で、`M[n]` の写しに届く兄弟の組について `v_N(w) ≤ v_N(u)`（`SibCopyU1`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明されている）

## 補題

最後の列 `x` の型が `t = 1` で、`SibColW M ρ` を持つ歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`σ` を `Inv3V3` を持つ `N = M[n]` の付値とする。`u < w` を `N` での `p` の子で、`N` で `SibColU4` の仮定を満たすものとする: その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が数える子ではなく、`w` が「子を持つ bump の子」を持ち、(`w − 1` が `w` に上げられ、かつ `u` が topped) ではない。`x ≤ w` ならば `σ.v w ≤ σ.v u`。

`StepMonoSib1` から証明されている: `sibCopyU1_of_mono`（`V3ASibCopy1.lean`）。`StepMonoSib1` はほかの残りから出る（`stepMonoSib1_of_N`、`stepMonoSib1N_of_qn`: 兄弟の `pair-before-copies` と、場合 `P_0(x) = P_1(x)`）。

Lean: `sibCopyU1_of_mono`, `sibCopy_t1_step`, `sibColW_expand_t1`, `copy_vals_t1`, `v_stable_of_read`, `gexp_take_prev` (`V3ASibCopy1.lean`); `SibCopyU1`, `sibCopyU12_of_1`, `sibCopy_t2_step`, `sibColW_expand_t2` (`V3ASibCopy2.lean`); `SibCopyU12`, `sibCopyU4_of_12`, `sibCopy_t0` (`V3ASibCopy0.lean`); `SibCopyU4`, `SibCopyV3`, `sibStepV3_of_U4` (`V3ASibStep.lean`)

## ツリー

子はない。

依存（子ではない）: [pair-before-copies](../pair-before-copies/README-ja.md)、[frame-holds](../../../frame-holds/README-ja.md)、[drop-keeps-inv](../../../drop-keeps-inv/README-ja.md)、[t1-qr-inputs](../../../expand-t1-keeps-inv/t1-qr-inputs/README-ja.md)、[t1-qn-inputs](../../../expand-t1-keeps-inv/t1-qn-inputs/README-ja.md)

## ポイント

- `x ≤ w` は、`w` が悪い部分の写し `1, …, n − 1` の列であること（`N = M.take r ++ B_0 ++ … ++ B_{n−1}`、`B_0 = M[r..x)`、`x = r + L`）。
- 測定（`../route.py`、`../route_cap3000.log`、大きな 7 集合を除く 79 集合、各集合で最大 3,000 行列、`n = 2, 3`、`P = M[n − 1]`。失敗 0）。`w` が写しの根である組: `t = 0` だけ（1,410）。そこでは `u = w − L`、`v_N(w) = v_P(w − L)`、`v_P(u) ≤ v_N(u)`。`w` が写しの中にある組: `t = 0` が 900、`t = 1` が 2,660、`t = 2` が 792。そのすべてで `u ≥ x` であり、`(u − L, w − L)` は `P` の隣り合う同じ列の組である。
- `t = 0` では証明済み（`sibCopy_t0`。`x ≤ w` の隣り合う同じ列の組すべてについて）: `N` の値は具体的に書ける（`t0_vals`、`V3T0V.lean`）: 写し `k < n − 1` では `σ.v (r + kL + q) = ρ.v (r + q)`。最後の写しでは `σ.v (r + (n − 1)L + q) = ρ′.v (r + q)`。`ρ′` は `M.take x` の付値。写しの列の下の組は、`children_copy0` と `col_copy0`（`V3T0S.lean`）から、`M` の組（`k < n − 1`）か `M.take x` の組（`k = n − 1`）のシフトである。比較は `SibColW M` か `sibColW_prefix` から出る。写しの根の組（`children_g0`）では `v_N(w) ∈ {ρ.v r, ρ′.v r}`、`v_N(u) = ρ.v r` で、`ρ′.v r ≤ ρ.v r` は最後の列を除く補題。
- `t = 2` では証明済み（`sibCopy_t2_step`、`sibColW_expand_t2`。`n` についての帰納法）。`P = M[n − 1]` として: 写しの根 `x` の行 2 は 0 なので、この補題の組の `w` にはならない。`x < w` の組は、`P` の組 `(u′, w′)` を `L` だけシフトしたもの（`children_shift2`、`copyP_not_child2`）で、`P` で同じ列、同じガードを持つ（`col_copy2`、`P` の `SibDec`、`le1_window`）。写しの事実（`copy_facts_gexp`。`t2CopyResV3`、`t2GuardKids_gexp`、`t2RootKids_gexp` から）は、ガードつきの列で `v_N(i + L) = shf V V′ (v_P(i))`、ほかの列で `v_N(i + L) = v_P(i)` を与える。`P` の比較から `shf_lt_shf` で主張が出る。`P` の比較は、`n = 2` では `sibColW_prefix`、`n ≥ 3` では帰納法の仮定（`P` の `Inv3V3` は `expOutV3S_2` から）。
- `t = 1` では証明済み（`sibCopy_t1_step`、`sibColW_expand_t1`。`n` についての帰納法）。`StepMonoSib1` を仮定する（`n ≥ 3` のとき `P = M[n − 1]` の比較に要る）。写しの列の値は `P` の値である: `a < (n − 1)L` で `σ(r + L + a) = ρP(r + a)`（`copy_vals_t1`）。その証明: `x` より前は `σ`、`x` 以後は `ρP` をシフトした付値は、写しの列の等式を満たす（貼り合わせた付値についての `cons_copy`、次に `oRhs_congr`・`vRhs_congr`。写しの列が読むのは、写しの列か `r` 以前の列である。`par1_copy`、`par1_root`、`upg_copy`、`upg_root`、`children_shift` から）。`agree_of_eqs` でそれが `σ` と一致する。写しが読む `r` 以前の列の `v` は `N` と `P` で同じである: `P_1(d)` として、または `d` の祖先の上げの先として読まれる列は、`d` を含むどの接頭辞でも `v` を保つ（`v_stable_of_read`: `chg_struct` から、変わる `v` は `P_1` の子を持たない。`no_anc_upg`）。そして `P` は `N` の接頭辞である（`gexp_take_prev`）。`x < w` の組は、`P` の同じ列の組のシフトである（`parP_ge`、`children_shift`、`col_copy`）。`w` が写しの根 `x` である組はない: `u` と `x` が `M` で `q` の隣り合う子になり、`M` の `SibDec` が `e1(r) < e1(x)` と矛盾する。
- 仮定 `SibColW M ρ` と文脈が使えるのは、この補題が 2 つの不変条件を合わせた帰納法（`inv3V3_sib_all`、`V3ASibCarry.lean`）の中で使われるからである。
- 写しの 3 つの歩が読むのは、不変条件の `Cons`・`Good3`・`Rk`、落とす補題からの `v′(i) ≤ v(i)`、不変条件が接頭辞に移ること、`t = 2` での境界の事実 `T2CopyResE` だけである。`V3ASibKW.lean` で任意の不変条件について述べてある（`KW.sibCopy_t0`、`KW.sibCopy_t1_step`、`KW.sibCopy_t2_step`）。理由は親を見る（今の `Inv3V3` はある標準形で成り立たない）。
