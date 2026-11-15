[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-in-copies

型 `t = 1` または `t = 2` の歩で、`M[n]` の写しに届く兄弟の組について `v_N(w) ≤ v_N(u)`（`SibCopyU12`）

状態: 🚨 未証明

## 補題

最後の列 `x` の型が `t = 1` または `t = 2` で、`SibColW M ρ` を持つ歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`σ` を `Inv3V3` を持つ `N = M[n]` の付値とする。`u < w` を `N` での `p` の子で、`N` で `SibColU4` の仮定を満たすものとする: その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が数える子ではなく、`w` が「子を持つ bump の子」を持ち、(`w − 1` が `w` に上げられ、かつ `u` が topped) ではない。`x ≤ w` ならば `σ.v w ≤ σ.v u`。

Lean: `SibCopyU12`, `sibCopyU4_of_12`, `sibCopy_t0` (`V3ASibCopy0.lean`); `SibCopyU4`, `SibCopyV3`, `sibStepV3_of_U4` (`V3ASibStep.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- `x ≤ w` は、`w` が悪い部分の写し `1, …, n − 1` の列であること（`N = M.take r ++ B_0 ++ … ++ B_{n−1}`、`B_0 = M[r..x)`、`x = r + L`）。
- 測定（`../route.py`、`../route_cap3000.log`、大きな 7 集合を除く 79 集合、各集合で最大 3,000 行列、`n = 2, 3`、`P = M[n − 1]`。失敗 0）。`w` が写しの根である組: `t = 0` だけ（1,410）。そこでは `u = w − L`、`v_N(w) = v_P(w − L)`、`v_P(u) ≤ v_N(u)`。`w` が写しの中にある組: `t = 0` が 900、`t = 1` が 2,660、`t = 2` が 792。そのすべてで `u ≥ x` であり、`(u − L, w − L)` は `P` の隣り合う同じ列の組である。
- `t = 0` では証明済み（`sibCopy_t0`。`x ≤ w` の隣り合う同じ列の組すべてについて）: `N` の値は具体的に書ける（`t0_vals`、`V3T0V.lean`）: 写し `k < n − 1` では `σ.v (r + kL + q) = ρ.v (r + q)`。最後の写しでは `σ.v (r + (n − 1)L + q) = ρ′.v (r + q)`。`ρ′` は `M.take x` の付値。写しの列の下の組は、`children_copy0` と `col_copy0`（`V3T0S.lean`）から、`M` の組（`k < n − 1`）か `M.take x` の組（`k = n − 1`）のシフトである。比較は `SibColW M` か `sibColW_prefix` から出る。写しの根の組（`children_g0`）では `v_N(w) ∈ {ρ.v r, ρ′.v r}`、`v_N(u) = ρ.v r` で、`ρ′.v r ≤ ρ.v r` は最後の列を除く補題。
- `t = 1, 2` の見込みの証明。Lean では書いていない。
  - `t = 2`: 写しの根の行 2 は 0 なので、この補題の組の `w` にはならない。`w` が写しの中にあるとき、写しの事実は、ガードつきの列で `v_N(i + L) = shf V V′ (v_P(i))`、ほかの列で `v_N(i + L) = v_P(i)` を与える（`CopyFacts`、`copy_facts`、`V3ExpT2CF.lean`）。`P` の比較（`n` についての帰納法: `n = 2` では `P` は `M.take x`、それ以外では `M` の展開）と `shf` の単調性から主張が出る。`n − 1 ≥ 2` での `P` の兄弟の比較は、`n − 1` でのこの補題と `../pair-before-copies` を要る。したがって証明は `n` についての帰納法になる。
  - `t = 1`: 同じ計画を `V3ExpT1A.lean` の写しの補題（`agree_copy`）で行う。未検討。
- `t = 2` の材料。ソースで読んだだけで、まだ使っていない。`shf` は `V` 以上の標準形の項の上で狭義単調（`shf_lt_shf`、`V3Subst.lean`）。`M[n − 1]` に対する `M[n]` の `CopyFacts` は `copy_facts_gexp`（`V3ExpT2CG.lean`）。その仮定は `V3PSeedSVG.lean` のように作る: `t2CopyResAll_holds`（`T2GuardVal`、`T2Base`、`V′` についての 2 つの事実を与える）、`t2GuardKids_gexp`、`t2RootKids_gexp`。写しの列の子は、子をシフトしたもの（`bump_copy_facts_gexp`）。調べていないもの: 写しの列の親、写しの列、`N` で同じ列を持つ 2 つの兄弟のガードが同じであること。
- `t = 1` の材料。場合 `q = r` では、鎖は依存の集合の外での `v` の等しさを返す（`../pair-before-copies` を見る）。写しの構造は `V3Copy1.lean` から `V3Copy5.lean` にある（`col_copy`、`par1_copy`、`upg_copy`、`isUpg_copy`、`topped_copy`、`cons_copy`）。写しの中の値が `P` の値をシフトしたものであることは、鎖の中で、貼り合わせた付値（`glueZ`、`shiftV`。`E1_M`、`WfQnL5.lean`）を通して使われていて、外に出ていない。
- 仮定 `SibColW M ρ` と文脈が使えるのは、この補題が 2 つの不変条件を合わせた帰納法（`inv3V3_sib_all`、`V3ASibCarry.lean`）の中で使われるからである。
