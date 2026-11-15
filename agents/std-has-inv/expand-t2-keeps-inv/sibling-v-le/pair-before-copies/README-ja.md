[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-before-copies

`P_0(x) ≠ P_1(x)` である型 `t = 1` の歩で、`M[n]` の写しより前の兄弟の組について `v_N(w) ≤ v_M(w)`（`StepMonoSib1N`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明されている）

## 補題

最後の列 `x` の型が `t = 1` で `P_0(x) ≠ P_1(x)`（`t = 1` の場合 `q ≠ r`）である歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`σ` を `Inv3V3` を持つ `N = M[n]` の付値とする。`u < w` を `N` での `p` の子で、`N` で `SibColU4` の仮定を満たすものとする: その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が数える子ではなく、`w` が「子を持つ bump の子」を持ち、(`w − 1` が `w` に上げられ、かつ `u` が topped) ではない。`w < x` ならば `σ.v w ≤ ρ.v w`。

残り `HQNInputsV3`（この場合のエンジンの入力）から証明されている: `stepMonoSib1N_of_qn`（`V3ASibMonoN.lean`）。証明はすべての列についての主張を与える: すべての `i < x` で `σ.v i ≤ ρ.v i`（`stepMonoV3_t1_qn`）。

Lean: `stepMonoSib1N_of_qn`, `stepMonoV3_t1_qn`, `stepMono_t1_qn`, `t1_chainBm`, `stepMonoV3_t1` (`V3ASibMonoN.lean`); `StepMonoSib1N`, `stepMonoSib1_of_N`, `stepMonoV3_t1_qr` (`V3ASibMono1.lean`); `StepMonoSib1`, `stepMonoSibV3_of_1` (`V3ASibMono0.lean`); `StepMonoSibV3`, `StepMonoV3`, `sib_before_copies` (`V3ASibStep.lean`)

## ツリー

子はない。

依存（子ではない）: [t1-qn-inputs](../../../expand-t1-keeps-inv/t1-qn-inputs/README-ja.md)

## ポイント

- 型: 1 つの歩での、列についての順序保存。`N` と `M` は `x` より前の列が同じで、`x` で `N` の方が小さい。主張は、`x` より前の列の値 `v` が増えないこと。
- 使う場所: `sib_before_copies`。`N` の `w < x` の組 `(u, w)` について、その組は `M` の組であり、増大の場合でなければ `v_N(u) = v_M(u)`。`v_N(w) ≤ v_M(w)` があれば、`M` の比較が `N` に移る。
- 証明の方法。この場合のエンジンは `n` の帰納法である（`WfQnA8.t1_chainB`）。その歩の中で、`N = M[n]` の付値 `σ` は、すべての列 `g < x` で、3 つの領域に分けて分かっている。
  - `g` が依存の集合 `DepX M x false` の外: `σ.v g = ρ.v g`（`hE.2`、`glueZ_v_lt`）。鎖はこれを返す。
  - `g` が依存の集合の中で、悪い呼び出し `B n` の閉包の外: `ζ = gamS μ b_r seed (n − 2)` として `σ.v g = fsD (ρ.v g) ζ`（`hE.2`、`glueZ_v_dep`）。`ρ.v g` には穴があるので `fsD (ρ.v g) ζ < ρ.v g`（`hHole`、`hok_of_holeT`）。
  - `g` が閉包の中: `σ.v g ◁ ρ.v g`（`WfQnA3.engine_t1B`）。したがって `σ.v g < ρ.v g`。
  鎖は 2 番目と 3 番目を `Good3` と根のためだけに使っていた。`V3ASibMonoN.lean` は `WfQnA8.t1_chainB`、`WfQnA9.t1_mainB`、`WfQnA10.t1_main2B`、`WfQnA11.t1_main_structB`、`WfQnA12.t1_main_dropG2B`、`WfQnA18.t1_main_vlocSX3`、`V3Main.qn_carrierV3` を、欄 `∀ g < x, ρN.v g ≤ ρ.v g` を残して繰り返す（スクリプトで作った。証明は、鎖に足した 9 行を除いて同じ）。`N` の付値は 1 つしかないので（`agree_of_cons`）、主張は `Cons` と `Rk` を持つすべての付値で成り立つ。
- 新しい仮定は要らなかった: 仮定は `qn_carrierV3` のもので、`QnInputsV3` の欄である。
- すべての列と、最後の列のすべての型についての主張は、兄弟の補題 `step-mono` である。任意の不変条件については、この補題を使う場所は `KW.sib_before_copies`（`V3ASibKW.lean`）で、歩の単調性は仮定（`KW.StepMonoV3S`）である。
- 同じ主張は、ほかの場合にも、すべての `i < x` について証明済み。
  - `t = 2`（`stepMonoV3_t2`、`V3ASibMono2.lean`）: エンジンは根の比較の手前でこの事実を持っていて（`hoff`: 依存の集合の外では値が等しい。`hdl`: 集合の上では `o` でも `v` でも `σ < ρ`）、根だけを残す。`t2_assembleRootXU`、それを呼ぶ 3 つの補題、`t2_rootV3U` を、結論を替えて繰り返した。
  - `t = 0`（`stepMonoV3_t0`、`V3ASibMono0.lean`）: `N` の値は具体的に書けて（`t0_vals`）、`T0DFU0` が依存の集合の `v` の呼び出しで `σ < ρ` を与える。
  - `t = 1`、`P_0(x) = P_1(x)`（`stepMonoV3_t1_qr`、`V3ASibMono1.lean`）: `QRStepChain.qr_chainV3f_step` は「`g < x` が `DepX M x false` の外なら `v_N(g) = v_M(g)`」を返し、残りの入口 `QrLocStepV3` は集合の上で `DQC η true (ρ.v i) (σ.v i) tS` を与える（`DQC.toDQ`、`DQ.lt`）。`qr_carrier_stepV3` を、結論を替えて繰り返した。
- 測定（`../route.py`、`../route_cap3000.log`、`../resid_route.py`、`../resid_route_cap3000.log`: 大きな 7 集合を除く 79 集合、各集合で最大 3,000 行列、`n = 2, 3`）: `t = 1` で、すべての `i < x` について `v_N(i) ≤ v_M(i)` である歩が 180,306。`t = 1` でこの補題の仮定を満たす組（`q` の両方の場合）は 2,268 で、`v_N(w) < v_M(w)` が 1,080、等しいものが 1,188。失敗 0。
- 2,268 個の組を場合で分けたもの（`../t1_pairs.py`、`../t1_pairs_cap3000.log`、同じ集合と上限。`P_0(x) ≠ P_1(x)` の行列が 69,137、`P_0(x) = P_1(x)` の行列が 21,016）。`P_0(x) ≠ P_1(x)`: 組 1,664。`r < w < x` が 1,580（等しい 878、小さくなる 702）、`w < r` が 84（等しい 26、小さくなる 58）。`P_0(x) = P_1(x)`: 組 604。`r < w < x` が 256（すべて等しい）、`w < r` が 348（等しい 28、小さくなる 320）。どちらの場合も一部の組で `w` の値は実際に小さくなるので、「組は値を保つ」という道は偽である。
