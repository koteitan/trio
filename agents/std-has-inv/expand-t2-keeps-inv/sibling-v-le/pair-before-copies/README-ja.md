[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-before-copies

`P_0(x) ≠ P_1(x)` である型 `t = 1` の歩で、`M[n]` の写しより前の兄弟の組について `v_N(w) ≤ v_M(w)`（`StepMonoSib1N`）

状態: 🚨 未証明

## 補題

最後の列 `x` の型が `t = 1` で `P_0(x) ≠ P_1(x)`（`t = 1` の場合 `q ≠ r`）である歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`σ` を `Inv3V3` を持つ `N = M[n]` の付値とする。`u < w` を `N` での `p` の子で、`N` で `SibColU4` の仮定を満たすものとする: その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が数える子ではなく、`w` が「子を持つ bump の子」を持ち、(`w − 1` が `w` に上げられ、かつ `u` が topped) ではない。`w < x` ならば `σ.v w ≤ ρ.v w`。

すべての列についての主張から出る: すべての `i < x` で `σ.v i ≤ ρ.v i`（`StepMonoV3`）。

Lean: `StepMonoSib1N`, `stepMonoSib1_of_N`, `stepMonoV3_t1_qr` (`V3ASibMono1.lean`); `StepMonoSib1`, `stepMonoSibV3_of_1` (`V3ASibMono0.lean`); `StepMonoSibV3`, `StepMonoV3`, `sib_before_copies` (`V3ASibStep.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 型: 1 つの歩での、列についての順序保存。`N` と `M` は `x` より前の列が同じで、`x` で `N` の方が小さい。主張は、`x` より前の列の値 `v` が増えないこと。
- 使う場所: `sib_before_copies`。`N` の `w < x` の組 `(u, w)` について、その組は `M` の組であり、増大の場合でなければ `v_N(u) = v_M(u)`。この 2 つは証明済み。`v_N(w) ≤ v_M(w)` があれば、`M` の比較が `N` に移る。`sibling-v-le` の下で未証明なのはこの主張だけである。
- 同じ主張は、ほかの場合には、すべての `i < x` について証明済み。
  - `t = 2`（`stepMonoV3_t2`、`V3ASibMono2.lean`）: エンジンは根の比較の手前でこの事実を持っていて（`hoff`: 依存の集合の外では値が等しい。`hdl`: 集合の上では `o` でも `v` でも `σ < ρ`）、根だけを残す。`t2_assembleRootXU`、それを呼ぶ 3 つの補題、`t2_rootV3U` を、結論を替えて繰り返した（スクリプトで作った。証明は最後の歩まで同じ）。
  - `t = 0`（`stepMonoV3_t0`、`V3ASibMono0.lean`）: `N` の値は具体的に書けて（`t0_vals`）、`T0DFU0` が依存の集合の `v` の呼び出しで `σ < ρ` を与える。
  - `t = 1`、`P_0(x) = P_1(x)`（`stepMonoV3_t1_qr`、`V3ASibMono1.lean`）: `QRStepChain.qr_chainV3f_step` は「`g < x` が `DepX M x false` の外なら `v_N(g) = v_M(g)`」を返し、残りの入口 `QrLocStepV3` は集合の上で `DQC η true (ρ.v i) (σ.v i) tS` を与える（`DQC.toDQ`、`DQ.lt`）。`qr_carrier_stepV3` を、結論を替えて繰り返した。
- 残っている場合の材料（`qn_carrierV3`、`V3QNCarrierV3.lean`）。ソースで読んだだけで、使っていない。
  - 呼び出しは `qn_carrierV3` → `WfQnA18.t1_main_vlocSX3` → `WfQnA12.t1_main_dropG2B` → `WfQnA11.t1_main_structB` → `WfQnA10.t1_main2B` → `WfQnA9.t1_mainB` → `WfQnA8.t1_chainB` と進む。`t1_chainB` と `t1_mainB` は、`N` の付値とともに「`g < x` が `DepX M x false` の外なら `v_N(g) = v_M(g)`」を返す。`t1_main2B` がそれを捨てる。4 つの包みを、この欄を残して繰り返せば、依存の集合の外での等しさが出る。
  - 依存の集合の上については何も返らない。鎖の中では、`N` の付値は、悪い集合 `B n` の閉包の外で、貼り合わせた付値 `glueZ M x ρ (shiftV ρP L) (fun _ => gamS μ br seed (n − 2))` と等しい（`E1_M`、`WfQnL5.lean`。`ResT1B`・`StepT1B` の仮定、`WfQnA8.lean`）。そこでは依存の集合の `v` の呼び出しの値は `fsD (ρ.v i) ζ` である。悪い集合の上では、`ResT1B` の第 1 欄が `Lhd z (σ.v i) (ρ.v i)` を与える。これらの呼び出しで `fsD (ρ.v i) ζ ≤ ρ.v i` であること（`t1_main_vlocSX3` の `hok`: 穴のある項で `fsD t ζ < t`）と、悪い集合の閉包は、追っていない。
- 測定（`../route.py`、`../route_cap3000.log`、`../resid_route.py`、`../resid_route_cap3000.log`: 大きな 7 集合を除く 79 集合、各集合で最大 3,000 行列、`n = 2, 3`）: `t = 1` で、すべての `i < x` について `v_N(i) ≤ v_M(i)` である歩が 180,306。`t = 1` でこの補題の仮定を満たす組（`q` の両方の場合）は 2,268 で、`v_N(w) < v_M(w)` が 1,080、等しいものが 1,188。失敗 0。
