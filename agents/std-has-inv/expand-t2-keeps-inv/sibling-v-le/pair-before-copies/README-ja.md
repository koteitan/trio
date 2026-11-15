[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# pair-before-copies

型 `t = 1` の歩で、`M[n]` の写しより前の兄弟の組について `v_N(w) ≤ v_M(w)`（`StepMonoSib1`）

状態: 🚨 未証明

## 補題

最後の列 `x` の型が `t = 1` である歩（`StepCtx3 M ρ rk`）で、`n ≥ 2`、`σ` を `Inv3V3` を持つ `N = M[n]` の付値とする。`u < w` を `N` での `p` の子で、`N` で `SibColU4` の仮定を満たすものとする: その間に `p` の子がなく、`col u = col w ≠ bump N p`、両方が数える子ではなく、`w` が「子を持つ bump の子」を持ち、(`w − 1` が `w` に上げられ、かつ `u` が topped) ではない。`w < x` ならば `σ.v w ≤ ρ.v w`。

すべての列についての主張から出る: すべての `i < x` で `σ.v i ≤ ρ.v i`（`StepMonoV3`、`stepMonoSibV3_of`）。

Lean: `StepMonoSib1`, `stepMonoSibV3_of_1` (`V3ASibMono0.lean`); `StepMonoSibV3`, `StepMonoV3`, `sib_before_copies` (`V3ASibStep.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 型: 1 つの歩での、列についての順序保存。`N` と `M` は `x` より前の列が同じで、`x` で `N` の方が小さい。主張は、`x` より前の列の値 `v` が増えないこと。
- 使う場所: `sib_before_copies`。`N` の `w < x` の組 `(u, w)` について、その組は `M` の組であり、増大の場合でなければ `v_N(u) = v_M(u)`。この 2 つは証明済み。`v_N(w) ≤ v_M(w)` があれば、`M` の比較が `N` に移る。
- 同じ主張は、`t = 2`（`stepMonoV3_t2`、`V3ASibMono2.lean`）と `t = 0`（`stepMonoV3_t0`、`V3ASibMono0.lean`）では、すべての `i < x` について証明済み。`t = 2` の方法: エンジンは根の比較の手前でこの事実を持っていて（`hoff`: 依存の集合の外では値が等しい。`hdl`: 集合の上では `o` でも `v` でも `σ < ρ`）、根だけを残す。その証明を、結論を替えて繰り返した。`t = 0` の方法: `N` の値は具体的に書けて（`t0_vals`）、`T0DFU0` が依存の集合の `v` の呼び出しで `σ < ρ` を与える。
- `t = 1` の材料。ソースで読んだだけで、まだ使っていない。
  - 場合 `q = r`（`qr_carrier_stepV3`、`V3QRStepV3.lean`）: `QRStepChain.qr_chainV3f_step` は、`N` の付値とともに「`g < x` が `DepX M x false` の外なら `v_N(g) = v_M(g)`」を返す。残りの入口 `QrLocStepV3`（`t1-qr-inputs` の欄）は、依存の集合の `v` の呼び出し `i < x` について `DQC η true (ρ.v i) (σ.v i) tS` を与える。`DQC.toDQ` と `DQ.lt` から `σ.v i < ρ.v i`。`QrLocStepV3` は、`ρP.o r < ρ.o x` と `ρP.o r ≠ z` を満たす `M[n − 1]` の付値 `ρP` を求める。鎖は `n − 1 ≥ 2` についてこれらを返し、鎖の基の場合は `M.take x` についてこれらを渡している。
  - 場合 `q ≠ r`（`qn_carrierV3`、`V3QNCarrierV3.lean`）: `WfQnA18.t1_main_vlocSX3` は根の比較だけを返す。その証明の先は読んでいない。
- 測定（`../route.py`、`../route_cap3000.log`、大きな 7 集合を除く 79 集合、各集合で最大 3,000 行列、`n = 2, 3`）: `t = 1` で、すべての `i < x` について `v_N(i) ≤ v_M(i)` である歩が 180,306。この補題の組は 2,268 で、`v_N(w) < v_M(w)` が 1,080、等しいものが 1,188。失敗 0。
