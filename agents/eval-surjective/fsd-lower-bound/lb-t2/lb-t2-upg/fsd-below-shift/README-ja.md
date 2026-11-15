[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fsd-below-shift

`o_A(r)` の引数 `X` について `fsD(X, k) ≤ σ^k(X₁)`（`UpgARes`）

状態: 🟡 還元済み（未証明の補題を仮定して Lean で証明済み）

## 補題

`A` は型 2 の標準形で、最後の列を `x` とし、`P_0(x) = P_2(x) = r`、`x − 1` が `x` へ上げる（類 upg）。`T = A.take x`、その値を `τ`、`V = v_A(r)`、`σ = sh V (V + 1)`、`X₁` を `o_T(r)` の引数（`t2X1 A r L τ`）、`o_A(r) = ψ_V(X)` とする。このとき

- `X ≠ 0` で、`X` は後続でない。
- すべての `k` で `fsD(X, k) ≤ σ^k(X₁)`。

Lean（名前空間 `Ytosk.ALbU`）: `UpgARes`（`V3ALbUBase.lean`）、`upgARes_all`・`upgARes_holds`（`V3ALbUTop.lean`）、`upgARes_of_ot`・`upg_virt`・`virt_eqs`・`nuS`（`V3ALbUVirt.lean`）、`oRhs_sh`・`vRhs_sh_upg`・`vRhs_sh_bump`・`bumpTerm_sh`・`add_succ_absorb`・`spArg_lev`・`fsD_add_w_le`（`V3ALbUStep.lean`）、`chgX_sub`・`off_chain`・`chain_high`・`tvis_of`・`fix_o`・`fix_v`（`V3ALbUFix.lean`）、`upg_sub_engine`（`V3ALbUSub.lean`）

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../../../../../std-has-inv/README-ja.md)

## ポイント

- **証明済み**（`leanman check` の終了コード 0、公理は `propext`・`Classical.choice`・`Quot.sound`）: `upgARes_all :（すべての標準形の Inv3V3）→ T2AtV3 UpgARes`。`T2AtV3` は順序保存の側の文脈 `StepCtx3` を与える（`ctx3` が `HDropV3`・`HFrameV3` から作る）。このディレクトリに残る作業はない。
- 方法: 仮の値。`m ≥ 0` について、`ν_m = nuS C V ρ τ m` は、`r` の部分木の真に内側の鎖 `C`（列 `r < i < x` の呼び出しで、`T` で `o(x − 1)` に届くもの）の上で `σ^m ∘ τ`（`o` は `shIt`、`v` は `shf` の反復 `shfIt`）、それ以外で `ρ` である。行列の値ではない。
  - 基 `(o, x − 1)`: `ρ.o(x − 1) = Ω_{V + ω}`、`ν_m.o(x − 1) = Ω_{V + m + 1}`。`fsD(V + ω, k) ≤ V + k`（`fsD_add_w_le`）なので、`k ≥ 1` では `m = k − 1` で、`k = 0` では `m = 0` で狭義に、はさみうちが成り立つ。`V` の有限の部分についての場合分けは要らない。
  - `virt_eqs`: `ν_m` は鎖のほかの呼び出しで `A` の等式を満たす。`m` についての帰納法と、`V3ALbUStep.lean` の 1 段の補題（`V3SubstC.lean` の `sf_psi_sh_gt`・`shf_add_last`・`shf_add_omega`・`sh_sumN`・`sh_omega` の上に作った）による。鎖の外の入力は `σ` で動かない: `fix_o`・`fix_v`。これは `sv_main`（`V3SVFix.lean`: `T` の見える列は、`σ` で動かないか、`ChgX A x` に入る）、`chgX_sub`（`x` より前の `ChgX A x` の呼び出しは、鎖の上にあるか `(v, x − 1)` である）、`chain_high`（鎖の列は高い領域 `HighD` にあるので、その列と子は見える）から出る。
  - 行 1 の親が `r` である `v` の呼び出しでは `f(V) = V + 1 ≠ V` である。この `+ 1` は吸収される: 足す加数が `1` でない単項だからである（`add_succ_absorb`）。上げの枠では、的の行 2 が 1 なので、その `v` の最後の加数は `ω^(…)` である（`virt_eqs` の中の `hlastk`）。
  - `r` では段が `V` そのものである: `S` の加数がどれも `Ω_{V+2}` 以上なので `spArg V 0 (σ S) = σ(spArg V 0 S)`（`spArg_lev` と `sh_spArg`）。よって `ν_m` から計算した `r` の引数は `σ^m(X₁)` である。
  - `upg_virt`: `upg_sub_engine`（`engine-on-call-set` のエンジン `lb_engine_chain'` を、`(o, x − 1)` から `(o, r)` までの鎖 `ES` に使ったもの）が、`(o, r)` で `ψ_V(σ^m(X₁))` に対するはさみうちを与える。
  - `upgARes_holds`: エンジンに要る `ψ_V(σ^m(X₁))` の標準形は、`A[m + 1]` での `r` の値の標準形である（`seed_r_value_svV3` と展開の `Good3`）。
- 測定で例外 0: 86 集合すべて、各 20,000 個まで、21,978 件、`k = 0 … 6`（`../probe_res.py` の欄 U1・U2）。
- 測定した正確な形（同じ実行）: `J` を `V` の末尾の 1 の個数、`E_k = fsD(X, k)` とすると、`k ≤ J + 1` で `E_k ≤ X₁`、`E_{J+1} = X₁`、`k ≥ J + 1` で `E_{k+1} = σ(E_k)`。どの `E_k` も標準形である。Lean の証明は正確な形を使わない。
- 偽の形: `(A, A[n])` の組について、`x − 1` と `r` の間の呼び出しでエンジンの関係は成り立たない（親を参照）。古い値は、`A[n]` の同じ列の値とではなく、ずらした値 `σ^m ∘ τ` と比べる必要がある。
