[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-upg

`x − 1` が `x` へ上げるときの `HCntRoot2`

状態: 🟡 還元済み（未証明の補題を仮定して Lean で証明済み）

## 補題

類 upg: `x − 1` が `x` へ上げ（`upg A (x − 1) = some x`）、`x` は `q = P_0(x)` の bump の子でない。このとき `q = P_2(x)`（悪い部分の根）で、基の呼び出しは `(o, q)` だけである。主張: `N = A[k + 2]` について

`fsD(o_A(q), k) < o_N(q) ≤ o_A(q)`

が成り立ち、`(o, q)` より上の呼び出しは、枠の変わらない 1 本の鎖をなす。よって `fsD(o_A(Rt), k) ≤ o_N(Rt)`。

Lean（名前空間 `Ytosk.ALbU`）: `HCntRoot2Upg`・`hCntRoot2Upg_of`・`t2_engine_upg`（`V3ALbUMain.lean`）、`UpgCls`・`BumpCls`・`CntCls`・`cls_exhaustive`・`cnt_no_upg`・`upg_ctx`・`UpgARes`・`base_upg`（`V3ALbUBase.lean`）、`upg_sub_engine`（`V3ALbUSub.lean`）

## ツリー

- 🚨 [fsd-below-shift](fsd-below-shift/README-ja.md) — `o_A(r)` の引数 `X` について `fsD(X, k) ≤ σ^k(X₁)`（`UpgARes`）

依存（子ではない）: [std-has-inv](../../../../std-has-inv/README-ja.md)

## ポイント

- 類の述語。`tmp/claude/t2base.py` の割り当ては、`col x = bump q` なら bump、そうでなく `upg(x − 1) = x` なら upg、それ以外は cnt。測定（`probe_cls.py`、4 集合、各 6,000 個まで、型 2 の行列 4,378 個）: bump 772、upg 270、cnt 3,336。「bump」と「`upg(x − 1) = x`」が同時に成り立つ例はない。`x` が `A` で `q` の数える子であるのは、ちょうど類 cnt のときである（`x` は葉なので topped で、数えないのは bump の子か上げの的のときだけ）。したがって 3 つの類は次の形で全体を尽くす: bump = `col x = bump q`、upg = `col x ≠ bump q` かつ `upg(x − 1) = some x`、cnt = `col x ≠ bump q` かつ `upg(x − 1) ≠ some x`。
- 類の構造（`probe_cls.py`・`probe_base.py`、270 件、例外 0）: `q = P_0(x) = P_1(x) = P_2(x) = P_1(x − 1)`、`e2(q) = 0`、`q ≠ x − 1`、`P_0(x − 1) ≠ q`。`q` の子の並びの末尾は `[…, c, x]` で、`c` は `A` での `q` の最後の数える子、`x − 1` は `c` の下にある。`x` は `A` で `q` の数える子でない。これは順序保存の側の場合「sv」である（`V3T2SeedSV.lean`・`V3PSeedSVG.lean`・`V3SVFlow*.lean`）。
- **偽の形: `(v, x − 1)` と `(o, x − 1)` は基でない。** `v_A(x − 1) = v(q) + ω` で、どの `n` でも `v_N(x − 1) = v(q) + 1` である。よって `fsD(v_A(x − 1), k) = B + k ≤ v_N(x − 1)` は `k ≥ 2` で成り立たない（`B` は `v(q)` から有限の部分を除いたもの）。`n = 4`（`k = 2`）の測定: `(v, x − 1)` と `(o, x − 1)` の下界は 270 件のうち 251 件で成り立たない。`n = 2, 3` では全件で成り立つ（以前の測定は `n = 3` までだった）。最小の反例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`、`n = 4`: `v_A(6) = ω`、`fsD(ω, 2) = 2`、`v_N(6) = 1`。エンジンの関係は `x − 1` と `q` の間の呼び出しでは成り立たない。基は `(o, q)` だけである。
- `(o, q)` では上下の界が成り立ち、下界は狭義である（`probe_cls.py`: 270 件、`n = 2, 3, 4`。`probe_base.py`: `n = 2 … 5`）。
- **新しい値の正確な形**（`probe_base.py`、270 件、`n = 2 … 5`、例外 0）。`V = v(q)`、`σ = sh V (V + 1)`、`T = A.take x`、`X₁` を `o_T(q)` の引数、`X_A` を `o_A(q)` の引数、`E_k = fsD(X_A, k)`、`J` を `V` の末尾の 1 の個数とする。このとき
  - `n ≥ 2` で `o_{A[n]}(q) = ψ_V(σ^{n−1}(X₁))`。Lean では `seed_r_value_svV3`（`V3SeedPF.lean`）で、`SVRel` は `sv_rw_ofV3` と `t2SVStrict_holds` から出る。
  - `E_{J+1} = X₁`、`k ≥ J + 1` で `E_{k+1} = σ(E_k)`。よって `o_{A[n]}(q) = fsD(o_A(q), n + J)` が正確に成り立つ。
  - `N` では `CL_N(q) = CL_A(q) ++ [x]`、前の数える子の値は `T` の値、`v_N(x) = V + 1`、`o_N(x)` の引数は `σ(X_{n−1})`、`q` での `x` の枠はいつも引き金を引く。
- よって基の下界に要るのは、`A` と `T` だけについての主張 1 つである: すべての `k` で `E_k ≤ σ^k(X₁)`（残り `UpgARes`、子 `fsd-below-shift`）。`σ^k(X₁) < σ^{k+1}(X₁)`（`t2SVStrict_holds`・`sh_lt_sh`）と合わせて `fsD(o_A(q), k) < o_{A[k+2]}(q)` が出る。
- 基の上界: `T2BelowResXU2`（`V3T2BelowNarrow.lean`）の第 2 欄を種 `p = r` で使う（`P_0(x) = r` なので `T2Seed M r L r` は第 1 の場合で成り立つ）: `Lhd z (σ.o r) (ρ.o r)`。順序保存の残り `T2BelowAtV3U2`（`t2-below`）から出る。
- `lb_engine_gen` はこの類に合わない。`DepX A x`（`o(x)` に届く呼び出し）に縛られていて、ここでは `x` が `q` の数える子でないので `DepX A x` は `(o, x)` だけである。`(o, q)` より上の鎖には `engine-on-call-set` のエンジン（`lb_chain_fsD`、`V3ALbESet.lean`）を使う。
- **証明済み**（`leanman check` の終了コード 0、公理は `propext`・`Classical.choice`・`Quot.sound`）: `hCntRoot2Upg_of : HDropV3 → HFrameV3 → T2AtV3 T2BelowAtV3U2 → T2AtV3 UpgARes →（すべての標準形の Inv3V3）→ HCntRoot2Upg`。`HCntRoot2Upg` は `HCntRoot2` に仮定 `UpgCls A` を足したものである。順序保存の残りでない仮定は `UpgARes`（子 `fsd-below-shift`）だけである。
- 証明の流れ。(1) `upg_ctx`: この類では `P_0(x) = P_2(x) = r`（`t2_qn_struct`）。(2) `base_upg`: `o_{A[k+2]}(r) = ψ_V(σ^{k+1}(X₁))`（`seed_r_value_svV3`）、`σ^k(X₁) < σ^{k+1}(X₁)`（`t2SVStrict_holds`・`sh_lt_sh`）と `UpgARes` から、`(o, r)` での狭義の下界が出る。(3) `(o, r)` での上界は `T2BelowAtV3U2` の種の欄。(4) `t2_engine_upg`: `(o, r)` より上の鎖を、`engine-on-call-set` のエンジン `lb_chain_fsD` で運ぶ。
- `(o, r)` より上の鎖（`t2_engine_upg`）。集合は `EU M r L b i`: 呼び出し `(b, i)` が `T = A.take x` で `o(x − 1)` に届き、`i < r` であるか `(o, r)` である。`T` は型 1 で、最後の列は `x − 1`、悪い部分の根は `r` なので、形の補題 `hOS_t1`・`dv_shape`・`not_depX_v_r1`・`dep_anc_x` が `T` に使える。`r` より前の列は、`A`・`T`・`N` で子・数える子・上げが同じである（`sv_cnt`・`children_N2`・`take` の補題）。集合の外では、`r` 以下の列で `N` の値は `A` の値である（`agree_off_at`）。
- `upg_sub_engine`（`V3ALbUSub.lean`）は、`r` の部分木の中の同じエンジンで、2 つめの値 `ν` は任意である: 鎖 `ES` は `(o, x − 1)` から `(o, r)` まで、基は `(o, x − 1)`。子の補題のための道具である: 鎖の上で `ν = σ^m ∘ τ` と置くと `fsD(o_A(r), k) ≤ ν.o r` が出る。
- 測定、86 集合すべて、各 20,000 個まで（`probe_res.py`、ログ `probe_res_small_cap20000.log`・`probe_res_big_cap20000.log`）: 型 2 の行列 276,451 個、類 upg 21,978 個。`UpgARes`（U1・U2）は例外 0。正確な形（`E_{J+1} = X₁`、`E_{k+1} = σ(E_k)`、`o_{A[n]}(r) = ψ_V(σ^{n−1}X₁)`）も例外 0。どの例でも `x` は `q` の bump の子でなく、`q = P_2(x)` である。
- このディレクトリの測定スクリプト: `probe_cls.py`（類、`x − 1` と `q` での界）、`probe_base.py`（`N` での `q` の枠）、`probe_res.py`（残り `UpgARes` とその部分）、`show1.py`（1 つの行列の値を表示）。
