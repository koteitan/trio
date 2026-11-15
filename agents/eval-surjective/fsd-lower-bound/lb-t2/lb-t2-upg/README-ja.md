[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-upg

`x − 1` が `x` へ上げるときの `HCntRoot2`

状態: 🚨 未証明

## 補題

類 upg: `x − 1` が `x` へ上げ（`upg A (x − 1) = some x`）、`x` は `q = P_0(x)` の bump の子でない。このとき `q = P_2(x)`（悪い部分の根）で、基の呼び出しは `(o, q)` だけである。主張: `N = A[k + 2]` について

`fsD(o_A(q), k) < o_N(q) ≤ o_A(q)`

が成り立ち、`(o, q)` より上の呼び出しは、枠の変わらない 1 本の鎖をなす。よって `fsD(o_A(Rt), k) ≤ o_N(Rt)`。

Lean: まだ述べていない（作業中: `Ytosk/lean/Ytosk/V3ALbU*.lean`、名前空間 `Ytosk.ALbU`）

## ツリー

子はない。この補題は葉である。

## ポイント

- 類の述語。`tmp/claude/t2base.py` の割り当ては、`col x = bump q` なら bump、そうでなく `upg(x − 1) = x` なら upg、それ以外は cnt。測定（`probe_cls.py`、4 集合、各 6,000 個まで、型 2 の行列 4,378 個）: bump 772、upg 270、cnt 3,336。「bump」と「`upg(x − 1) = x`」が同時に成り立つ例はない。`x` が `A` で `q` の数える子であるのは、ちょうど類 cnt のときである（`x` は葉なので topped で、数えないのは bump の子か上げの的のときだけ）。したがって 3 つの類は次の形で全体を尽くす: bump = `col x = bump q`、upg = `col x ≠ bump q` かつ `upg(x − 1) = some x`、cnt = `col x ≠ bump q` かつ `upg(x − 1) ≠ some x`。
- 類の構造（`probe_cls.py`・`probe_base.py`、270 件、例外 0）: `q = P_0(x) = P_1(x) = P_2(x) = P_1(x − 1)`、`e2(q) = 0`、`q ≠ x − 1`、`P_0(x − 1) ≠ q`。`q` の子の並びの末尾は `[…, c, x]` で、`c` は `A` での `q` の最後の数える子、`x − 1` は `c` の下にある。`x` は `A` で `q` の数える子でない。これは順序保存の側の場合「sv」である（`V3T2SeedSV.lean`・`V3PSeedSVG.lean`・`V3SVFlow*.lean`）。
- **偽の形: `(v, x − 1)` と `(o, x − 1)` は基でない。** `v_A(x − 1) = v(q) + ω` で、どの `n` でも `v_N(x − 1) = v(q) + 1` である。よって `fsD(v_A(x − 1), k) = B + k ≤ v_N(x − 1)` は `k ≥ 2` で成り立たない（`B` は `v(q)` から有限の部分を除いたもの）。`n = 4`（`k = 2`）の測定: `(v, x − 1)` と `(o, x − 1)` の下界は 270 件のうち 251 件で成り立たない。`n = 2, 3` では全件で成り立つ（以前の測定は `n = 3` までだった）。最小の反例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`、`n = 4`: `v_A(6) = ω`、`fsD(ω, 2) = 2`、`v_N(6) = 1`。エンジンの関係は `x − 1` と `q` の間の呼び出しでは成り立たない。基は `(o, q)` だけである。
- `(o, q)` では上下の界が成り立ち、下界は狭義である（`probe_cls.py`: 270 件、`n = 2, 3, 4`。`probe_base.py`: `n = 2 … 5`）。
- **新しい値の正確な形**（`probe_base.py`、270 件、`n = 2 … 5`、例外 0）。`V = v(q)`、`σ = sh V (V + 1)`、`T = A.take x`、`X₁` を `o_T(q)` の引数、`X_A` を `o_A(q)` の引数、`E_k = fsD(X_A, k)`、`J` を `V` の末尾の 1 の個数とする。このとき
  - `n ≥ 2` で `o_{A[n]}(q) = ψ_V(σ^{n−1}(X₁))`。Lean では `seed_r_value_svV3`（`V3SeedPF.lean`）で、`SVRel` は `sv_rw_ofV3` と `t2SVStrict_holds` から出る。
  - `E_{J+1} = X₁`、`k ≥ J + 1` で `E_{k+1} = σ(E_k)`。よって `o_{A[n]}(q) = fsD(o_A(q), n + J)` が正確に成り立つ。
  - `N` では `CL_N(q) = CL_A(q) ++ [x]`、前の数える子の値は `T` の値、`v_N(x) = V + 1`、`o_N(x)` の引数は `σ(X_{n−1})`、`q` での `x` の枠はいつも引き金を引く。
- よって基の下界に要るのは、`A` と `T` だけについての主張 1 つである: すべての `k` で `E_k ≤ σ^k(X₁)`（残り `HUpgA`）。`σ^k(X₁) < σ^{k+1}(X₁)`（`t2SVStrict_holds`・`sh_lt_sh`）と合わせて `fsD(o_A(q), k) < o_{A[k+2]}(q)` が出る。
- 基の上界: `T2BelowResXU2`（`V3T2BelowNarrow.lean`）の第 2 欄を種 `p = r` で使う（`P_0(x) = r` なので `T2Seed M r L r` は第 1 の場合で成り立つ）: `Lhd z (σ.o r) (ρ.o r)`。順序保存の残り `T2BelowAtV3U2`（`t2-below`）から出る。
- `lb_engine_gen` はこの類に合わない。`DepX A x`（`o(x)` に届く呼び出し）に縛られていて、ここでは `x` が `q` の数える子でないので `DepX A x` は `(o, x)` だけである。`(o, q)` より上の鎖には `engine-on-call-set` のエンジンが要る。
- このディレクトリの測定スクリプト: `probe_cls.py`（類、`x − 1` と `q` での界）、`probe_base.py`（`N` での `q` の枠）、`probe_res.py`（残り `HUpgA` とその部分）、`show1.py`（1 つの行列の値を表示）。
