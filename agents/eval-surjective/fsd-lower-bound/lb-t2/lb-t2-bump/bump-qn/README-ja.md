[← Back](../README-ja.md) | [English](README.md) | [Japanese](README-ja.md)

# bump-qn

`q` が `r` の最後の数える子のときの、類 bump の `HCntRoot2`（`HCntRoot2BumpQn`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

類 bump の下位の類 qn（`SubQn A`）: `x` は `q = P_0(x)` の bump の子で、`q` は bad root `r = P_2(x)` の最後の数える子（`CL A r = Lc ++ [q]`）。このとき `N = A[k+2]` と最後の根 `Rt` について `fsD(o_A(Rt), k) ≤ o_N(Rt)`。

`hCntRoot2BumpQn_of` は、これを `HDropV3`・`HFrameV3`・`T2BelowAtV3U2`・`HCanon`・すべての標準形の `Inv3V3` から証明する。`hCntRoot2BumpQn_res` は、最上位の定理の 17 個の順序保存の残りから証明する。

Lean: `ALbB.SubQn`, `ALbB.HCntRoot2BumpQn`, `ALbB.hCntRoot2BumpQn_of` (`V3ALbBMain.lean`); `ALbB.base_qn` (`V3ALbBBase.lean`); `ALbB.fsD_lt_tqN` (`V3ALbBTerm.lean`); `ALbB.hCntRoot2BumpQn_res` (`V3ALbBWire.lean`)

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../../../../../std-has-inv/README-ja.md)

## ポイント

- このディレクトリに残りの作業はない。未証明の仮定は `std-has-inv` の葉である: `t2-below`（`T2BelowAtV3U2`: 基の上界）、`sibling-v-le`（`HSibColV3`。ここから `HCanon` が出る）、`frame-holds`、`drop-keeps-inv`、すべての標準形の `Inv3V3`。
- 基 `(o, r)` の古い値: `o_A(r) = ψ_V(B + Ω_s)`。`V = v(r)`、`B` は `q` より前の `r` の状態、`s = v_A(q) = V + ω^(S+1)`（`leaf_M_side`・`qn_take_t1LV3`。`CL A q = []` なので `o_A(q) = Ω_s`）。
- 基 `(o, r)` の新しい値: `o_{A[n]}(r) = ψ_V(B + Ω_{t_{n−1}})`。`t_0 = t_1 = V + ω_T`（`A.take x` から）、`t_{j+1} = shf V s′ (t_j)`、`s′ = v_N(q) = V + ω^S`（`seed_r_value_qnV3`、`V3SeedPF.lean`）。`QNRel` が要る: 欄 `Bc`・`base` は証明済み（`qn_Bc`・`qnRelR3_holds`）、欄 `σB` には `unc` が要り、それは `HCanon` から出る（`qnUncRes_of_canonical`）。
- 項の補題 `fsD_lt_tqN`: `V < t_0` のとき `fsD(V + ω^(S+1), k) < t_{k+1}`。部品: `step_le_shf`（`V + ω^S·(j+1) ≤ shf V s′ (V + ω^S·j)`）、`tqN_gt`（`V + ω^S·j < t_j`。`shf` は `V` より上で狭義単調）、`fsD_add_omega_succ_le`（`fsD(V + ω^(S+1), k) ≤ V + ω^S·k`。和が `V` の尾を吸うときは等号にならない）。`t_k` でも足りる（`fsD_lt_tqN'`）。値のほうは `t_{k+1}` を持つ。Lean の前の総当たり: `../test_tq.py`、`V`・`S`・`t_0` の大きさ 5・5・4 まで、3,349,680 件で例外 0（`../test_tq_554.log`）。
- `base_qn`: `fsD(o_A(r), k) < o_{A[k+2]}(r)`（狭義なので `k = 0` にも使える）と、`o_A(r) = ψ_V(X)`、`X ≠ 0`、`X` は後続でない。
- 基より上の鎖: `t2_engine_bump`（親のポイントを見よ）。
- `Rt = r` なら基がそのまま結論である。そうでなければ `r` は行 0 の親を持ち、形の補題はそれを要る。
- 測定（`../bump-c/p5_cbase.py` を `QN=1` で。100 MB より小さい 80 集合の 6,000 個まで、`n = 2 … 5`）: qn は 31,510 件で、基での狭義の下界・上界・`o_A(r)` の形はどれも例外 0。`../p4_b1.py`（4 集合、989 件）: `r` の枠は `N` で変わらず、新しい側で引き金が立ち、`o_N(q)` の新しい引数の先頭は `Ω_{U_n}` 以上（`U_j = fsD(v_A(q), j)`）。
