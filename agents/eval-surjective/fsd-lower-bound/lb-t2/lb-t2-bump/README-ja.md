[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t2-bump

`x` が `q = P_0(x)` の bump の子のときの `HCntRoot2`

状態: ⬜ 未証明

## 補題

類 bump: `x` は `q = P_0(x)` の bump の子。基の呼び出しは `(v, q)` と `(o, q)`。`N` では列 `x` が `q` の数える子になるので、`(o, q)` の枠も変わる。主張: 2 つの基で関係が成り立ち、その上の呼び出しは、枠の変わらない 1 本の鎖をなす。よって `fsD(o_A(Rt), k) ≤ o_N(Rt)`。

Lean: not stated yet; `chg_struct` (structure of the changed calls `ChgX`)

## ツリー

子はない。この補題は葉である。

## ポイント

- Lean は未着手。測定は 1,217 件で、そのすべてで `(v, q)`・`(o, q)` の上下が成り立つ。
- 後続の点は、`v(q)` の bump の項 `ω^(… + 1)` の中の `+ 1`。`v` の基の補題は `omega_lb_succ` の型になる。
- 鎖の形: 既存の形の補題は、`o(x)` に届く呼び出しについて述べてある。ここでは依存の閉包が `(v, q)` から始まるので、基の閉包についての形の補題が要る。`chg_struct` から出るかを確かめる。
