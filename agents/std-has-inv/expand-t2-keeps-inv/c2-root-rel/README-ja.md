[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-root-rel

C2 の場合: すべての数える子から作る `o(r)` の引数は増えない（`T2C2RootRel4`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`。`V = v_M(r)` とすると、

`spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))` は、`spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))` と等しいか、それに対して `◁` である。

Lean: `T2C2RootRel4` (`V3CanonBump.lean`), `t2C2RootRel3_of4`

## ツリー

子はない。この補題は葉である。

## ポイント

- 求めるのは `CL M r` の全体のリストだけ。短い接頭辞は `Lc0` の中にあり、そこでは `../c2-kids` が値の一致を与える（`t2C2RootRel3_of4`）。
- 86 集合で失敗 0 と測定されている。未証明。
