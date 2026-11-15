[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-below

`M[n]` の `x` より前の種の列（`T2BelowAtV3U2`）

状態: 🚨 未証明

## 補題

型 `t = 2` の歩で、`n ≥ 2`（`1 ≤ m < n` で `M[m]` の `Good3` を仮定）、`x` 以上の列の値が標準形である `N = M[n]` の付値 `σ` について:

- 種の列 `p` で: `p` の道の段の集合 `U` すべてで `RClaimU U ρ σ p`。`o(p)` の引数が `X` から `X′` に変わるとき `REr X X′`
- 種の列 `p` で: `o_N(p) ◁ o_M(p)`、`o_N(p)` は標準形、`N` での `p` の数える子の値は左から右へ増えない
- `q = P_0(x) ≠ r` のとき: `o_N(q)` は標準形、`N` での `q` の数える子の値は左から右へ増えない
- `AbsWNxU M N x ρ σ` と `NotBumpKidXU M N x ρ σ`（`t0-absorb` と同じ組）

Lean: `T2BelowAtV3U2`, `T2BelowResXU2` (`V3T2BelowNarrow.lean`), `T2Seed` (`V3ExpT2BA.lean`), `good_below_of` (`V3ExpT2BX.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 86 集合で失敗 0 と測定されている。未証明。
- `x` より前の種でない列は `good_below_of` で扱う。依存の集合の外では値が `M` と同じで、中では `◁` の関係にある。
- 種の事実が、その解析の前提になっている。以前のメモ（C の場合）には、「`o(r)` より低い順位の呼び出し」と残りを分ければこの依存は消えるが、順位の帰納法の大きな書き直しが要る、とある。行っていない。
