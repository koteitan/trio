[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# eval-defined

標準形 `M ≠ SRO` で `eval(M)` が定まる

状態: ✅ 証明済み

## 補題

標準形 `M ≠ SRO` では、`v` と `o` を定める再帰が循環しない。順位関数 `rk`（`Rk M rk`）があり、`eval(M)` は値を持つ（`∃ t, Val M t`）。

Lean: `rk_std`, `val_std` (`V3Total.lean`), `agree_of_cons` (`V3Congr.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 仮定なしで証明済み。ここでやることは残っていない。
- `Val M t` は `∃ ρ rk, Cons M ρ ∧ Rk M rk ∧ root M ρ = t` のこと。
- 同じ行列の 2 つの付値は一致する（`agree_of_cons`）。ある付値についての事実を、同じ行列の別の付値に移すときに使う。
