[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# esc-with-vra

`M[n − 1]` の `VSmallRAll` を仮定に加え、`u ≤ V` を守られた列だけで求めた同じ主張（`T2VRACopyEsc3`）

状態: 🚨 未証明

## 補題

[vra-copy-esc](../README-ja.md) と同じで、2 か所が違う。`P = M[n − 1]` は `VSmallRAll` も満たす。結論は: `u` は `P` での `i` の段であり、`i` が守られた列（`P` の行 1 で `r` の子孫）なら `u ≤ v_P(r)` である。

Lean: `T2VRACopyEsc3`, `t2VRACopyEsc3_of_2`, `vsmallRAll_expand_t2V3U3` (`V3ACpFCopyEsc3.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- `T2VRACopyEsc2` より弱く（`t2VRACopyEsc3_of_2`）、使う側が読むのはこの形である（`vsmallRAll_expand_t2V3U3`。`vsmallRAll_expand_t2V3U2` の写し）: `n` についての帰納法の中で `VSmallRAll P` があり、`copyFrame_VRA` が `u ≤ V` を求めるのは守られた列だけである。
- 測定: 前提は成り立つことがない（親を参照: 1,107,221 成分で、外れるものは 0 個）。だから失敗 0、該当 0 件である。
- 対偶による同値な形: `N` の写しの枠と `N` の段 `u` で、`u` が `P` での元の列の段でない（守られた列では、または `V` より上である）なら、`QVRAt` が成り立つ。`VSmallRAll P` があると、親の表の場合は次のようにすぐ済むか、残る:
  - 守られない列で、`u` が `P` での `i` の段: 示すことはない（結論が成り立つ）。
  - 守られた列で、`u ≤ V` が `P` での `i` の段: 示すことはない。
  - 守られた列で、`u = f(u′) > V`（種類 A）: `N` の段 `f(u′)` での `QVRAt` を、`P` の段 `u′` での `QVRAt` から出す必要がある。標本では、そこでの成分はすべて、元の添字の段 `u′` の成分の `sh` の像である。`V` より上の段での移送の項の補題が要る（今ある移送 `QVRAshK` は `u ≤ V` 用。`FrameDom` では `frameDom_copy_high_component` がこれに当たる）。
  - 守られない列で、`u = f(u′)` が `P` での `i` の段でない（種類 A）: 枠は変わらず、段だけが動いている。
- 証明には段の対応も要る: `N` での `i + L` の段はどれも、`P` での `i` の段か、`P` での `i` の段 `u′ ≥ V` についての `f(u′)` である（標本で例外 0）。`N` での `i + L` の道は `r + L` を通り、そのあと種の列 `q = P_0(x)`、…、`r` を通る。
- 証明は試みていない。
