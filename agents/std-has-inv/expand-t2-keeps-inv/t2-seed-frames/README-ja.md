[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-seed-frames

すべての `M[n]` での種の列の枠（`SeedVFResV3R21`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

型 `t = 2` の歩で、束 `SeedVFResV3R21 M ρ` が成り立つ。欄は下の 3 つの子である: `pf.qr`（qr の場合）、`pf.C2r` と `C2r`（C2 の場合の `r` の枠）、`qnDomF`（qn の場合）。

Lean: `SeedVFResV3R21`, `SeedPFResV3R19` (`V3SibMerge.lean`)

## ツリー

- ✅ [qr-no-switch](qr-no-switch/README-ja.md) — qr の場合: 種の束に欄 `pf.qr` はいらない（主張 `QRNoSwitchD` は不要）
- 🟡 [c2-root-frames](c2-root-frames/README-ja.md) — C2 の場合: すべての `M[n]` で `r` の枠が種の性質を満たす（`SeedFr QPF`・`SeedFr QVF`）
- ✅ [qn-dom-f](qn-dom-f/README-ja.md) — qn の場合: `M[n]` の `q` の種の枠での `FrameDomW` を、`o_N(q)` の形から（`s′` の成分の上界なしで）

## ポイント

- 証明済みで、欄から消えた部分: qr の `ks`・`vs`、qn の `vqlt`・`Bc`、sv の `decP` と書き換えの欄（`T2SVStrict`）、C1 の狭義の増加と `c0` が topped のときの `decP`。
- `c0` が topped でないときの `decP` と、以前の `HCanonHard` は、兄弟についての 1 つの主張にまとめた。`../sibling-v-le` を見る。
