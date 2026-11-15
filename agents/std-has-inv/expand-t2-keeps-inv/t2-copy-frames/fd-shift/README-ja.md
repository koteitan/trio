[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-shift

本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）

状態: ⬜ 未証明

## 補題

展開の写しの枠 `(a, Lv, cv)` で、`pre = spArg(a, 0, ΣLv)` とする。`cv = ψ_s(y)`、`V < s`、引き金が立ち（`pre < y` かつ `Ω_a < ψ_s(y)`）、`FrameDom a pre s (H s y)` ならば、

`FrameDom (shf a) (sh pre) (shf s) (H (shf s) (sh y))`。ここで `sh = sh V V′`、`shf = shf V V′`。

Lean: `FDshAt` (`V3T2VSFC.lean`), `T2CopyK` (`V3RwClCopy.lean`), `qFCo_shK`, `FDCut.not_FDsh`

## ツリー

子はない。この補題は葉である。

## ポイント

- 任意の項についての主張（`FDsh`）は偽である（`FDCut.not_FDsh`）。展開に現れる枠でだけ求めている。
- 86 集合で失敗 0 と測定されている。未証明。
- 見込みの道（確かめていない）: `frameDom_of_kind` で、写しの枠での `s` の成分の条件の移送に帰着する。
