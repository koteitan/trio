[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-shift

`FrameDom` is preserved by the shift at each real copy frame (`FDshAt`)

Status: ⬜ open

## Lemma

At each copy frame `(a, Lv, cv)` of the expansion, with `pre = spArg(a, 0, ΣLv)`: if `cv = ψ_s(y)`, `V < s`, the trigger holds (`pre < y` and `Ω_a < ψ_s(y)`), and `FrameDom a pre s (H s y)`, then

`FrameDom (shf a) (sh pre) (shf s) (H (shf s) (sh y))`, where `sh = sh V V′`, `shf = shf V V′`.

Lean: `FDshAt` (`V3T2VSFC.lean`), `T2CopyK` (`V3RwClCopy.lean`), `qFCo_shK`, `FDCut.not_FDsh`

## Tree

No children. This lemma is a leaf.

## Points

- The statement for arbitrary terms (`FDsh`) is false (`FDCut.not_FDsh`). It is asked only at the frames that occur in an expansion.
- Measured with 0 failures on the 86 sets. Not proved.
- Expected route (not verified): by `frameDom_of_kind`, reduce the statement to the transport of a condition on the components of `s` at the copy frame.
