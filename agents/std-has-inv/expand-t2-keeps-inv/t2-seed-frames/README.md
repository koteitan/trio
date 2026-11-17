[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-seed-frames

the frames of the seed column in every `M[n]` (`SeedVFResV3R21`)

Status: 🟡 reduced (proved in Lean from lemmas that are still open)

## Lemma

At a step of type `t = 2`, the bundle `SeedVFResV3R21 M ρ` holds. Its fields are the three children below: `pf.qr` (case qr), `pf.C2r` and `C2r` (case C2, the frames of `r`), `qnDomF` (case qn).

Lean: `SeedVFResV3R21`, `SeedPFResV3R19` (`V3SibMerge.lean`)

## Tree

- 🚨 [qr-no-switch](qr-no-switch/README.md) — case qr: the trigger at the last child before `x` does not switch off in the drop (`QRNoSwitchD`)
- 🟡 [c2-root-frames](c2-root-frames/README.md) — case C2: the frames of `r` in every `M[n]` satisfy the seed properties (`SeedFr QPF`, `SeedFr QVF`)
- ✅ [qn-dom-f](qn-dom-f/README.md) — case qn: `FrameDomW` at the seed frame of `q` in `M[n]`, from the shape of `o_N(q)` (no bound on the components of `s′`)

## Points

- Proved parts that no longer appear as fields: for qr the fields `ks`, `vs`; for qn `vqlt`, `Bc`; for sv `decP` and the rewriting field (`T2SVStrict`); for C1 the strict increase and `decP` with `c0` topped.
- `decP` with `c0` not topped and the earlier `HCanonHard` were merged into one statement about siblings: see `../sibling-v-le`.
