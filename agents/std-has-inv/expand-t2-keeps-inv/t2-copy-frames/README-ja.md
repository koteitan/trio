[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-copy-frames

`M[n]` の写しの枠が成分の条件を満たす

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

型 `t = 2` の歩で、`VSmallRAll N` と `FrameClosed N` を与える、`N = M[n]` の枠での成分の条件。残りは 6 個で、下の子である。

Lean: `t2VRAV2_of`, `T2VRAK` (`V3T2VRA.lean`), `qVRAshK_KVRA` (`V3T2VRAK.lean`), `comps_sh_low`

## ツリー

- 🟡 [fd-shift](fd-shift/README-ja.md) — 本当の写しの枠で、`FrameDom` はシフトで保たれる（`FDshAt`）
- ✅ [vra-qn-dom](vra-qn-dom/README-ja.md) — qn の場合: `r` の段での `s′ = v_N(q)` の成分を、直した `vra` の形で（`T2VRAQNDomN`）
- 🟡 [vra-seed-c](vra-seed-c/README-ja.md) — C の場合: `M[n]` での `r` の枠が `VSmallRAll` の条件を満たす（`T2VRASeedC`）
- 🟡 [vra-copy-esc](vra-copy-esc/README-ja.md) — 写しの枠で 3 つの上界を外れる成分は、元の列の段にある（`T2VRACopyEsc2`）
- ✅ [v-dom](v-dom/README-ja.md) — 仮定 `hVD` は要らない: `f(s)` に現れる `V′` の成分は、`FDInW` の第 1 欄 `VDomF` で押さえられる（2026-11-19）
- 🟡 [kag-prefix](kag-prefix/README-ja.md) — 写しの枠で `s − V` の動く位置の成分は押さえられる（`KG2`。`KG3` から）。`KAG2P` の第 1 欄は要らない（2026-11-19）

## ポイント

- 骨組み（`t2VRAV2_of`）: `N` の `VSmallRAll` は、枠の条件のシフトによる移送、種の列の枠、接頭辞の段（`M` の段である）、写しの段から出る。
- シフトは、段 `u ≤ V` の成分を、元の成分か、そのシフトの像か、`V′` の成分に送る（`comps_sh_low`）。だから段は `V` までと道の上だけを見ればよい。すべての段で求めた条件は偽だった。
- 行列を使わない、項だけの主張は、ここで 3 回偽だった: `FDsh`、`VDomU` の先頭部分の形、`KAG2` の第 1 欄。反例は項の大きさ 8〜9 で、和での吸収が起きる大きさである。大きさ 6 までの列挙では何も出なかった。
- 写しの枠は、写しの列の枠 `(a, Lv, cv)` のこと: `a` はその列の `v`、`Lv` は前の数える子の値、`cv` は今の数える子の値（`T2CopyK`・`T2VRAK`）。
