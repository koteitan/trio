[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# copy-level-vp

守られた写しの列の段 `V′` で、枠は `VSmallRAll` の条件を満たす（`T2VRACopyVp`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`N = M[n]`、`P = M[n − 1]`（`n ≥ 2`、どちらも `Good3`、`P` は `VSmallRAll`）、`V′ = v_N(r + L)` とする。`i ≥ r` を `P` の守られた列、`CL N (i + L) = Lc ++ c :: R` を `N` でのその写しの枠とする。`V′` が `N` での `i + L` の段ならば、`QVRAt (v_N(i + L)) (Lc.map o_N) (o_N(c)) V′`。

つまり: その枠で引き金が立ち、`o_N(c) = ψ_s(y)` の引数の高い部分が 0 でないなら、`s` の段 `V′` の成分は、`Ω_s` 以下か、`c` の前の状態以下か、`v_N(i + L)` の段 `V′` の成分以下である。

Lean: `T2VRACopyVp` (`V3ACpFEscLev.lean`); `compsAN_sh_fwdVp`, `comps_sh_backVp`, `qVRAt_sh_Vp`, `copyFrame_VRA_Vp`, `t2VRACopyVp_of_lev3` (`V3ACpFVpKG.lean`); `v_P(i) = V` の場合: `qVRAt_sh_ge`, `copyFrame_VRA_root`, `copyFacts_step`, `T2VRACopyVp2`, `t2VRACopyVp_of_2` (`V3ACpFVpRoot.lean`)

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [copy-levels](../copy-levels/README-ja.md)、[kag-prefix](../../../kag-prefix/README-ja.md)

## ポイント

- `T2VRACopyLev3`（copy-levels）と `T2VRAK KG2T`（`KAG2` の第 2 欄、kag-prefix）から Lean で証明済みである: `t2VRACopyVp_of_lev3`（公理は `propext`・`Classical.choice`・`Quot.sound`）。段 `V′` は `T2VRACopyLev3` の 3 つ目の場合にしか入らず、その場合は「`V` は元の列の段である」と言っている。すると `T2VRAK KG2T` が段 `V` での `KG2T` を与える。
- 項の補題（`qVRAt_sh_Vp`、公理は `propext`・`Quot.sound`）: 標準形の `V < V′` と標準形の `a ≥ V` について、`KG2T V V′ a Lv cv V` から `QVRAt (f a) (sh Lv) (sh cv) V′` が出る。元の枠の `QVRAt` は使わない。
  - 段 `V′ = f(V)` では、`f(s) = V′ + sh(s − V)` の成分は、`s − V` の動く位置（`> V` の添字の下だけ）の成分の像にちょうど一致する: `≤ V` の添字はシフトされず、`V′` より下にある（`comps_sh_backVp`）。
  - 動く成分は段 `V′` の成分に移る（`compsAN_sh_fwdVp`）。だから「`a − V` の動く成分以下」は「`f(a)` の段 `V′` の成分以下」に移る。
- 使う側 `t2VRACopyEsc4_of_lev3` は `T2VRACopyVp` を経由しない: `copyFrame_VRA_Vp` をそのまま使う。このディレクトリは、この主張と 2 つの部分的な証明を記録している。
- 以前の部分的な証明（`V3ACpFVpRoot.lean`）: `v_P(i) = V` の列では、`KG2T` の仮定なしでこの主張が成り立つ（`copyFrame_VRA_root`。`a = V` は段 `V` に成分を持たない）。`copyFacts_step` は、`M[n]` と `M[n − 1]` の任意の評価について、歩での写しの事実（`CopyFacts`）を与える。
- `../probe_esc4.py` で、100 MB 未満の 79 集合の上限つきの標本を測った（`../esc4_small_cap600.log`）: （枠, 段 `V′`）の対 41,207 個。そのうち、その段に添字の成分があるのは 2,450 個（12,008 成分）で、3 つの上界を外れるものは 0 個。この 2,450 個はすべて `V < v_P(i)` の列である。成分のない対のうち、`v_P(i) = V` の列が 18,401 個、`V < v_P(i)` の列が 20,356 個。成分のある最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,0,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(1,1,1)`、`n = 2`、`M[1]` の列 5、`V = 0`、`V′ = 1`。
