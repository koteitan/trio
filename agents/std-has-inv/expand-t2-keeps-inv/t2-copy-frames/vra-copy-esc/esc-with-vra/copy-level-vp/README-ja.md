[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# copy-level-vp

守られた写しの列の段 `V′` で、枠は `VSmallRAll` の条件を満たす（`T2VRACopyVp`。`T2VRACopyVp2` に狭めた）

状態: 🚨 未証明

## 補題

`N = M[n]`、`P = M[n − 1]`（`n ≥ 2`、どちらも `Good3`、`P` は `VSmallRAll`）、`V′ = v_N(r + L)` とする。`i ≥ r` を `P` の守られた列、`CL N (i + L) = Lc ++ c :: R` を `N` でのその写しの枠とする。`V′` が `N` での `i + L` の段ならば、`QVRAt (v_N(i + L)) (Lc.map o_N) (o_N(c)) V′`。

つまり: その枠で引き金が立ち、`o_N(c) = ψ_s(y)` の引数の高い部分が 0 でないなら、`s` の段 `V′` の成分は、`Ω_s` 以下か、`c` の前の状態以下か、`v_N(i + L)` の段 `V′` の成分以下である。

未証明の主張 `T2VRACopyVp2` は、これを `V < v_P(i)` の列に限ったものである。`v_P(i) = V` では証明済みである。

Lean: `T2VRACopyVp`, `t2VRACopyEsc4_of_lev` (`V3ACpFEscLev.lean`); `T2VRACopyVp2`, `qVRAt_sh_ge`, `qVRAt_sh_root`, `copyFrame_VRA_root`, `copyFacts_step`, `t2VRACopyVp_of_2`, `hVp_of_2` (`V3ACpFVpRoot.lean`); `qVRAt_sh_high`, `comps_sh_fwd` (`V3ACpFHigh.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 使う側: `t2VRACopyEsc4_of_lev`。写しの列の段が `V′` そのものである場合に使う。
- `V′ = f(V)` である。移送 `qVRAt_sh_high` が扱えるのは `u′ > V` の段 `f(u′)` で、`u′ = V` は扱えない: `u′ = V` では、添字が `V` の `a − V`（`a = v_P(i)`）の加数は `sh` でシフトされず、その成分は `f(a)` の段 `V′` では見えない。`QVRAt` のほかの 2 つの選択肢は `u′ > V` と同じように移る（`comps_sh` は `u′ = V` でも成り立つ）。
- `v_P(i) = V` の列では証明済みである（`copyFrame_VRA_root`・`t2VRACopyVp_of_2`。公理は `propext`・`Classical.choice`・`Quot.sound`）: そこでは `a = V` は段 `V` に成分を持たず、段 `V` は `P` でのその列自身の段であり、`QVRAt` は `V` から `V′` へ移る（`qVRAt_sh_ge`: `u′ > V` または `a = V` のときの、`u′ ≥ V` についての移送）。`copyFacts_step` は、`M[n]` と `M[n − 1]` の任意の評価について、歩での写しの事実（`CopyFacts`）を与える。
- `../probe_esc4.py` で、100 MB 未満の 79 集合の上限つきの標本を測った（`../esc4_small_cap600.log`）: （枠, 段 `V′`）の対 41,207 個。そのうち、その段に添字の成分があるのは 2,450 個（12,008 成分）で、3 つの上界を外れるものは 0 個。この 2,450 個はすべて `V < v_P(i)` の列である。成分のない対のうち、`v_P(i) = V` の列が 18,401 個、`V < v_P(i)` の列が 20,356 個（`../esc4b_small_cap600.log`）。成分のある最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,0,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(1,1,1)`、`n = 2`、`M[1]` の列 5、`V = 0`、`V′ = 1`。
- 項の試験 `../term_high.py` は `u′ = V` も含み（仮定を満たす（組, 段）の対 22,938 個）、そこでも移送の失敗は見つからなかった。添字が `V` の `a − V` の加数を持つ項を狙って作ってはいない。
- `T2VRACopyVp2` には手をつけていない。
