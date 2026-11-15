[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-q-frame

C2 の場合: `M[n]` での `q` の前の状態は、`M` での `r` の状態の部分項 1 つを置き換えたものである（`C2QCutA`）

状態: 🚨 未証明

## 補題

C2 の場合、`n ≥ 2`、`Good3` を満たす `N = M[n]` の付値 `σ`。`V = v_M(r)`、`X' = spArg(V, 0, Σ_{c ∈ CL M r} o_N(c))`（`N` での `q` の前の `r` の状態）、`X_M = spArg(V, 0, Σ_{c ∈ CL M r} o_M(c))`（`o_M(r)` の引数）、`s' = v_N(q) = qnS M ρ r L q` とする。このとき

1. `X_M` の `Ω_{s'+1}` での低い部分は 0 である（`X_M` のどの加数も `≥ Ω_{s'+1}`）。
2. `CutAN s' (v_M(q)) X_M X'`: `X'` は、`X_M` の部分項 `ψ_{v_M(q)}(x) + c`（添字が `v_M(q)` の部分項）1 つを `Ω_{s'}` に置き換え、その右をすべて落としたものである。部分項は最上位の加数そのものではない。部分項への道は、添字には自由に入り、引数と後ろには添字が `≥ s'` の加数からだけ入る（`PH3cKindG` の G3 の道）。

測定: 置き換えられる部分項はちょうど `Ω_{v_M(q)} = o_M(q − 1)`（`x = 0`、`c = 0`）で、`Ω_{s'} = o_N(q − 1)`。だからこの主張は、`X_M` と `X'` が `q − 1` の値のまわりで同じ項であることを言う。

この 1 つの主張が、`r` についての C2 の 2 つの目標を両方与える:
- 根の関係 `T2C2RootRel4`（`../../../c2-root-rel`）。ほかの仮定は要らない: `hC2R4_of_cutA`。
- `T2BelowAtV3U2` と合わせて、`N` での `r` の枠（`..`）: 入口の定理は `hC2r_QPF_of_below_cutA`・`hC2r_QVF_of_below_cutA`・`hVF21_of_below_cutA`。

Lean: `CutA`, `CutAN`, `C2QCutA`, `omega_succ_form`, `qnS_lhdE`, `cutL_of_cutA`, `cutLN_of_cutAN`, `c2QCutL_of_A`, `hL_of_A`, `hC2R4_of_cutA` (`V3AC2QCutA.lean`); `CutL`, `CutLN`, `C2QCutL`, `cutL_mem`, `cutLN_mem`, `cutL_dom`, `cutLN_dom`, `lhd_of_cutLN`, `t2C2RootRel4_of_cutL`, `c2QCut_of_cutL`, `hC2R4_of_cutL`, `hQCut_of_cutL` (`V3AC2QCutL.lean`); `C2QCut`, `comps_cutsHG`, `comps_cutsNSG`, `c2QFrameX_of_cut`, `hQX_of_cut` (`V3AC2QCut.lean`); `C2QFrameX`, `c2QFrame_of_X`, `hQf_of_X`, `c2QFrameX_of_M` (`V3AC2QX.lean`); `C2QFrame`, `C2QFrameM`, `c2QFrameD_of_M`, `C2QFrameD`, `c2QFrame_of_D`, `C2QFrameW`, `c2QFrame_of_W`, `C2_qvalue`, `C2_qvalue_V` (`V3AC2Root.lean`); 名前空間 `Ytosk.AC2`

## ツリー

子はない。この補題は葉である。

## ポイント

- Lean の形のまま測定して失敗 0（`probe_qcutl.py` の `C2QCutA` の行）: 4 回の実行で 59,933 組 `(M, n)`（4 つの集合は 28 個の行列を共有する）。C2 の行列 6,055 個の 18,165 組（86 集合の 2,462 個と、生成した 3,593 個（`../../../c2-root-rel` の `gen_c2_s11`・`s12`・`s13` と `../../../c2-kids/probes` の `gen_up_*`）。`n = 2, 3, 4`。ログ `probe_qcutl.log`）、接ぎ木で作った C2 の行列 9,471 個の 18,942 組（`n = 2, 3`。`probe_qcutl_graft_a.log`）、さらに接ぎ木の 4,885 個の 9,770 組（`probe_qcutl_graft_b.log`）、接ぎ木の第 2 世代 6,528 個の 13,056 組（`probe_qcutl_graft_g2.log`）。5 回目の実行: C2 の行列 2,999 個の展開 `M[2]`・`M[3]` の接頭辞の中から見つけた C2 の行列 326 個の 652 組（`../../../c2-root-rel/prefix_c2.py`、ログはそこの `prefix_c2.log`。`probe_qcutl_prefix.log`）で失敗 0。すべての組で、位置は 1 つだけ、置き換えられる部分項はちょうど `Ω_{v_M(q)}` でその後ろには何もなく、`X' ≠ 0`、`X' < X_M`。
- 未証明の補題なしで証明済み（`qnS_lhdE`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）: `v_N(q) = qnS` は `v_M(q)` と等しいか `◁`。`v_M(q) = V + ω^{S+1}`、`qnS = V + ω^S`。ここで `S` は、1 に `x` より前の `q` の子の bump の項を足したもの（`x` の bump の項は 1。`C2_vw_le` の計算と同じ）。`ω^S ⊴ ω^{S+1}` は `brelS_tail`・`brelS_omega`（`V3BumpDrop.lean`）から。吸収: `V` の加数で `≥ ω^S` かつ `< ω^{S+1}` のものは `ω^S` そのものである。2 つのべきは同じ `k` で `ψ_k(A)` と `ψ_k(A + 1)` だからである（`omega_succ_form`）。だから `v_strong` が使える。これが、残りに `◁` が要らない理由である: `c2QCutL_of_A` が `C2QCutA` を `C2QCutL` にする。`C2QCutL` は、置き換えられる添字 `a` が `s' = a` または `s' ◁ a` を満たす切り口の主張である（同じ組で、`◁` の厳密な判定を使って測定済み。同じログの `C2QCutL` の行）。
- 同じ組で、`a` の条件のない主張（`C2QCut`: `X' ∈ cutsNSG s' hi`。`hi` は `X_M` の高い部分。`probe_qkind.py`、ログ `probe_qkind.log`・`probe_qkind_graft_a.log`・`probe_qkind_graft_b.log`・`probe_qkind_graft_g2.log`）も失敗 0。`o_N(q)` の引数 `Y` は `≤ X_M`。
- 接ぎ木の行列（`../../../c2-root-rel/graft_c2.py`。`../../qn-dom-f/graft3.py` の方法を C2 に使ったもの）: C2 の行列から最後の列を除くと、`t = 1` で、悪い根が `r` より上の展開になる。この展開は、`r` とその子の上昇した写しを `q` のブロックの中に置く。展開を任意の位置で切り、行 2 が 0 の列を 1 つ（上げを持つ `x − 1` の候補）と `bump(q)` を足し、標準形の C2 の行列を残す（標準形の判定は yaBMS の `bms -s`）。集合 a: 86 集合の C2 の行列のうち短い 150 個から。集合 b: `C2LastRwHi` の該当例を持つ 18 個、`c0` の枠が書き換える 100 個、`Lc0 ≠ []` の 60 個から。第 2 世代: 同じ手続きを、集合 a の 120 個と集合 b の 60 個に使ったもの。
- **偽の形**（測定。Lean ではない）: `C2QFrameM`・`C2QFrameD` の支配の欄「どの段 `u ≤ V` でも、`s'` のどの成分も `≤ Ω_s'`、`≤ X'`、または `V` のある成分以下」。86 集合と生成した行列では失敗 0（14,877 + 2,882 組。`probe_qdom.log`・`probe_qdom_s13.log`）だが、接ぎ木の行列で破れる: 集合 a の 18,942 組のうち 1,660、集合 b の 9,770 組のうち 3,220（`probe_qdom_graft_a.log`・`probe_qdom_graft_b.log`）。最小（34 列、`n = 2`）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,1,0)(4,2,1)(4,2,0)(4,2,0)(3,2,1)(4,2,1)(5,1,0)(6,1,0)(4,2,1)(4,2,0)(4,2,0)(3,2,1)(4,2,1)(5,1,0)(6,0,0)(7,1,1)(8,1,1)(9,1,0)(7,1,1)(8,1,1)(5,1,0)(4,2,1)`。ここで `V = ω`、段は `u = 0`、外れる成分は `Ω_{Ω_{ω²}}` で、`X'`・`Y`・`H(s', Y)` より大きく、`X'` のある成分以下である（`show_qdom_cex.py` が項を表示する）。この行列とその展開 `M[2]` は標準形で、SRO より下で、欄 `VSmallRAll` と `FrameClosed` を満たす（`../../qn-dom-f/cex_inv.py` で確認。集合 a の最小の失敗 46 列でも同じ）。だから、この失敗は不変条件が壊れた結果ではない。`q` の枠そのものは、接ぎ木の行列すべてで `QPHs`・`QVSF`・`QFC` を保つ（`../../../c2-root-rel/probe_c2res_graft_a.log`・`probe_c2res_graft_b.log`: 28,712 組）。
- 支配の正しい形（`C2QFrameX` の欄 2 と欄 3）: 段 `V` での `s'` のどの成分も `≤ Ω_s'` または `≤ X'`。どの段 `u ≤ V` でも、`s'` のどの成分も `≤ Ω_s'`、`≤ X'`、`V` のある成分以下、または `X'` のある成分以下。同じ 59,933 組で失敗 0（`probe_qdom2.py`。ログ `probe_qdom2.log`・`probe_qdom2_graft_a.log`・`probe_qdom2_graft_b.log`・`probe_qdom2_graft_g2.log`）。第 4 の選択肢は接ぎ木の 7,678 組で使われ、段 `V` では一度も使われない。第 3 の選択肢は一度も使われない。
- 証明済み（`c2QFrameX_of_cut`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）: `C2QFrameX` を `C2QCut` と `T2C2RootRel4` から。
  - 段 `s` の切り口は `Ω_s` を含み、そこへの道が通る添字は `≥ s`（加数の中）か `> s`（`hi` の最上位の加数。これらは `≥ Ω_{s+1}`）だけである。だから `u ≤ s` のとき、段 `u` での `s` のどの成分も、段 `u` での切り口の成分である（`comps_cutsHG`・`comps_cutsNSG`。項の補題、公理は `propext`・`Quot.sound`）。`u ≤ V < s'`（`qnS_gt`）なので、`s'` の成分は `X'` の成分である。これが第 4 の選択肢になる。
  - 段 `V`: `ψ_V(X')` は標準形である。`X'` は `X_M` と等しいか `◁` で、`ψ_V(X_M) = o_M(r)` が標準形だからである（`qFO_of_state_lhd`）。だから段 `V` での `X'` の成分は、その中の `s'` の成分も含めて `< X'`。
  - 種類: `hi ≠ X'` ならば、`cut` は `PH3cKindG` の 3 つの種類の 1 つ（`s' ≠ 0`）。`hi = X'` で `X_M` の低い部分が 0 でなければ、種類は `eq`。`hi = X'` で低い部分が 0 ならば `X' = X_M`。この場合は `C2QFrameX` の欄 1 が許している。そのとき `q` の枠は書き換えられないからである（`X' < Y ≤ X_M`）。だから残りに不等式は要らない。
- 証明済み（`c2QFrame_of_X`、緑、同じ公理）: `C2QFrame` を `C2QFrameX`・`T2C2RootRel4`・`T2BelowAtV3U2` から。
  - `QPHs`: `PH3cKindG` は、子の引数が下がっても保たれる（`ph3cKindG_squeeze`: `X' < Y ≤ X_M` ならば、組 `(X', X_M)` から組 `(X', Y)` へ）。`Y ≤ X_M`: 枠が書き換えるとき `o_N(r) = ψ_V(H(s', Y))` で、`T2BelowAtV3U2` の種の事実が `o_N(r) ◁ o_M(r) = ψ_V(X_M)` を与えるので、`Y ≤ H(s', Y) < X_M`。だから、すべての `M[n]` での `q` の枠の種類は `r` の 2 つの状態の主張になり、`q` の明示的な値（反復 `σ^{n−1}(X_1)`）は要らない。
  - `QVSF` は欄 2 そのもの。
  - `QFC = FrameDom V X' s' (H s' Y)`: `X'` の成分は区間のどの `C` でも押さえられる。`X'` は `X_M` と等しいか `◁` で、`H(s', Y) < X_M` だからである。`X'` のある成分以下の `s'` の成分は、それと一緒に押さえられる。
- 証明済み（`lhd_of_cutLN`・`t2C2RootRel4_of_cutL`。緑。項の補題 `cutL_dom`・`cutLN_dom` の公理は `propext` だけ）: `t ≠ Y` の切り口 `CutLN s Y t` は `◁` である: `t ◁ Y`。G3 の切り口だけでは `◁` は出ない: 既存の `cutsNS_dom`（`V3T2CutDom.lean`）は、切り口と項の間のどの `C` でも、切り口のどの成分も 0 か `C` のある成分以下であることを、`s` の成分を除いて示す。置き換えられる添字の条件がこれを閉じる: その位置で `C` は `s ≤ w ≤ a` の加数 `ψ_w(…)` を持ち、`s ◁ a` が `s` の成分を `w` の成分で押さえる。証明は接頭辞の切り口の証明（`cutsPH_dom`・`cutsPNS_dom`）にならい、その場合分けの補題を使い回す。`c2QCut_of_cutL`: 欄 1（`hi = X_M`）と合わせて、`C2QCutL` は `C2QCut` を与える。`C2QCutL` は、`a = v_M(q)` の代わりに「`s' = a` または `s' ◁ a`」とした主張で、`qnS_lhdE` により `C2QCutA` から出る。
- 切り口の出どころ（未証明。この補題の証明が形式化すべき内容）。`CL M r = Lc0 ++ [c0]` で、`Lc0` の上の値は一致するので、同じ `B` で `X' = step(V, B, o_N(c0))`、`X_M = step(V, B, o_M(c0))`。`v_M(q) = V + ω^{S+1}`、`s' = V + ω^S`（`M` では `x` が `q` の bump の子で、`N` では最初の写しが `q` の数える子）。`M` と `N` の間で `q` より前の入力のうち変わるのは `v(q)` だけで、上げ `q − 1 → q` により `v(q − 1)` が読む: `o_M(q − 1) = Ω_{v_M(q)}`、`o_N(q − 1) = Ω_{s'}`。変化は 1 本の呼び出しの鎖に沿って `o(c0)` に届く（`../../../c2-kids` の `ChainInv`。そこで運ぶ関係は `≤`）。どの呼び出しでも変わる子は最後の子なので、置き換えた部分項の右には何もない。置き換えられる部分項は `o_M(q − 1) = Ω_{v_M(q)}` で、だから置き換えられる添字は `v_M(q)` になる。`C2QCutA` の証明は、この鎖に沿って `≤` の代わりに切り口を運ぶことになる: `step` と `H`（書き換える枠）、頭打ちの列の bump の項 `ω^{…}`、`sf` を通す。最小の例（`show_qframe.py`）: `V = ω`、`v_M(q) = ψ_ω(1)`、`s' = ψ_ω(0) = Ω_ω`、`X_M = Ω_{Ω_{ψ_ω(1)}}`、`X' = Ω_{Ω_{Ω_ω}} = Ω_{Ω_{s'}}`。
- 鎖に沿った証明のための測定（`probe_qpath.py`、ログ `probe_qpath.log`。C2 の行列 20,401 個。うち接ぎ木が 14,356 個。`n = 2`）で失敗 0: `r` の状態の 1 段下で、`c0` の値は同じ関係（内側の文法）にある: `o_N(c0) ∈ cutsHG s' (o_M(c0))`。`s' ≤ v_M(q)`（鎖の出発点: `Ω_{s'}` は `Ω_{v_M(q)}` の切り口）。`v_N(q) ≤ v_N(c0)`。最後のものが要るのは、内側の文法が `o(c0) = ψ_s(·)` の引数に入れるのは `s' ≤ s` のときだけだからである。`c0` と `q` は同じ列を持つ兄弟なので、これは `../../../sibling-v-le` と同じ型の主張になる。道の上で `c0` と `q − 1` の間にある列 `i` については、`s' ≤ v(i)` は 13,653 個の行列で偽である: そこでは鎖が bump の子を通り、その子たちは親の添字が読むので、切り口の位置は添字の中にある。
- 弱い残りと古い残り。`C2QCut`（置き換えられる添字の条件のない切り口）は、`T2C2RootRel4` を別の仮定とすれば、`q` の枠には足りる。`C2QFrameX`（3 欄: `X' = X_M` または `X'` と `X_M` の種類 `eq`・`pre`・`cut`、上の 2 つの支配の欄）は `C2QCut` から出て、これで足りる。`C2QFrameM`・`C2QFrameD` は偽の支配の欄を持つ。`C2QFrameW`: `QPHs`、`QFC`、および、枠が「`Y` の高い部分が 0 でない書き換え」をしないときだけの `QVSF`。`c2QFrame_of_W` が、これと `T2VRASeedC`（`../../../t2-copy-frames/vra-seed-c`）から `C2QFrame` を証明する。
- `C2QFrameX` の欄 2 は第 1 の選択肢だけには減らせない: 「段 `V` での `s'` のどの成分も `≤ Ω_s'`」は、測定した 4,959 個の行列のうち 3,346 個で偽（`probe_qframe.log`）。
- 測定したすべての組で、`q` の枠は書き換え、`X' ≠ 0`、その種類は `cut`、`Y` の低い部分は 0。
- 証明済み（`C2_qvalue`・`C2_qvalue_V`、緑）: `N = M[n]` での `q` の値を、`P = M[n − 1]` での `r` の値から。`v_N(q) = s' = qnS M ρ r L q = V + ω^S`、`v_P(r) = V`、`o_N(q) = ψ_s'(step(s', 0, s', σ(X_P)))`。ここで `σ = sh V s'`、`X_P` は `o_P(r)` の引数（`P` での `r` の状態。`n = 2` のとき `P = M.take x`）。`N` での `q` の数える子は `r` の最初の写し `x' = r + L` だけで（`C_qframe`）、写しの事実により `o_N(x') = ψ_s'(σ(X_P))`（`o_copy_root`、`copy_facts_gexp`）。これは `C_frameV3` のうち C1 の条件 `un` を使わない部分である。入口の定理は使っていない。
- 明示的な形の測定（`probe_qframe.py`、ログ `probe_qframe.log`。C2 の行列 4,959 個、`n = 2, 3, 4`、14,877 組、失敗 0）。`σ = sh V s'`、`X_m` = `M[m]` での `r` の状態（`X_1` は `M.take x` でのもの）、`Y_n` = `o_N(q)` の引数とする。このとき `s'` と `X'` は `n` によらない。`o_N(x')` の引数は `σ(X_{n−1})`。`Y_n = step(s', 0, s', σ(X_{n−1})) = σ(X_{n−1})`。`Y_n` の `Ω_{s'+1}` での低い部分は 0。`X' < Y_n`。`X_n = H(s', Y_n) = Y_n`。だから `X_n = σ^{n−1}(X_1)`: `r` の状態は C1 の場合と同じ反復で、`q` の枠は状態 `X'` と子 `ψ_s'(σ^{n−1}(X_1))` からなる。
- `q` の前の状態とこの反復との関係の測定（同じ probe、`n = 2`、4,959 個）: `X_1 < X'`、`X' ◁ σ(X_1)`（真に `◁`、厳密な判定）、`σ(X_1) < X_M`。
- C1（`x − 1` が上げない）の同じ枠は、`seed_frames_CV3`・`seed_frames_C3V3` で証明されている。明示的な値 `o_N(q) = ψ_s'(step(s', 0, s', σ(σ^{n−2} X_1)))` と、`seed_kind`・`SeedExt`、残り `CRel`・`T2SeedCBig`・`T2SeedCDom` を使う。C1 では `r` の子の値が `M.take x` と `N` で同じなので、`q` の前の状態は `X_1` そのものである。C2 では違い（`x − 1` は `N` では上げを持つが `M.take x` では持たない。最後の列は上げない）、`q` の前の状態は `X'` になる。C1 で明示的な値を与える `C_frameV3` は、C1 の条件 `un` を仮定している。
- `QPHs` への以前の道（明示的な値と `seed_kind`（`V3PSeedOG.lean`）を、`X_1` の代わりに `X'` で使う）は測定した（`probe_qframe.log` の「route:」の行）が、もう要らない: 組 `(X', X_M)` からのはさみうちが代わりになる。`SeedExt s' X' X_1` は偽（`X_1 < X'`）。
- ほかの担当の残り `T2VRASeedCLast2`（`V3ACpFSeedCDom.lean`、`../../../t2-copy-frames/vra-seed-c`）は、この同じ枠での `QVRAt` である。
- qn の場合には、偽の欄と同じ型の残り（`T2SeedQNDomF`、`../../qn-dom-f`）があり、これも接ぎ木の行列で偽である。そこでは最上位の定理の仮定が両立しないことが示されている。この補題の C2 の目標は、接ぎ木の C2 の行列で真と測定した。
