[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-lit-untop

`c₀` がトップでない C1 の場合: `M.take x` での `r` の段の `qnS` の成分は、`V` か `X₁` の成分（`C1LitU`）

状態: ✅ 証明済み（2026-12-11）

## 補題

C1 の場合、`T = M.take x`、`CL_T(r) = Lc ++ [c₀]` で `c₀` は `T` でトップでない、`V = v_M(r)`、`X₁ = t2X1 M r L τ`。`T` での `r` の段 `u ≤ V` と、`qnS` の段 `u` の成分 `g` のすべてについて: `g` は `V` の段 `u` の成分か、`X₁` の段 `u` の成分。

Lean: `C1LitU`、`c1LitU_jump`（`V3C1Jump.lean`、名前空間 `Ytosk.ACpF`。公理 `propext`、`Classical.choice`、`Quot.sound`）、`hLU_holds`。すべての `c₀` についての主張は `C1Lit`（`V3ACpFSeedCLit.lean`）。

## ツリー

子はない。この補題は証明済み。

## ポイント

- **跳ぶ道に沿って証明した（2026-12-11、`V3C1Jump.lean`）。** `qnS = V + W` と書き、`W` の段 `u` の成分 `g` を取る。`upg M (q − 1) = q`（`c1_upg_pred`）なので `g` は `v_T(q − 1)` の成分。`c₀` から `q − 1` へ下る道はある（`anc_c0_qm1`: `c₀` と `q` の間に `r` の子はない、`no_mid_untop`）。道の段 `e → d` は bump の段、数える子、トップな上昇先のどれか。列 `e` で運ぶ主張は
  S(e): `g ∈ comps_u(arg o_T(e))`、または（`e` がトップで `g ∈ comps_u(v_T(e))`）。
  `t − e` についての帰納法で次の 2 つを示す。
  - A(e, t): `t` は `e` の部分木の最後の列、`t` は子を持たない、`e2(t) ≠ 1`、`r ≤₁ t`、`g ∈ comps_u(v_T(t))` ⇒ S(e)。`e = t` なら `e` は子を持たずトップ。そうでなければ `e` の最後の子 `d`（`c1_last_on_path`）で B(e, d, t) を使う。
  - B(e, d, t): `d` は `e` の子、`t` は `d` の部分木の最後、`d` より後の `e` の子はすべてトップな上昇先 ⇒ S(e)。`d` の種類で分ける。
    - `d` が bump の子。このとき `d` は `e` の最後の子: 後の子 `d′` は `d′ − 1` から上昇し（`UAT`）、`d′ − 1` は `d′` の直前の兄弟の部分木の最後で（`jump_sib`）、その兄弟は bump の子ではありえない（`no_jump_after_bump`）。よって `e` はトップ。`d` の子で `t` へ向かう `c` について A(c, t) と `o_T` から `g ∈ comps_u(o_T(c))`、`bump_link_v` から `g ∈ comps_u(v_T(e))`。
    - `d` が数える子。このとき `d` は `e` の最後の数える子（後の子はトップな上昇先で数えない）で、`arg o_T(e) = step(…, v_T(d), arg o_T(d))`（`c1_arg_last_step`）。A(d, t) から: `arg o_T(d)` の成分は step を越えて残る（`comps_step_of_arg`）。`d` がトップなら `arg o_T(d) = 0` で step は発火せず、`o_T(d)` は `arg o_T(e)` の加数（`keep_topped`）。
    - `d` がトップな上昇先（跳ぶ）。`arg o_T(d) = 0`（`argT_topped`）なので A(d, t) から `g ∈ comps_u(v_T(d))`。`UAT` から `upg(d − 1) = d`（`upg_prev_of_topped`）、よって `v_T(d − 1) = v_T(d)`（`v_upg_takeG`）。列 `d − 1` は `d` の直前の兄弟 `b′` の部分木の最後で、子を持たず、`e2(d − 1) ≠ 1`（`upg_e12`）、`P_1(d − 1) = P_1(d)`（`upg_spec`）なので `r ≤₁ d − 1`。`(d − 1) − e < t − e` で B(e, b′, d − 1) が使える。
  - 段: `r ≤₁ a` の列 `a` では `v_T(a) ≥ v_T(r) = V ≥ u`（`v_le_of_le1`。`le1_window` で `r ≤₁ ·` は道の上の祖先に閉じる）。これで `v_T(a)` や `arg o_T(a)` の成分が `o_T(a)` の成分になる（`comps_psi_mem_of`）。
  - 最後に A(c₀, q − 1) と `c₀` がトップでないことから `g ∈ comps_u(arg o_T(c₀))`。`X₁` の最後の step がそれを残す（`c1_arg_last_step`、`comps_step_of_arg`）。
  最上位の定理 `translation_order_res68`、`translation_surj_res78`（`V3C1Jump.lean`）は、`res43`、`res53` に `C1LitU` の証明と、`C2ChainPathR14` からの C2 の入力（`res65`、`res75` と同じ。`BumpOnly` は証明済み）を入れたもの。`hP` も `hBO` も持たない。
- **以前の葉 `C1UntopPath` は偽**（2026-12-11、残り `C1UntopLinks` とともにここへたたんだ）。主張は「`c₀` から `q − 1` への道の bump でない段はすべて数える子」。18 列の標準形（SRO 未満。`V3C1LinksCex.lean` の `standard` が SRO からの 120 回の展開で確かめる）
  `N = (0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(1,1,1)(2,1,1)`
  （C1 で `r = 0`、`L = 17`、`q = 16`、`CL_T(0) = [1, 7]`、`c₀ = 7`）で道は `7 → 8 → 9 → 13 → 14 → 15`、段 `9 → 13` はどちらでもない: `13 = upg(12)` はトップで、`col(13) = (3,2,1) ≠ bump(9) = (3,1,1)`（`not_links`、`not_path`）。`C1LitU` はそこで成り立つ。`std_b`（14 列まで）にはこの形がなかった。よって最上位の定理 `translation_order_res47`〜`res67`、`translation_surj_res57`〜`res77` は偽の仮定（`hP` か `hPL`）に依り、使わない。帰着 `c1LitU_of_keep`（`V3C1Keep.lean`、`C1UntopPath` と `C1Keep` から。codex の作業 23〜26）、`C1Keep` の証明（`c1Keep_of`、`c1KeepBot_of`。以前の節 `c1-keep`）、`C1UntopPath2` の第 3 の部分の証明（`RowK`、`rowK_std`、`V3InvK.lean`）は Lean に残るが、もう使わない。`C1UntopPath` の第 1 の部分（`q − 1` は `c₀` の下）は証明済みで、上で使う（`anc_c0_qm1`、`V3C2NoMid.lean`）。
- 跳ぶ道を測った（`probe_jump_path.py`: 欄 `jump`、`stay`、`sib`、`keep`、`lev`、`carry`。入力は `probe_untop_chain.py` が書くトップでない行列）。失敗 0: `N` と 21 列の変形（跳びがそれぞれ 1）。`std_b` の床から `gen_beam.py` で作った 270,082 個（18 列まで、長さごとに 5,000 個）でトップでない `c₀` が 117（跳びなし）。`N` の展開の跡の接頭辞から作った 1,230,951 個（20 列まで、長さごとに 30,000 個）でトップでない `c₀` が 1,129（跳び 1、運んだ成分 2,213）。`gen_beam.py` は標準形の幅優先の生成を長さごとに決まった個数へ間引く。`N` の近くの網羅の生成は長さごとに約 1.45 倍で、届かない。`gen_walk.py`（展開の乱歩）は C1 にほとんど届かず、使っていない。
- 跳びのために試して偽だった規則: `BumpP1`（列 `w` が bump の子を持てば、`P_1(w)` の行 2 は `1` か行 1 は `0`。`probe_bumpp1.py`）。`std_a` で失敗 3,871。例 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)`。
- 以前の葉のための測定（スクリプトとログは `c1-untop-path` からここへ移した）: `c₀` の部分木と道の列の部分木の接ぎ木（`graft_c1dup.py`、`untop_chain_c1graft.log`: 21,240 個の標準形で失敗 0）、行の規則 `RowK`（`probe_row2_rule.py`、`row2_rule_std_b.log`）、数えない段の下の形（`probe_upgtop_subtree.py`、`upgtop_subtree_std_b.log`、`upgtop_subtree_std_low10.log`）。
- **2026-11-19 の道は偽**: `C1UntopShape`（`q − 1` は `c₀` の最後の子で、数える子で、`q` へ上がる。codex の作業 21、`V3TopC1U.lean`）。標準形 `(0,0,0)(1,1,1)(2,1,1)(2,1,0)(3,1,0)(1,1,1)(2,1,1)`（SRO より下。C1 で `r = 0`、`q = 5`、`c₀ = 1`）では、道は `c₀ = 1 → 3 → 4 = q − 1`。`tmp/top/std_b.pkl` の全体では、トップでない `c₀` 5,794 個のうち 2,481 個（道の長さが 2 以上のもの）で偽。前の集合の 261 個は、どれも長さ 1。第 3 の部分 `upg M (q − 1) = q` は、すべての C1 の枠で成り立つ（`c1_upg_pred`）。2026-11-20、いまの帰着の前に、最上位の定理は `C1LitU` に戻した（`translation_order_res43`・`translation_surj_res53`、`V3TopC1LU.lean`）。
- ほかに 2 つの形が `std_b` で偽で、使っていない: 道の段はすべて数える子（bump の段が 26。例 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(1,1,1)(2,1,1)`、道 `4 → 6 → 7 → 8 → 9` で `8 = bump 7`）。`X₁` は加数 `o_T(c₀)` を持つ（44 個で偽: `X₁` の最後の一歩で引き金が引かれ、`o_T(c₀)` の引数の低い部分が `0`）。
- 使っていない道: 一般の事実 `HLastKid`（どの標準形でも、`a` の最後の子 `b` が bump の子でなければ、段 `u ≤ v(a)` での `o(b)` の成分は `o(a)` の成分。`probe_lastkid.py`、`lastkid_all_levels_std_b.log`: `std_b` のそのような組 46,448,000 個のすべてで、すべての段 `u ≤ v(a)` で失敗 0（段 `0` と `o(a)`・`o(b)` に現れる添字ですべてを尽くす）。最初の版 `lastkid_std_b.log` は段 `0` と `v(c)` で、同じ数）。`C1UntopEnd` と合わせると、成分を道のすべての列の `o_T(a)` に運ぶ（`c1_path_comps`、`V3C1LitChain.lean`）が、`X₁` の最後の一歩が要る `o_T(c₀)` の引数には運ばない: 「`o_T(l₁)` の成分はすべて `o_T(c₀)` の引数の成分」は、トップでない `c₀` 5,794 個のうち 806 個で偽。
- `probe_untop_chain.py`（2 つの葉と運ぶ主張の欄で失敗 0。ログ `untop_chain_*.log`）で測った: `std_b` の全体（トップでない `c₀` 5,794 個）、接いだ族（219）、`tmp/claude/expP_t2_C.pkl`（42）。`tmp/claude/ext1x_t2.pkl` にはトップでない `c₀` がない。`C1LitU` は `W` の成分 11,769 + 86 + 8 個のすべてで成り立つ。
