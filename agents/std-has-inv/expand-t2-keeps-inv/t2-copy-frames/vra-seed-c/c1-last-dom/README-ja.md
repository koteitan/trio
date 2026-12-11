[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c1-last-dom

C1 の場合: `M[n]` での `q` の枠は `VSmallRAll` の条件を満たす。`X₁` に現れる `qnS` の成分と、`M.take x` での `r` の段から（`C1Lit`、`C1LevT`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

C1 の場合: `P_0(x) = q ≠ r`、`q` は `r` の最後の数える子でなく、`upg M (x − 1) = none`。`V = v_M(r)`、`s′ = qnS = V + ω^(1 + x より前の q の子の bump の項)`、`τ` を `M.take x` の評価、`X₁ = t2X1 M r L τ = spArg(v_τ(r), 0, Σ o_τ(d))`（`d` は `M.take x` での `r` の数える子）とする。`M` での `r` の段 `u` で `u ≤ V` のものと、`s′` の段 `u` の成分 `g` について:

`g ≤ Ω_{s′}`、または `g ≤ X₁`、または `g` は `V` の段 `u` の成分以下である。

Lean: `T2VRACDomT`, `t2VRASeedCLast_of_dom` (`V3ACpFSeedCDom.lean`), `qnS`, `t2X1`, `seed_last_CV3` (`V3SeedVF.lean`)。第 2 の道: `C1Lit`, `C1LevT`, `x1_high`, `x1_closed`, `t2VRASeedCLast_of_lit`, `hSC_res_lit` (`V3ACpFSeedCLit.lean`)

## ツリー

- ✅ [c1-top-nokid](c1-top-nokid/README-ja.md) — C1 の場合: `M.take x` での `r` の最後の数える子 `c₀` がトップなら、`c₀` は数える子を持たない（`C1TopNoKid`）
- ✅ [c1-lit-untop](c1-lit-untop/README-ja.md) — `c₀` がトップでない C1 の場合: `M.take x` での `r` の段の `qnS` の成分は、`V` か `X₁` の成分（`C1LitU`）
- 🟡 [c1-lev-t](c1-lev-t/README-ja.md) — C1 の場合: `M.take x` と `M` での `r` の引数は、`M` で書き換える枠ではいつも続く枠の鎖で作られる（`C1ArgChZ`）。`v(b)` についての欄を除き段の欄を `b` が `D` の中の `b + 1` に昇格するところだけにした `c₀` からの鎖（`C1ArgChZ8`）と、落とした行列の `D` の `q` 以外の列での吸収（`C1AbsW`）に帰着した

## ポイント

- **言い直して帰着した（2026-11-19、codex の作業 18・19。ここで確かめた）。** `hSC` の C1 の部分は、いまは第 2 の道で取る: `t2VRASeedCLast_of_lit` は `C1Lit` と `C1LevT` を要り、`C1Lit` は `C1TopNoKid` と `C1LitU` から出る（`c1Lit_of`、`V3C1Lit.lean`）。最上位の定理 `translation_order_res39`・`translation_surj_res49`（`V3TopC1.lean`）は、`hSC` の代わりに `C1TopNoKid`・`C1LitU`・`C1LevT` と C2 の葉 `T2VRASeedCLast2` を取る（`hSC_res_c1`。種の事実 `SeedPFResV3` は、狭い種の束の C2 の欄から `hSC` なしで出る: `hPF_of_Q22`）。`C1TopNoKid` は証明済み（`c1TopNoKid_holds`、`V3C1NoKid.lean`）、`C1LitU` も証明済み（2026-12-11、`c1LitU_jump`、`V3C1Jump.lean`、[c1-lit-untop](c1-lit-untop/README-ja.md)）なので、この節の未証明の入力は `C1LevT` だけ。2026-12-11 からは、道の段を `M` で取った同じ主張 `C1LevTM` から出す（`c1LevT_of_M`、`V3C1LevM.lean`）。さらに `C1LevTM` は枠ごとの `C1AncRwY` から出す（`c1LevTM_of_ancY`、`V3C1LevA.lean`）。`C1AncRwY` は偽と分かり、同じ日に `r` の下の枠の鎖に置き換えた。この節の未証明の入力はいまは `C1ArgChZ2` と `C1AbsW`（最上位の定理 `translation_order_res83`・`translation_surj_res93`。[c1-lev-t](c1-lev-t/README-ja.md) を参照）。このディレクトリの前の主張 `T2VRACDomT`（第 1 の道）はもう使わない。それについての下のポイントは記録として残す。
- **`C1Lit` が成り立つ理由（2026-11-19。`probe_c1src.py`・`probe_c1path.py`・`probe_x1tail.py`。`ext1x_t2`・`expP_t2_C`・接いだ族のログ `c1src_*.log`・`c1path_*.log`・`x1tail_*.log`。そこにある C1 の行列 99,670 個すべて）。** `qnS = V + W`、`W = ω^(1 + x より前の q の bump 項)`、`T = M.take x` と書く。どの場合も `qnS = v_T(q)`、`P_1(q) = r` で、`T` で `q` へ上がる列は `q − 1` だけ、`v_T(q − 1) = v_T(P_1(q − 1)) + W`。`W` の成分は、`q − 1` からの行 0 の道に沿って字のまま `X₁` に届く。道の形は 3 つ: (A) `q − 1` は `c₀` の bump の子 `b` の最後の子、`b` は `c₀` の最後の子、`c₀` はトップ（78,940 個）。(B) 同じことが `c₀` のあとの数えない兄弟 `c′` の下で起き、そこから decP の兄弟の鎖（`DecPShape2`: `w′ − 1` が `w′` へ上がり、`w` の最後の bump の子の下にある）をたどる（20,469 個）。(C) `c₀` はトップでなく、`q − 1` は `c₀` の最後の数える子（261 個。`std_b` の全体ではトップでない場合は 5,794 個で、`q − 1` は長さ 1〜6 の最後の子の道の終わりにある。[c1-lit-untop](c1-lit-untop/README-ja.md) を見よ）。`X₁` はいつも加数 `o_T(c₀)` で終わる: `c₀` がトップなら数える子がないので引数は `0` で、`r` の `c₀` での枠は書き換わらない。そうでなければ `c₀` の最後の数える子 `d` は `P_1(d) ≠ c₀`、`v_T(d) ≤ v_T(c₀)` なので、書き換えの切り取りは `o_T(d)` を落として `o_T(c₀)` を残す。なので A と B では、`C1Lit` は decP の鎖を、不等式の代わりに字のままの成分で運べば出る。形の事実「トップの `c₀` は `T` で数える子を持たない」（`C1TopNoKid`）を使う。C は `C1LitU` として残す。
  - **証明した（codex の作業 18。ここで確かめた。`V3C1Lit.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）**: `c1Lit_top`（A と B。`decP_of_split2` の帰納法で、`DecPShape2` は `decPShape2_of_colEq` と `decPColEq_holds` から。最後の子であることは部分木の区間から）と、`c1Lit_of : C1TopNoKid M → C1LitU M ρ → C1Lit M ρ`。
  - `C1TopNoKid` は証明済み（2026-11-20、codex の作業 22、`V3C1NoKid.lean`）: トップの列の子はすべて bump の子で、`Inv3W` の欄 `R0P`・`Z2`・`SibDec`・`Z1C`・`BumpE2` だけから出る（[c1-top-nokid](c1-top-nokid/README-ja.md)）。前の測定（`probe_c0kids.py`、`c0kids_*.log`）: 3 つの集合のトップの `c₀`（99,409 個）のすべてで `col c₀ = col q`。
- この主張には `n` も `M[n]` も現れない。`T2VRAQNDom`（qn の場合、[vra-qn-dom](../../vra-qn-dom/README-ja.md)）の C1 版である: `s′` と段は同じで、状態が `M` での `q` の前の状態でなく `M.take x` の `X₁` になる。
- 使う側: `t2VRASeedCLast_of_dom`。`M[n]` では `o_N(q) = ψ_{s′}(…)` で、`q` の前の状態は `X₁` である（`seed_last_CV3`）。だからこの主張は `q` の枠での `QVRAt` である。段 `u = V` だけの形が `T2SeedCDomR`（`V3CDomR.lean`）で、そこでは第 3 の選択肢は空である。
- `../probe_seedc.py`（欄 DomT）で、100 MB 未満の 79 集合の上限つきの標本（C1 の行列 1,317 個）を測った: `M` での `r` の段の成分 47,942 個で失敗 0。
- `M[n]` で引き金の立つ `q` の枠では、`M[n]` での `r` の段の `s′` の成分はどれも `q` の前の状態以下である（欄 BL）: 95,884 成分で失敗 0。つまり測った範囲では第 2 の選択肢だけで成り立つ。これはすべての成分についての主張ではない: 段 `0`（一般には `r` の段でない）では 113,128 成分のうち 32 個が状態より上にある（欄 B0）。
- `Ytosk/redesign.md` に書かれている C1 の構造（そこで Lean で証明済み。ここでは確かめ直していない）: `x = bump q`。`q` は `r` の最後の子で、`M` でも `M.take x` でも数えない（上げ先で、詰まっている）。`r` の最後の数える子 `c₀` から `q` までの兄弟は同じ列で、`q` より前のどの兄弟 `w` も `v(w) > qnS` である（`decP`・`c_hi_of_decP`・`decPColEq_holds`）。
- `c₀` の枠で、高い部分が 0 でない引き金が立つことはほとんどない（（枠, 段）の対 3,460 個のうち 6 個）。だから `c₀` の枠での `VSmallRAll` からはこの上界は出ない。
- 第 2 の道。1 段は証明済みである（`V3ACpFSeedCLit.lean`）。`T = M.take x` とする。
  - 証明済み（`x1_high`・`x1_closed`）: `X₁` の加数はどれも `Ω_{V+1}` 以上で（`decP` から）、`r` は `T` の最後の列の祖先である。だから `T` での `r` の段 `u` はどれも、`o_T(k) = ψ_u(X₁)` となる列 `k` の `v_T(k)` であり（エージェント QN の補題 `frame_up`・`path_arg`、`V3AQNPath.lean`。`Ytosk.ACpF` に写してある）、`o_T(k)` の標準形から、`X₁` の段 `u` の成分はどれも `X₁` より小さい。
  - すると `M[n]` での `q` の枠は 2 つの残りから出る（`t2VRASeedCLast_of_lit`・`hSC_res_lit`）: `C1Lit`（`T` での `r` の段 `u ≤ V` で、`s′` の成分は `V` か `X₁` の段 `u` の成分である。`M` と `T` だけの主張で、不等式はない）と `C1LevT`（`M[n]` での `r` の道の段 `u ≤ V` は `T` での `r` の段である。`r` 自身の段 `v_N(r) = V = v_T(r)` には何も要らない）。この道では `T2VRACDomT` も `T2VRAPre` も使わない。
  - `probe_c1.py` で、100 MB 未満の 79 集合の上限つきの標本を測った（集合ごとに行列 1,500 個、C1 の行列 3,105 個。`c1_small_cap1500.log`）: `C1Lit` は 116,092 成分で失敗 0。`C1LevT` は 6,210 件（`n = 2, 3`）で失敗 0。`M` での `r` の段 `u ≤ V` は `T` での `r` の段である: 3,105 件で失敗 0。エージェント QN の接ぎ木の行列（C1 が 1,093 個。`c1_graft3.log`）: `C1Lit` は 18,320 成分で失敗 0、`C1LevT` は 2,186 件で失敗 0。これらの接ぎ木の第 2 世代（C1 が 98 個。`c1_gen2.log`）: 1,950 成分と 196 件で失敗 0。
  - `C1LevT` は易しい向きの逆である: `T` での `r` の値は `M[n]` での値より小さく、`r` の上の枠が書き換わるのは、その状態 `B` が渡される引数（`T` では `X₁`、`M[n]` では `σ^{n−1} X₁`）より小さいときである。`probe_sw.py` で、`r` の道に沿った `r` の上の枠を測った（`sw_small_cap1500.log`。行列 3,105 個で 4,197 枠。道は、状態が `σ² X₁` より小さいあいだたどる）: `B = 0` が 2,681 枠、`0 < B < X₁` が 1,054、`B ≥ σ² X₁` が 441、`X₁ ≤ B < σ² X₁` が 21。この 21 では、状態は `M[3]` の引数より小さく、`T` の引数より小さくない。そこに段 `u ≤ V` は現れない（同じ標本で `C1LevT` は失敗 0）。
- `T2VRACDomT` にも `C1Lit`・`C1LevT` にも、これ以上は手をつけていない。
- **`C1LevT` は偽だった（2026-12-11。[c1-lev-t](c1-lev-t/README-ja.md)）。** 15 列の標準形で、`0` は `M[n]` での `r` の道の段で、`T` での `r` の段でない（根での `r` の枠が `T` では等しくなる）。`C1LevT` はいま、`T` での `r` の段であるか、`u` での `q` の枠の条件 `C1DomAt`（`QVRAt` の結論）を求め、`t2VRASeedCLast_of_lit` はそれをそのまま使う。`C1Lit` は段の前提なしで成り立つ（`c1LitA_holds`、`V3C1LevX.lean`）。
