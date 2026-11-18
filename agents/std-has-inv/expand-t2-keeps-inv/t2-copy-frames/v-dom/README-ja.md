[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# v-dom

仮定 `hVD` は要らない: `f(s)` に現れる `V′` の成分は、`FDInW` の第 1 欄 `VDomF` で押さえられる（2026-11-19）

状態: ✅ 証明済み

## 補題

写しの枠 `(a, Lv, cv)` と段 `u ≤ V`（`T2VRAK` が与えるもの）で、`f = shf V V′`、`B = spArg(a, 0, ΣLv)`（子の前の状態）とする。`cv = ψ_s(y)`、`V < s`、ずらしたあとで枠が書き換わり（`σB < σy` かつ `Ω_{f(a)} < ψ_{f(s)}(σy)`）、`σy` の高い部分が `0` でないとき、`V′` の段 `u` の成分 `g` で `f(s)` の段 `u` の成分でもあるものはすべて、

`g ≤ Ω_{f(s)}`、または `g ≤ σB`、または（`u ≠ f(a)` かつ `g ≤ σB + Ω_{f(s)}`）、または `f(a)` の段 `u` の成分 `d` で `g ≤ d`。

ここで `V = v_P(r)`、`V′ = v_N(r + L)`、`a = v_P(i)`、`P = M[n − 1]`、`N = M[n]`、`f(x) = V′ + σ(x − V)`、`σ = sh V V′`。

Lean（2026-11-19 から）: `KVF`, `qVRAshK_KVF`, `t2VRAK_KVF_of`, `t2_small_of_framesVF`, `translation_order_res37`, `translation_surj_res47`（`V3TopVF.lean`）。前の主張: `VDomN`, `vDomN_of_vDomU`, `t2VRAK_vDomN_of_vDomU`, `KVRA3 = VDomN ∧ KAG2`, `qVRAshK_KVRA3` (`V3T2VRAK3.lean`)。最上位の定理では `T2AtV3 (fun M _ => T2VRAK VDomN M)`（仮定 `hVD`）。

## ツリー

- ✅ [shifted-tail](shifted-tail/README-ja.md) — 主張 `NestedKeepLow` は要らない（2026-11-19。v-dom を見よ）

## ポイント

- **要らない（2026-11-19、codex の作業 16。ここで確かめた。`V3TopVF.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）。** 写しの運びがこの上界を読むのは、`f(s)` の段 `u ≤ V` の成分 `g` で `V′` から来るものだけ。`g` は、`f(s)` が残す `V′` の先頭部分にあって `f(a)` もそれを残す（`VDomP.retained_comps`、仮定なし）か、`σ(s − V)` の中で出会う `V′` の先頭部分の成分（`VDomP.keep_prefix`）。後者では `VDomF V V′ a` が `g ≤ Ω_{f(a)} ≤ Ω_{f(s)}` か、`f(a)` の段 `u` の成分 `d` で `g ≤ d` を与える。`VDomF` は `FDInW`（[fd-inputs](../fd-shift/fd-inputs/README-ja.md)）の第 1 欄で、この場合分けの持つ前提（`cv = ψ_s(y)`、`V < s`、`P` での引き金）のもとで求められている。なので運び `qVRAshK_KVF` は `KVF =（書き換える枠での VDomF）∧ KAG2` を取り（`t2VRAK_KVF_of`、`t2_small_of_framesVF`）、最上位の定理 `translation_order_res37`・`translation_surj_res47` は `res36`・`res46` から `hVD` を除いたもの。主張 `VDomN` と子 `shifted-tail` は記録として下に残す。
- **2026-11-17 に言い直した。** 前の主張 `VDomU`（すべての写しの枠で、`V′` のすべての成分が `g ≤ Ω_{f(a)}`、`g ≤ σB`、または `f(a)` の成分以下）は、接いだ行列の族で偽: 成分 2,645,323 個のうち 476 個で破れる（`agents/std-has-inv` の `../../../probe_vdu_graft.py`、`vdu_graft.log`、`vdu_graft2.log`）。476 個はすべて書き換わらない写しの枠（`V < s` でなく、子は写しで動かない）にあり、使う側はそこを読まない。
- `VDomN` は、ただ 1 つの使う側が読むものそのものである。`qVRAshK_KVRA3`（`V3T2VRAK3.lean`）は、`P` の枠の `QVRAt` を `N` の写した枠へ運ぶ。上界を読むのは `V < s` の場合だけで（もう一方は矛盾）、ずらした子の書き換えの条件と高い部分を得たあと、`f(s) = V′ + σ(s − V)` の成分のうち `V′` から来るもの（`add` で残る `V′` の先頭部分と、`σ(s − V)` の中に出てくる `V′` の加数。`comps_sh_levA`）だけに対してである。結論は `f(s)` での直した `QVRAt` なので、第 1 の選択肢は `Ω_{f(s)}` で、自分の段より下では弱い選択肢 `σB + Ω_{f(s)}` が許される。`VDomU` から `VDomN` が出る（`vDomN_of_vDomU`。`Ω_{f(a)} ≤ Ω_{f(s)}` による）。
- 接いだ行列の族で測った（`../../../probe_vdu_need.py`、`vdu_need_graft.log`。標準形 162,926 個、`n = 2, 3`）: 使う側が読む枠の成分は 678,685 個で、どれも `f(s)` の成分。`VDomN` の失敗は 0。
- どの選択肢で成り立つか（`../../../probe_vdu_alt.py`、`vdu_alt_graft.log`）: 678,685 個すべてで第 4 の選択肢が `d = g` で成り立つ。`a = V`（350,882 個。このとき `f(a) = V′` なので、`V′` の成分はすべて `f(a)` の成分）か、`g` そのものが `f(a)` の段 `u` の成分（327,803 個）。証明の筋の候補: `V < a ≤ s`（引き金から `a ≤ s`）では、`σ(a − V)` の先頭は `σ(s − V)` の先頭以下なので、`f(a) = V′ + σ(a − V)` は、`f(s) = V′ + σ(s − V)` が残す `V′` の加数を少なくともすべて残す。`σ(s − V)` の中に出てくる `V′` の成分（`comps_sh_levA` の第 3 の場合）には、別の議論が要る。測定（`../../../probe_vdu_src.py`、`vdu_src_graft.log`）: `a ≠ V` の 327,803 個はすべて、`f(s)` に残る `V′` の先頭部分 `P_s` の成分で、`f(a)` に残る先頭部分 `P_a` の成分でもある。`σ(s − V)` の中にだけ現れる `V′` の成分はない。
- **帰着済み（2026-11-17、codex の作業 12。ここで確かめた）**: `VDomN` は `VDomTailN` から出る（`vDomN_of_tail`・`t2VRAK_vDomN_of_tail`、`V3VDomTail.lean`）: `a = V` の場合と、`f(s)` に残る `V′` の先頭部分の成分は証明済み。残りが子 `shifted-tail`。最上位の定理は `translation_order_res34`・`translation_surj_res44`（`V3TopVDom.lean`）。続けて（codex の作業 13）、使う側に、`comps_sh_levA` の第 3 の場合が要るものだけを求める写しの機構を与え（`qVRAshK_KVNested`、`V3VDomNested.lean`）、残りは `NestedKeepLow` になった: 最上位の定理は `translation_order_res35`・`translation_surj_res45`（`V3TopNested.lean`）。
- 全体の証明はまだない。下の帰着（`VDomU` について証明したもの）は偽の主張を通る: Lean で `VDomUR3`（前の子 `absorbed-at-base`）から `VDomU` が出る（`t2VRAK_VDomU_of_R3`）ので、`VDomUR3` も同じ接いだ行列で偽である。`VDomN` の証明は、枠が書き換わることを使う必要がある。
- 前の主張とその帰着（記録として残す。すべて `VDomU` について）:
  
  - **証明済み（`t2VRAK_VDomU_of_R3`、緑、公理は `propext`・`Classical.choice`・`Quot.sound`）**: `translation_order_res30` の仮定 `hVD` は、その型のまま、写しの枠での残り `VDomUR3` から出る。段: `VDomUR`（`t2VRAK_VDomU_of_R`）、`VDomUR2` = `VDomUR` を `V′` の形で分けたもの（`t2VRAK_VDomUR_of_2`）、`VDomUR3` = `VDomUR2` から `ε_0` より小さい加数を除いたもの（`t2VRAK_VDomUR2_of_3`）。帰着は項についての主張である（`vDomU_of_R`: 標準形の `V < V′`、標準形の `a`、`u ≤ V`）。行列から使うのは標準形と `V < V′` だけ（`t2CopyResV3`）。
  - `VDomUR`・`VDomUR2`・`VDomUR3` は、`VDomU` を `V′` の一部の加数（下の `AbsBase` を満たすもの）の成分だけに求めたものである。`VDomU` からこれらが出る（`vDomUR_of_vDomU`・`vDomUR2_of_vDomU`・`vDomUR3_of_vDomU`）。だから前の主張より強いものを示す必要はなく、`VDomU` の測定がそのまま当てはまる。
  - 欄は 1 つ: `∀ g ∈ comps u V′, …`。使う場所は 1 つ: `qVRAshK_KVRA3`（`V3T2VRAK3.lean` の `hVpart`）。`t2_small_of_framesV3U4`（`V3T2SmallV3U3.lean`）の `t2VRAK_KVRA3_of` を通る。使う側が `VDomU` を読むのは、`cv = ψ_s(y)`、`V < s`、書き換えの条件 `B < y`・`Ω_a < ψ_s(y)`、`y` の高い部分が 0 でないこと、を得たあとだけ。そういう枠だけで求める形でも足りる。`hVD` の型はすべての写しの枠で求めている。そういう枠に限っても、残りの場合はなくならない: `AbsBase` を満たす加数は、どちらの枠にも現れる（使う側が読む（枠, 段）の組 20,055 個で 815 件、読まない 30,989 個で 1,154 件。`probe_trig.py`、`probe_trig_cap.log`、16 集合・各 1,500 行列）。
  - 帰着のしくみ。`V′` の加数 `q` の成分 `g` について:
    - 1 歩（`vdu_step`）: `a − V` の先頭の添字 `s₀` が `V` より大きいとき、`s₀` での上界（`g ≤ Ω_{f(s₀)}`、または `g` は `f(s₀)` の成分以下）から、`a` での同じ上界が出る。`f(s₀)` は `f(a)` の加数の添字なので、`Ω_{f(s₀)} ≤ Ω_{f(a)}` で、`f(s₀)` の成分は `f(a)` の成分である。`desc V n a` はこの歩を繰り返す。`a* = desc V (size a) a`。
    - 底（`vdu_base`）: `a* − V = 0`、または先頭 `h = ψ_s(y)` が `s ≤ V`。このとき `f(a*) = V′ + (a* − V)` で、`q` は `f(a*)` に残る（成分は `f(a*)` の成分）か、吸収される（`q < h`）。
    - 吸収される `q` が無害な場合: `s ≤ u`（段 `u` の成分がない、または `q = ψ_s(y′)`、`s = u`、`y′ < y` で、標準形から `comps u q ≤ y′`）。`q` が `s` の加数（成分は `h` の添字 `s` の成分。`s = V` なら `V` のすべての加数がこれに当たる）。
    - 残りが `AbsBase V V′ u a* q`: 底で吸収される `q` で、`u < s`、かつ `s` の加数でないもの。残り `VDomUR` は、こういう `q` の成分に `VDomU` の 3 つの選択肢（`a*` でなく `a` でのもの）を求める。
  - 項の補題は Lean の前に総当たりで試した（`term_rec.py`）: 大きさ 5 以下の標準形すべて（組 `(V, V′, a, u)` 11,523,080 個）と、大きさ 8 以下の項から作った乱択の組 1,568,303 個（60% は `V′ = V + W`、`a = V + X`）。1 歩と帰着の失敗は 0（試験は `a*` での結論を使った。これは `a` での結論を含む）。残りそのものは項だけでは偽（`a*` での形は、乱択の組のうち 12,252 個で破れる）。
  - 行列から来る関係。15 集合・各 1,500 行列で測った（`probe4.py`、`probe4_cap.log`。根 9,707 個）: `V = v_M(r)`（`n = 2` でも）。`V′ = add V W` で、`W = 1`、または `r + L` が `q = P_0(x)` へ上がるとき `W = last(v_N(q))`。Lean では、すべての写しの枠で `V = v_M(r)`（`vP_eq_ctx`、`V3ACpVEdgeOff.lean`）、`V′ = V + 1` または `V′ = qnS M ρ r L q = V + ω^(1 + Σ M での q の bump の項のうち x より前のもの)`（`vx_shape_ctx`、`V3ACpVEdgeM.lean`。`vx_eq`・`vr_N`・`vq_eq_gexp` から）。`P_1(x) = r`（`par1_x_r`）。`VDomUR2` はこれを使う: `V′` の加数は、`V` の加数か、`1` か、上げの場合の `V′` の最後の加数 `W`。
  - 同じ標本で測った構造（`probe2.py`・`probe3.py`・`probe5.py`）: `V′` の成分で第 2 の選択肢 `sh B` が要るものはない。`Ω_{f(a)}` を超える成分は、いつも `f(a)` に残る `V′` の加数の中にある。底で吸収され、0 でない成分を持つ加数は、どれも無害な種類: 添字 `V` を通るもの（`s = V`）1,246 個、`s ≤ u` のもの 38 個。この標本では、`AbsBase` を満たす加数に 0 でない成分を持つものはない。ほかの行列にはある（この一覧の最後の、前の子 `absorbed-at-base`）。
  - 写しの枠での測定（`measure_res.py`、`n = 2, 3`、種 11 の乱択の標本）: `VDomU`、`VDomUR`、結論を `a*` でとった `VDomUR` の強い形、のどれも失敗 0。
    - 30 集合 `graftM36` … `graftC`。各 6,000 行列まで、13,000 以下なら集合全体（`measure_res_small.log`。スクリプトの第 1 版で、`VDomU` と強い形を測る。これらの集合のあとで止めた）: `t = 2` の行列 66,407 個、（枠, 段）の組 435,973 個。
    - 大きい集合を除く残りの 49 集合。各 2,500 行列（`measure_res_rest.log`）: 行列 27,507 個、組 161,106 個。
    - 大きい 5 集合 `std_b`・`expPt2`・`ext2n2`・`ext2`・`t2ext`。各 40,000 行列（`measure_res_big2.log`）: 行列 68,970 個、組 450,646 個。`graftA3` と `graftQ3` には `t = 2` の行列がない。
    - `VDomU` の前の測定: `tmp/claude/vdu_20261106.log`（`VDomF` が破れる 5 集合で 273,009 件）と、ほかの集合でのすべての段の `VDomF`（`tmp/claude/t2vrak86_20261106.log`）。
  - 前に試して通らなかった道（Lean にある）: すべての `M[n]` での行 1 の 1 段の形 `VAncStep` と `HVAncStd` は、接ぎ木の標準形で偽（`V3VAnc.lean`、`V3VAncStd.lean`、`Ytosk/desc.md` の「T2VAncStep は偽」）。すべての段での `VDomF` は `graftE` で 9 件破れる。項だけの主張は、`V` が `V′` の先頭部分でも偽（`vDomU_false`、項の大きさ 8〜9、`tmp/claude/vdomu_term.py`）。
  - このディレクトリの測定: `common.py`（`T2VRAK` が量化するとおりの枠）、`probe1.py`〜`probe6.py`、`probe_trig.py`、`measure_res.py`（目標と、残りの最初の形を 1 回で測る）、`measure_r3.py`（`VDomUR3` の場合）、`term_rec.py`、`one.py`、`show_ante.py`、`dump.py`。
  - 前の子 `absorbed-at-base`（`VDomUR3`、`V3ACpVSmall.lean`）: 下りの底で吸収される `V′` の加数のうち `ε_0` 以上のものの成分について `VDomU` を求めるもの。集合では実例 24 個と 51 個で、失敗 0。2026-11-17 に `hVD` を言い直したときにディレクトリを消した。README は git の履歴にある。
