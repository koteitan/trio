[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# shifted-tail

頭の低い `s − V` の入れ子の添字は、`f(a)` が残す先頭部分の中に収まる `V′` の先頭部分を残す（`NestedKeepLow`）

状態: 🚨 未証明

## 補題

`v-dom` の上界が読まれる写しの枠（`V < a`、`cv = ψ_s(y)`、`V < s`、ずらしたあとの引き金、高い部分が 0 でない。`VDomNested`）で、`nestedSubs V n (s − V)`（`σ` が `s − V` の中でどの深さでも出会う、`V` より上の添字）の添字 `t` のうち、`t − V` の頭が `V` 以下のもの（`¬ V < lev(t − V)`）について、

`keep(V′, σ(t − V))` は `keep(V′, σ(a − V))` の先頭部分。

`keep(V′, X)` は、`add V′ X` が残す `V′` の加数の先頭部分。

Lean: `NestedKeepLow`, `VDomNested`, `nestedSubs`, `nestedKeep_of_low`, `keep_sh_eq_z_of_moving_head`, `comps_sh_levA_keep`, `comps_sh_levA_nested_summand`, `qVRAshK_KVNested`, `t2_small_of_framesNested` (`V3VDomNested.lean`)。最上位の定理 `translation_order_res35`・`translation_surj_res45`（`V3TopNested.lean`）では `hVD : T2AtV3 (fun M _ => T2VRAK VDomNested M)`。この葉の前の形: `VDomTailN`（`V3VDomTail.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- **2026-11-17 に言い直した（codex の作業 13。ここで確かめた）。** `comps_sh_levA` の第 3 の場合の成分を、それを持ち込んだ入れ子の添字 `t` と、`keep(V′, σ(t − V))` の加数まで追う（`comps_sh_levA_keep`・`comps_sh_levA_nested_summand`）。ほかの成分は、使う側で `QVRAt` と `KG` が押さえる。`t − V` の頭が `V` より上なら `keep(V′, σ(t − V)) = 0`（`keep_sh_eq_z_of_moving_head`）なので、残るのは頭の低い入れ子の添字だけ。写しの機構 `qVRAshK_KVNested` は、`f(s)` に残る先頭部分と同じく `d = g` で閉じる。
- **接いだ族に実例がない**（`agents/std-has-inv` の `../../../../probe_nestedkeep.py`、`nestedkeep_graft.log`）: `V < a` の枠 39,246 個で、頭が `V` 以下の入れ子の添字は現れない。それが現れないことを示せば `hVD` は閉じる（codex の作業 14）。
- **前件が空になる理由**（2026-11-18、接いだ族で測った。測定器とログはこのディレクトリ）。`nestedSubs V n X` は、`X` の加数 `ψ_{s′}(y′)` に `V < s′` のときだけ入るので、`X` のすべての加数の添字が `V` 以下のときにちょうど空になる。枠 39,246 個すべてで、`s − V` に `V` より上の加数はない。入れ子の添字はそもそも 1 つもない（`probe_nested_src.py`、`nested_src_graft.log`）。なので `NestedKeepLow` は `TailLow V s`（`s − V` のすべての加数の添字が `V` 以下）から出る。
  - 枠のどの条件が効くか（`probe_tail_cond.py`、`tail_cond_graft.log`）: `V < s` だけでは、組 `(i, c)` 336,072 個のうち 43,470 個に `V` より上の加数がある。`V < a` も足すと 150,169 個のうち 17,088 個。`P` での引き金も足すと 40,367 個のうち 0 個。17,088 個ではすべて `o_P(c)` の引数が `y = 0`（`probe_tail_why.py`）: `c` の行 2 が 1 で `P_1(c) = i` のものが 13,191 個、`c` が繰り上げるものが 3,897 個。引き金の `B < y` は `y = 0` を除く。
  - 列の形（`probe_tail_col.py`、`tail_col_graft.log`）: `P` の列 `j ≥ r` で `V < v_P(j)`、`o_P(j) = ψ_{v_P(j)}(y)`、`y ≠ 0` のもの（守られた列も守られない列も、359,394 個）すべてで、`v_P(j) − V` の加数の添字は `V` 以下。`V` より上の加数を持つ列（57,930 個）はすべて `y = 0`。その加数の出どころ: 行 2 が 1 の列の `W = ω^(1 + 跳ねの項)` は、跳ねの子の子の `o` の段を持つ。繰り上げは `v(k)` の加数を写す。
  - 行 1 の祖先についての一般の事実ではない（`probe_tail_std.py`、`tail_std_graft.log`）: 族の標準形で、列 `i`、行 1 の真の祖先 `p`、`v(p) < v(c)` となる `i` の書き換える数える子 `c` の組 2,482,562 個のうち 222,487 個で、`v(c) − v(p)` に `v(p)` より上の加数がある。後ろの列 `j > c` について `p = P_2(j)` なら 6,176 個のうち 0 個（`probe_tail_row2.py`）。しかし写しの枠では、`N` に `c` より後ろで `P_2(j) = r` となる列はない（`probe_tail_j.py`）。なので証明は、`V = v(r)` で `r = P_2(x)` が段の根であることを使わなければならない。
- **項だけでは偽**（codex の作業 14。ここで確かめた。`V3NestedLowCex.lean`、公理は `propext`・`Quot.sound`）: `V = 1`、`t = V′ = 2`、`s = ψ_2(0)`、`a = ψ_1(0)`、`y = ψ_{s+1}(0)`、`Lv = []` は標準形で、`t` は `s − V` の入れ子の添字、`t − V = 1`（頭は段 `0 ≤ V`）。`VDomNested` の前件はすべて成り立ち、`keep(V′, σ(t − V)) = 2` は `keep(V′, σ(a − V)) = 0` の先頭部分でない（`not_vDomNested_term`）。だから証明には行列が要る: `s − V` の入れ子の添字 `t`（`s = v_P(c)`、`c` は保護された列 `i` の数える子）を写しのある列の値に結びつけ、そこから `V < lev(t − V)` を出す補題。`T2GuardVal`（保護された列が読む保護のない列の値は `≤ V`）と `gv_gt`（保護された列の値は `> V`）では出ない: `t = V + 1` は `V < t` だが頭が低い。
- 下のポイントは前の形 `VDomTailN` について。
- どこから来たか（2026-11-17、codex の作業 12。ここで確かめた）: `VDomN` は、これらの成分を除いて証明された。`a = V` の場合は `f(a) = V′` なので閉じる（`vDomN_self`）。`V < a` では、残る先頭部分 `keep(V′, σ(s − V))` の成分は `f(a)` の成分である。`a ≤ s` なので、`f(a)` は少なくともその先頭部分を残すから（`VDomP.retained_comps`）。`VDomTailN` は `VDomN` より弱い（`vDomTailN_of_N`）。
- 測定: 前件は接いだ族に実例がない。使う側が読む `a ≠ V` の成分 327,803 個はすべて、`f(s)` に残る先頭部分にある（`agents/std-has-inv` の `../../../../probe_vdu_src.py`、`vdu_src_graft.log`）。
- Lean でこういう成分が出てくる道: `comps_sh_levA`（`V3T2VRAK.lean`）の第 3 の場合、つまり `s − V` に出てくる添字 `t > V` の入れ子の添字 `f(t) = add V′ σ(t − V)` の中で出会う `V′` の加数。または、ほかの 2 つの場合から来る `σ(s − V)` の成分で、値が `V′` の成分に等しいもの。前者について測った（`../../../../probe_vdu_shape.py`、`vdu_shape_graft.log`）: `V < a` の枠 39,246 個すべてで、そういう `t` について `f(t)` に残る `V′` の先頭部分は、`f(a)` に残る先頭部分の先頭部分。また 39,183 個の枠で `s` は `a` で始まる（`a` の加数は `s` の加数の先頭部分）。
- 道の候補: `comps_sh_levA` の第 3 の場合を、入れ子の添字 `t` と `keep(V′, σ(t − V))` の加数 `q` を名指す形に細かくする。後者の種類の成分は使う側で上界がいらないこと（そこでは `KG` と `QVRAt` が扱う）を示す。入れ子の `t` について「`keep(V′, σ(t − V))` は `keep(V′, σ(a − V))` の先頭部分」を証明するか、残りとして述べる。
