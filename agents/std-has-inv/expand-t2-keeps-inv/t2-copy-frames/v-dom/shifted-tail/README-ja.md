[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# shifted-tail

主張 `NestedKeepLow` は要らない（2026-11-19。v-dom を見よ）

状態: ✅ 証明済み

## 補題

`v-dom` の上界が読まれる写しの枠（`V < a`、`cv = ψ_s(y)`、`V < s`、ずらしたあとの引き金、高い部分が 0 でない。`VDomNested`）で、`nestedSubs V n (s − V)`（`σ` が `s − V` の中でどの深さでも出会う、`V` より上の添字）の添字 `t` のうち、`t − V` の頭が `V` 以下のもの（`¬ V < lev(t − V)`）について、

`keep(V′, σ(t − V))` は `keep(V′, σ(a − V))` の先頭部分。

`keep(V′, X)` は、`add V′ X` が残す `V′` の加数の先頭部分。

Lean: `NestedKeepLow`, `VDomNested`, `nestedSubs`, `nestedKeep_of_low`, `keep_sh_eq_z_of_moving_head`, `comps_sh_levA_keep`, `comps_sh_levA_nested_summand`, `qVRAshK_KVNested`, `t2_small_of_framesNested` (`V3VDomNested.lean`)。最上位の定理 `translation_order_res35`・`translation_surj_res45`（`V3TopNested.lean`）では `hVD : T2AtV3 (fun M _ => T2VRAK VDomNested M)`。この葉の前の形: `VDomTailN`（`V3VDomTail.lean`）。

## ツリー

子はない。この補題は葉である。

## ポイント

- **要らない（2026-11-19）。** 親の仮定 `hVD` を最上位の定理から除いた（codex の作業 16、`V3TopVF.lean`。[v-dom](../README-ja.md) を見よ）: 入れ子の添字で注入される成分は `V′` の成分で、`VDomF`（`FDInW` の第 1 欄）がそれを押さえる。下の主張（`NestedKeepLow`、このディレクトリの前の補題）と測定は記録として残す。測ったすべての場合で成り立っていた。
- **2026-11-17 に言い直した（codex の作業 13。ここで確かめた）。** `comps_sh_levA` の第 3 の場合の成分を、それを持ち込んだ入れ子の添字 `t` と、`keep(V′, σ(t − V))` の加数まで追う（`comps_sh_levA_keep`・`comps_sh_levA_nested_summand`）。ほかの成分は、使う側で `QVRAt` と `KG` が押さえる。`t − V` の頭が `V` より上なら `keep(V′, σ(t − V)) = 0`（`keep_sh_eq_z_of_moving_head`）なので、残るのは頭の低い入れ子の添字だけ。写しの機構 `qVRAshK_KVNested` は、`f(s)` に残る先頭部分と同じく `d = g` で閉じる。
- **前件は起きる**（2026-11-18）。接いだ族には実例がない（`agents/std-has-inv` の `../../../../probe_nestedkeep.py`、`nestedkeep_graft.log`: `V < a` の枠 39,246 個で、頭が `V` 以下の入れ子の添字は現れない）。しかし `tmp/claude/ext1x_t2.pkl`（1 列伸ばした段 `t = 2` の行列 225,514 個）にはある: 枠 126 個、頭の低い入れ子の添字 528 個で、そのすべてで `NestedKeepLow` は成り立つ（`nestedkeep_ext1x_t2.log`）。`tmp/claude/expP_t2_C.pkl`（92,388 個）にはない（`nestedkeep_expP_t2_C.log`）。最小の枠: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(5,1,0)(4,2,0)(5,3,1)(6,3,1)(7,1,0)(7,1,0)(1,1,1)`、`n = 2`、列 `i = 5`、子 `c = 6`: `V = 0`、`a = ω`、`s = ψ_ω(ψ_ω(ψ_ω(0)))`。入れ子の添字 `t = ω` は `t − V = ω` で段 `0`、`t − V = a − V` なので `keep(V′, σ(t − V)) = keep(V′, σ(a − V))`。なので前件が起きないことは示せない。先頭部分の関係を示さなければならない。
  - そこでなぜ成り立つか（`probe_nested_head.py`・`probe_nested_keepz.py`。`nested_head_ext1x_t2.log`・`nested_keepz_ext1x_t2.log`）: 頭の低い入れ子の添字 528 個はすべて `V = 0` で、そのすべてで `keep(V′, σ(t − V)) = 0`（`KeepZ`: `σ(t − V)` の頭が `V′` の先頭の加数より上。例では `V′ = 1`、`t = ω`）。頭の比較では出ない: `head(t − V) ≥ head(a − V)` は 396 個で偽。そこでは `a − V` の頭が `V` より上なので、`keep(V′, σ(a − V)) = 0` でもある。`t − V = a − V` が 84 個、`a − V` が `t − V` の真の先頭部分が 48 個、どちらでもないものが 396 個。`V = 0`、`V′ = 1` なら、`KeepZ` は「`t` の頭が `1` でない」と同じ。下の項だけの反例はちょうど `t − V = 1` である。
  - `tmp/claude/expP_t2.pkl`（2,460,115 個。`nested_keepz_expP_t2.log`）でも同じ: 頭の低い入れ子の添字 15,219 個、すべて `V = 0` で、そのすべてで `KeepZ` が成り立つので `NestedKeepLow` も成り立つ。`HeadGe` は 11,268 個で偽。`t − V = a − V` が 2,694 個、`a − V` が `t − V` の真の先頭部分が 1,218 個、どちらでもないものが 11,307 個。最小の行列: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,0,0)(4,2,0)(5,3,1)(1,1,1)`、`n = 2`、列 `i = 5`、子 `c = 6`: `V = 0`、`V′ = 1`、`a = ω`、`s = ψ_ω(ψ_ω(ψ_ω(1)))`、`t = ω`。
  - 形（`probe_keepz_shape.py`、`keepz_shape_ext1x_t2.log`）: `ext1x_t2` の頭の低い入れ子の添字 528 個のすべてで、最後の列は `x = (1,1,1)`、行 2 の悪い根は `M[r] = (0,0,0)` で `P_1(x) = r`。なので `V = 0`、`V′ = 1`（`r` の写しは `(1,1,0)` で、`r` の行 1 の子、`W = 1`）。`V = 0` なら `sh` は加数 `ψ_0(w)` を変えないので、`KeepZ` は `1 < head(t)`、つまり `t` の頭が `ψ_0(0) = 1` でないこと。そのような `t` はどれも、ガードされた列 `k ≥ r` の値 `v_P(k)`（528 個のうち 336 個では `c` の行 1 の祖先）。`tmp/claude/expP_t2.pkl` の半分（1 個おき、1,230,058 個。`probe_keepz_shape.py ... skiproot 2`、`keepz_shape_expP_t2_skiproot_half.log`）で、`x = (1,1,1)` かつ `M[r] = (0,0,0)` の行列を除くと（走査 1,022,784 個）、さらに 1,347 個あり、すべて `M[r] = (h,0,0)`、`x = (h+1,1,1)`（`h = 6` か `9`）、`P_1(x) = r`、`V = 0`、`V′ = 1` で `KeepZ` が成り立つ。なので残る行列の補題は: これらの枠で頭の低い入れ子の添字が現れるのは `M[r] = (h,0,0)` かつ `x = (h+1,1,1)` のときだけで（そのとき `V = 0`、`V′ = 1`）、そのとき `t` は `1` で始まらない。
- **`s − V` の形**（2026-11-18。測定器とログはこのディレクトリ）。`nestedSubs V n X` は、`X` の加数 `ψ_{s′}(y′)` に `V < s′` のときだけ入るので、`X` のすべての加数の添字が `V` 以下のときにちょうど空になる（`TailLow V s`。`NestedKeepLow` より強い形）。
  - 接いだ族では、枠 39,246 個すべてで `TailLow` が成り立つ（`probe_nested_src.py`、`nested_src_graft.log`）。それには引き金が要る（`probe_tail_cond.py`、`tail_cond_graft.log`）: `V < s` だけでは、組 `(i, c)` 336,072 個のうち 43,470 個に `V` より上の加数がある。`V < a` も足すと 150,169 個のうち 17,088 個。`P` での引き金も足すと 40,367 個のうち 0 個。17,088 個ではすべて `o_P(c)` の引数が `y = 0`（`probe_tail_why.py`）: `c` の行 2 が 1 で `P_1(c) = i` のものが 13,191 個、`c` が繰り上げるものが 3,897 個。
  - **`TailLow` は `ext1x_t2` で偽**（`tail_cond_ext1x_t2.log`）: 引き金の立つ組 1,593,513 個のうち 270 個、`VDomNested` の枠 707,719 個のうち 126 個（上の枠）。そこでは `a − V` に `V` より上の加数がある枠も 84 個ある（接いだ族と `expP_t2_C` にはない）。`expP_t2_C` では、枠 92,388 個すべてで `TailLow` が成り立つ（`tail_cond_expP_t2_C.log`）。
  - 列の形「`P` の列 `j ≥ r` で `V < v_P(j)`、`o_P(j)` の引数が 0 でないなら、`v_P(j) − V` のすべての加数の添字は `V` 以下」は、接いだ族の 359,394 列で成り立つ（`probe_tail_col.py`、`tail_col_graft.log`）が、`ext1x_t2`（354 列）と `expP_t2_C`（2,655 列）で偽（`tail_col_ext1x_t2.log`、`tail_col_expP_t2_C.log`）。`V` より上の加数の出どころ: 行 2 が 1 の列の `W = ω^(1 + 跳ねの項)` は、跳ねの子の子の `o` の段を持つ。繰り上げは `v(k)` の加数を写す。
  - 行 1 の祖先一般では偽（`probe_tail_std.py`、`tail_std_graft.log`）: 族の標準形で、組（列 `i`、行 1 の真の祖先 `p`、`v(p) < v(c)` となる `i` の書き換える数える子 `c`）2,482,562 個のうち 222,487 個で、`v(c) − v(p)` に `v(p)` より上の加数がある。後ろの列 `j > c` について `p = P_2(j)` なら 6,176 個のうち 0 個（`probe_tail_row2.py`）。しかし写しの枠では、`N` に `c` より後ろで `P_2(j) = r` となる列はない（`probe_tail_j.py`）。
- **項だけでは偽**（codex の作業 14。ここで確かめた。`V3NestedLowCex.lean`、公理は `propext`・`Quot.sound`）: `V = 1`、`t = V′ = 2`、`s = ψ_2(0)`、`a = ψ_1(0)`、`y = ψ_{s+1}(0)`、`Lv = []` は標準形で、`t` は `s − V` の入れ子の添字、`t − V = 1`（頭は段 `0 ≤ V`）。`VDomNested` の前件はすべて成り立ち、`keep(V′, σ(t − V)) = 2` は `keep(V′, σ(a − V)) = 0` の先頭部分でない（`not_vDomNested_term`）。だから証明には行列が要る: `s − V` の入れ子の添字 `t`（`s = v_P(c)`、`c` は保護された列 `i` の数える子）を写しのある列の値に結びつける補題。頭の低い入れ子の添字は実際に現れる（上）ので、その補題は `V < lev(t − V)` でなく先頭部分の関係を出さなければならない。`T2GuardVal`（保護された列が読む保護のない列の値は `≤ V`）と `gv_gt`（保護された列の値は `> V`）では出ない: `t = V + 1` は `V < t` だが頭が低い。
- 下のポイントは前の形 `VDomTailN` について。
- どこから来たか（2026-11-17、codex の作業 12。ここで確かめた）: `VDomN` は、これらの成分を除いて証明された。`a = V` の場合は `f(a) = V′` なので閉じる（`vDomN_self`）。`V < a` では、残る先頭部分 `keep(V′, σ(s − V))` の成分は `f(a)` の成分である。`a ≤ s` なので、`f(a)` は少なくともその先頭部分を残すから（`VDomP.retained_comps`）。`VDomTailN` は `VDomN` より弱い（`vDomTailN_of_N`）。
- 測定: 前件は接いだ族に実例がない。使う側が読む `a ≠ V` の成分 327,803 個はすべて、`f(s)` に残る先頭部分にある（`agents/std-has-inv` の `../../../../probe_vdu_src.py`、`vdu_src_graft.log`）。
- Lean でこういう成分が出てくる道: `comps_sh_levA`（`V3T2VRAK.lean`）の第 3 の場合、つまり `s − V` に出てくる添字 `t > V` の入れ子の添字 `f(t) = add V′ σ(t − V)` の中で出会う `V′` の加数。または、ほかの 2 つの場合から来る `σ(s − V)` の成分で、値が `V′` の成分に等しいもの。前者について測った（`../../../../probe_vdu_shape.py`、`vdu_shape_graft.log`）: `V < a` の枠 39,246 個すべてで、そういう `t` について `f(t)` に残る `V′` の先頭部分は、`f(a)` に残る先頭部分の先頭部分。また 39,183 個の枠で `s` は `a` で始まる（`a` の加数は `s` の加数の先頭部分）。
- 道の候補: `comps_sh_levA` の第 3 の場合を、入れ子の添字 `t` と `keep(V′, σ(t − V))` の加数 `q` を名指す形に細かくする。後者の種類の成分は使う側で上界がいらないこと（そこでは `KG` と `QVRAt` が扱う）を示す。入れ子の `t` について「`keep(V′, σ(t − V))` は `keep(V′, σ(a − V))` の先頭部分」を証明するか、残りとして述べる。
