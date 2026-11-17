[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# shifted-tail

`σ(s − V)` に現れ、`f(s)` に残る `V′` の先頭部分にはない `V′` の成分は押さえられる（`VDomTailN`）

状態: 🚨 未証明

## 補題

`VDomN`（`../README-ja.md`）と同じ写しの枠で、`V < a` とする。`f(s) = add V′ σ(s − V) = keep(V′, σ(s − V)) + σ(s − V)` と書く。`keep(V′, X)` は、`add` が残す `V′` の加数の先頭部分。`V′` の段 `u` の成分 `g` で、`σ(s − V)` の段 `u` の成分であり、`keep(V′, σ(s − V))` の成分でないものはすべて、

`g ≤ Ω_{f(s)}`、または `g ≤ σB`、または（`u ≠ f(a)` かつ `g ≤ σB + Ω_{f(s)}`）、または `f(a)` の段 `u` の成分 `d` で `g ≤ d`。

Lean: `VDomTailN`, `VDomP.keep`, `VDomP.add_eq_app_keep`, `vDomN_of_tail`, `vDomTailN_of_N`, `t2VRAK_vDomN_of_tail` (`V3VDomTail.lean`)。最上位の定理 `translation_order_res34`・`translation_surj_res44`（`V3TopVDom.lean`）では `hVD : T2AtV3 (fun M _ => T2VRAK VDomTailN M)`。

## ツリー

子はない。この補題は葉である。

## ポイント

- どこから来たか（2026-11-17、codex の作業 12。ここで確かめた）: `VDomN` は、これらの成分を除いて証明された。`a = V` の場合は `f(a) = V′` なので閉じる（`vDomN_self`）。`V < a` では、残る先頭部分 `keep(V′, σ(s − V))` の成分は `f(a)` の成分である。`a ≤ s` なので、`f(a)` は少なくともその先頭部分を残すから（`VDomP.retained_comps`）。`VDomTailN` は `VDomN` より弱い（`vDomTailN_of_N`）。
- 測定: 前件は接いだ族に実例がない。使う側が読む `a ≠ V` の成分 327,803 個はすべて、`f(s)` に残る先頭部分にある（`agents/std-has-inv` の `../../../../probe_vdu_src.py`、`vdu_src_graft.log`）。
- Lean でこういう成分が出てくる道: `comps_sh_levA`（`V3T2VRAK.lean`）の第 3 の場合、つまり `s − V` に出てくる添字 `t > V` の入れ子の添字 `f(t) = add V′ σ(t − V)` の中で出会う `V′` の加数。または、ほかの 2 つの場合から来る `σ(s − V)` の成分で、値が `V′` の成分に等しいもの。前者について測った（`../../../../probe_vdu_shape.py`、`vdu_shape_graft.log`）: `V < a` の枠 39,246 個すべてで、そういう `t` について `f(t)` に残る `V′` の先頭部分は、`f(a)` に残る先頭部分の先頭部分。また 39,183 個の枠で `s` は `a` で始まる（`a` の加数は `s` の加数の先頭部分）。
- 道の候補: `comps_sh_levA` の第 3 の場合を、入れ子の添字 `t` と `keep(V′, σ(t − V))` の加数 `q` を名指す形に細かくする。後者の種類の成分は使う側で上界がいらないこと（そこでは `KG` と `QVRAt` が扱う）を示す。入れ子の `t` について「`keep(V′, σ(t − V))` は `keep(V′, σ(a − V))` の先頭部分」を証明するか、残りとして述べる。
