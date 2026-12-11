[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# fd-inputs

書き換える写しの枠で、`V` より下の段の、降下の底で吸収される `V′` の加数の成分と、状態か `s` の `B + Ω_s` より上の成分を押さえる `V′` で失われた `V` の成分は、`f(a)` で押さえられる（`FDInWLow`）

状態: 🚨 未証明

## 補題

`N = M[n]`、`P = M[n − 1]`（`n ≥ 2`、`P` は `Good3`）、`V = v_P(r)`、`V′ = v_N(r + L)`、`f = shf V V′` とする。`i ≥ r` を `P` の守られた列（行 1 で `r` の子孫）とし、枠 `CL P i = Lc ++ c :: R`、`a = v_P(i)`、`pre = spArg(a, 0, Σ_{d ∈ Lc} o_P(d))`、`o_P(c) = ψ_s(y)` で、`V < s` かつ引き金が立つ（`pre < y` かつ `Ω_a < ψ_s(y)`）とする。項 `g` が段 `u` で押さえられるとは、`g ≤ Ω_{f(a)}` か、`g` が `f(a)` の段 `u` の成分以下であることをいう。

`FDInWLow`（2026-11-19 からの未証明の主張。`B = pre`。`a*` と `t` は下の `FDInLow2` のとおり）。段 `u < V` のすべてで:

1. `AbsBase V V′ u a* q` の `V′` の加数 `q` の段 `u` の成分はすべて押さえられる。
2. （`FDRootWLow`）`B` か `s` の段 `u` の成分 `g` で `g ≤ B + Ω_s` でないものは: 押さえられる `a` の段 `u` の成分 `d` で `g ≤ d`、または、`g ≤ e` となる `V` の段 `u` の成分 `e` のうち `V′` の段 `u` の成分でないものはすべて押さえられる。

これは `FDInW` を与える（`fdInW_of_low`。項の補題 `vDomF_ge`・`vdf_desc` と `comps V V = []` による）。`FDInW`（2026-11-18 から 2026-11-19 までの主張）:

1. （`VDomF V V′ a`）すべての段 `u ≤ f(a)` で、`V′` の段 `u` の成分は押さえられる。
2. （`FDRootW V V′ a B s`）すべての段 `u ≤ V` と、`g ≤ B + Ω_s` でない `B` か `s` の段 `u` の成分 `g` について: 押さえられる `a` の段 `u` の成分 `d` で `g ≤ d` となるものがある。または、`g ≤ e` となる `V` の段 `u` の成分 `e` はすべて押さえられる。

前の形 `FDIn`（接いだ標準形で偽。ポイントを見よ）:

1. （`VDomF V V′ a`）すべての段 `u ≤ f(a)` で、`V′` の段 `u` の成分は押さえられる。
2. すべての段 `u ≤ V` で、`V` の段 `u` の成分は押さえられる。

`FDInLow2`（前の未証明の主張。これから `FDIn` が出る）。`a*` を `a` からの下降の底とする: `a − V` の頭の添字 `s₀` が `V` より大きいあいだ、`a` を `s₀` に替える。`h` を `a* − V` の頭、`t` をその添字とする（`t ≤ V`）。すべての段 `u < V` で:

1. `V′` の加数 `q` で、`q < h`、`u < t`、かつ `q` が `t` の加数でないもの（`AbsBase V V′ u a* q`）の、段 `u` の成分は押さえられる。
2. `V` の段 `u` の成分で、`V′` の段 `u` の成分でないものは押さえられる。

Lean: `FDInWLow`, `FDRootWLow`, `fdInW_of_low`, `t2CopyK_FDInW_of_low`, `hInW_of_low`, `translation_order_res40`, `translation_surj_res50`（`V3TopFDLow.lean`）。`FDInW`, `FDRootW`, `T2CopyK FDInW`, `frameDom_retained_lowW2`, `frameDom_sh_rootW`, `fdInW_of_in`, `t2CopyK_FDshAt_of_inW`, `hFD_resW` (`V3TopFDW.lean`); `FDIn`, `T2CopyK FDIn` (`V3ACpFFDIn.lean`); `FDInLow2`, `FDInLow`, `AbsBase`, `desc`, `vdf_desc`, `vDomF_ge`, `fdIn_of_low`, `fdInLow_of_low2`, `hIn_of_low2` (`V3ACpFFDLow.lean`); `VDomF` (`V3RwClSh.lean`), `FDCopyRoot.frameDom_sh_root`, `FDCopyRoot.rootDom_of_seed` (`V3FDCopyRoot.lean`), `KVRA6`, `KG2T`, `t2VRAK_KVRA6_of_in` (`V3ACpFCopyT.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 兄弟を複製した族で（2026-11-20。`agents/std-has-inv/make_sibdup_family.py`、標準形 196,645 個。`../probe_fdin_rootw.py`、ログ `fdin_rootw_sibdup.log`）: 書き換える枠 54,404、欄 1 の成分 100,224、欄 2 の成分 306,618 がすべて `≤ B + Ω_s`: 失敗 0。
- **2026-11-19 に `FDInWLow` に狭めた**（codex の作業 20。ここで確かめた。`V3TopFDLow.lean`、公理 `propext`、`Classical.choice`、`Quot.sound`）。最上位の定理 `translation_order_res40`・`translation_surj_res50` は `T2CopyK FDInWLow` を取る。残る中身の測定（`../probe_fdinw_low.py`、ログ `../fdinw_low_ext1x_t2.log`、`../fdinw_low_expP_t2_C.log`、`../fdinw_low_graft_family.log`）: 第 1 欄の成分は `ext1x_t2`（書き換える枠 1,954,963 個）で 105 個、`expP_t2_C`（184,890 個）と接いだ族（89,089 個）では 0 個。第 2 欄が要る（第 1 の選択肢が成り立たない）成分は 167・56・2,232 個で、そのどれでも `g` より上の `V` の成分は `V′` で失われていないので、第 2 の選択肢は確かめるものなしに成り立つ。失敗 0。第 1 欄の成分 105 個はすべて、`V′ = V + 1` の加数 `q = 1` の成分 `0`（`0` は自明に押さえられる）。なのでこの 3 つの集合では `FDInWLow` に中身はない。79 集合の標本（`low2_small_cap600.log`、前の `FDInLow2`）では、第 1 欄に `0` でない成分が 957 個あった。
- **使う側が 2 つ増えた（2026-11-19、codex の作業 16・17。`V3TopVF.lean`、`V3TopKA.lean`）。** `VSmallRAll` の写しの運びは、同じ枠で `FDInW` を読むようになった: 第 1 欄（`VDomF`）が `σ(s − V)` の中で出会う `V′` の成分を押さえるので、仮定 `hVD`（[v-dom](../../v-dom/README-ja.md)）がなくなった。第 2 欄（`FDRootW`）と `ka_split` が `s − V` の動かない位置の成分を押さえるので、[kag-prefix](../../kag-prefix/README-ja.md) の第 1 欄 `KA`（とその葉 `root-edge`）がなくなった。この葉の主張は変わらない。
- **2026-11-18 に `FDInW` に言い直した**（codex の作業 15。ここで確かめた。`V3TopFDW.lean`、公理は `propext`・`Classical.choice`・`Quot.sound`）。`frameDom_sh_root` は第 2 欄（`hRoot`）を `frameDom_retained_lowW` の中でだけ読み、そこでも `B` か `s` の成分 `g` について `g ≤ e` となる `V` の成分 `e` についてだけ読む。`g ≤ B + Ω_s` なら何も要らない。`FrameDomW` の `C` はすべて `σB + Ω_{f(s)}` 以上だから。`frameDom_sh_rootW` は `hRoot` の代わりに `FDRootW` をとる `frameDom_sh_root`。`fdInW_of_in`: 前の形から新しい形が出る。`hFD_resW` は `FDInW` と最上位の定理のほかの仮定から `hFD` を出す。最上位の定理 `translation_order_res36`・`translation_surj_res46` は `hFD` の代わりに `T2CopyK FDInW` をとる。
  - 測定（`../probe_fdin_rootw.py`。段は `0`・`V` と、`V`・`V′`・`f(a)`・`a`・`B`・`s` のすべての添字）: 接いだ族で失敗 0（書き換える写しの枠 89,089 個。第 1 欄の成分 1,374,326 個。第 2 欄の成分 `g` 1,905,099 個、そのうち 1,862,703 個は `≤ B + Ω_s`。`../fdin_rootw_graft.log`）。`tmp/claude/ext1x_t2.pkl`（枠 1,954,963 個。`../fdin_rootw_ext1x_t2.log`）・`tmp/claude/expP_t2_C.pkl`（枠 184,890 個。`../fdin_rootw_expP_t2_C.log`）と、`tmp/claude/expP_t2.pkl` の全体（2,460,115 個、枠 12,663,741 個。第 1 欄の成分 63,373,054 個。第 2 欄の成分 `g` 122,631,368 個、そのうち 122,425,781 個は `≤ B + Ω_s`。`../fdin_rootw_expP_t2.log`）でも失敗 0。第 2 欄の第 1 の選択肢だけが成り立つ場合はない。
  - まだ取り組んでいない。下の `FDIn`・`FDInLow2` についてのポイントは前の形について。第 1 欄の測定はそのまま当てはまる。
- **前の形は接いだ族で偽**（2026-11-17、計画のステップ 3。`agents/std-has-inv` の `../../../../probe_others_graft.py` と `probe_low.py`、`copyleaves_graft.log`）: 162,926 個の書き換わる保護された写しの枠で、段 `u < V` での `V` の成分で `V′` の成分でないもの 480 個が押さえられない（`FDInLow2` の第 2 欄、したがって `FDIn` の第 2 欄）。最小の行列（34 列）: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,1,0)(10,1,0)(7,2,1)(6,2,1)(7,2,1)(8,0,0)(9,1,1)(10,1,1)(11,1,0)(9,1,1)(10,1,0)(11,2,1)(12,2,1)(13,1,0)(14,2,1)(7,2,0)(8,3,1)(9,3,1)(10,1,0)(11,1,0)(12,1,0)(9,3,1)`。`FDIn` の第 1 欄は `VDomF` で、これは族の写しの枠の成分 25,338 個で破れる（`probe_t2vrak`、`others_graft.log`）。親の `FDshAt` そのもの（`FrameDomW` の形）は同じ所で失敗 0（書き換わる写しの枠 89,089 個、`probe_fdsh_graft.py`）。だから帰着 `hFD_res` は偽の主張を通っていて、置き換える必要がある。
  - 書き換わる写しの枠ごとに（`../../../../probe_fdin_w.py`、`fdin_w_graft.log`。枠 89,089 個）: 第 1 欄（段 `u ≤ f(a)` での `VDomF`）は成分 1,374,226 個で失敗 0。`VDomF` が破れるのは書き換わらない枠だけ。第 2 欄は、`V′` の成分でない `V` の成分 3,558 個のうち 480 個で破れ、`g ≤ σB + Ω_{f(s)}`（`FrameDomW` がただで与える選択肢）を許しても同じ。だから帰着を置き換えるときは、書き換わる枠での第 1 欄は残してよく、第 2 欄は避ける必要がある: 運ぶ補題 `frameDom_sh_root` は `V` のすべての成分にそれ（`hRoot`）を求めていて、`FDshAt` に要る量より多い。
- `FDIn` の欄を使う側は、どちらも `FDCopyRoot.frameDom_sh_root` の中にある。欄 1 は `sh pre` と `f(s)` に入ってくる `V′` の成分を押さえる（`introduced` の段）。欄 2 は、シフトのあとも残る `pre` や `s` の成分が古い `V` の成分で押さえられる場合（`frameDom_retained_root`）と、段 `≤ V` での `a` の成分（`index_component_forward_or_old_root`）を押さえる。
- 使う側がもう 1 つある: `t2VRAK_KVRA6_of_in`（`V3ACpFCopyT.lean`）。その列の段 `u ≤ V` で、欄 1 は `VDomU` を、欄 2 は `KAG2` の第 1 欄 `KA`（`a` の成分は `Ω_{f(a)}` 以下か `f(a)` の成分以下）を与える。`QVRAt` の移送（`qVRAshK_KVRA6`）が `KG2T` のほかに読むのはこれだけである。だからこの補題は `hFD`・`hVD`・`hAGP` の第 1 欄の代わりになる（親を参照）。
- `FDInLow2` から `FDIn` が出ることは、項について Lean で証明済みである（`fdIn_of_low`・`fdInLow_of_low2`。公理は `propext`・`Quot.sound`。歩での形は `hIn_of_low2`）。`FDInLow2` は `FDIn` より強くない（`fdInLow_of_in`・`fdInLow2_of_low`）。
  - 下降は、エージェント CpV の `VDomU` 用のもの（`V3ACpVVDom.lean`: `desc`・`vdu_step`・`vdu_base`・`vdu_desc`。`u ≤ V` について述べてある）である。その証明はすべての段 `u ≤ V′` で通る（`vdf_step`・`vdf_base`・`vdf_desc`。定義 `desc`・`AbsBase` は名前空間 `Ytosk.ACpF` に写してある）。`V′` の成分は、押さえられるか、`AbsBase` を持つ加数 `q` に属する。ここでの `AbsBase` は `t` の加数をすべて除く（その成分は `h` の添字 `t` の成分であり、だから `f(a*)` の成分である）。`V3ACpVVDom.lean` が除くのは、`t = V` で `q` が `V` の加数である場合だけである。
  - 段 `u ≥ V` では何も残らない（`vDomF_ge`）: `AbsBase` には `u < t ≤ V` が要り、`u > V′` では項 `V′` に成分がない。`u = V` では欄 2 は空である（`comps V V = []`）。
  - `V` の成分で `V′` の成分でもあるものは、欄 1 で済む（`fdInLow_of_low2`）。
- `FDIn` の測定。`../probe_fd.py`（欄 VDF・RT。`u` は `V′`・`f(a)`・`sh pre`・`f(s)`・`V` の添字と `0`・`V`・`f(a)` を動く）、`n = 2, 3`:
  - 100 MB 未満の 79 集合の上限つきの標本（集合ごとに型 `t = 2` の行列 600 個。行列 32,713 個、71,373 枠）: 欄 1 は 998,545 成分で失敗 0、欄 2 は 549,085 成分で失敗 0（`../fd_small_cap600.log`）。
  - そのうち最初の 26 集合を、集合ごとに行列 6,000 個で（行列 81,291 個、190,874 枠）: 欄 1 は 4,273,871 成分、欄 2 は 2,414,922 成分、失敗 0（`../fd_small_cap6000_first26sets.log`。実行はそこで止めた）。
  - graftE の全体（行列 13,416 個、33,958 枠）: どちらの欄も失敗 0。
  - エージェント QN の接ぎ木の行列 4,793 個（`../../../t2-seed-frames/qn-dom-f/graft3_matrices.txt`。展開で `VSmallRAll` が破れる標準形。10,135 枠）: 欄 1 は 372,818 成分、欄 2 は 16,811 成分、失敗 0（`../fd_graft3.log`）。そこでの `FDInLow2` の場合: `AbsBase` を持つ加数はなく、欄 2 は 254 成分で失敗 0（`low_graft3.log`）。これらの接ぎ木の第 2 世代（標準形 416 個、`../../vra-copy-esc/gen2.py`。832 枠）でも、どちらの欄も失敗 0（`../fd_gen2.log`・`low_gen2.log`）。
  - 100 MB 以上の 7 集合。共有のロックのもとで、集合ごとに型 `t = 2` の行列 1,500 個（`../probe_big.py`・`../big_cap1500.log`。graftA3 と graftQ3 には型 `t = 2` の行列がないので、expPt2・ext2・ext2n2・std_b・t2ext の行列 7,500 個。23,723 枠）: 欄 1 は 94,196 成分、欄 2 は 37,135 成分、失敗 0。そこでの `FDInLow2` の場合: `AbsBase` を持つ加数はなく、欄 2 は 12 成分。
  - 同じ測定を集合ごとに型 `t = 2` の行列 6,000 個で（`../big_cap6000.log`。行列 30,000 個、95,843 枠）: 欄 1 は 375,978 成分、欄 2 は 147,292 成分、失敗 0。そこでの `FDInLow2` の場合: `AbsBase` を持つ加数はなく、欄 2 は 70 成分。
  - `FDshAt` そのものは 86 集合すべてで失敗 0 である。
- `FDInLow2` の場合の測定。`probe_low.py` で、79 集合の同じ上限つきの標本を測った（書き換える枠を持つ守られた列 70,108 個。`low2_small_cap600.log`）: 欄 1 は、`AbsBase` を持つ加数の成分 7,629 個（うち `0` でないもの 957 個。`q` が `V` の加数であるもの 1,812 個で、いつも `t < V`。`q` が `V′` の新しい加数であるもの 5,817 個で、うち `t = V` が 4,686 個）。欄 2 は、`V′` の成分でない `V` の成分 1,608 個（うち `0` でないもの 1,602 個）。失敗 0。下降が動くのは 5,031 列である（`a* ≠ a`）。集合ごとに行列 3,000 個では（322,372 列。`low2_small_cap3000.log`）: 欄 1 は 36,795 成分（`0` でないもの 5,163 個）、欄 2 は 6,582 成分（`0` でないもの 6,564 個）、失敗 0。最小の例:
  - 欄 1: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,1,0)(12,3,0)(13,1,0)(11,3,1)`、`n = 2`、列 31: `V = ψ_ω(ψ_ω(ψ_ω(ψ_0(Ω_{ω²}))))`、`V′ = V + 1`、`a = f(a) = ψ_ω(ψ_ω(ψ_ω(Ω_ω)))` が `V′` を吸収する。`t = ω`。`V′` の加数 `q = V` は段 `u = 0` に成分 `ψ_ω(ψ_ω(ψ_0(Ω_{ω²})))` を持つ。
  - 欄 2: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(4,2,1)`、`n = 3`、列 5: `V = ω`、`V′ = ω²`（写しの根が上げる）、段 `u = 0` での `V` の成分 `1`。
- 書き換える枠に限ることは必要である。数える子を持つ守られた写しの枠すべてでの `VDomF`（以前の残り `T2CopyK CopyVDomK`）は、graftE の 9 枠で破れる（`tmp/claude/hn86_20261106.log`）。最小の例では、数える子は 1 つで `o(c) = ψ_{V′}(0)` であり、引き金は立たない。
- `N` で読むと、`V′ = v_N(r + L)`、`f(a) = v_N(i + L)` で、これらの枠では `V = v_N(r)` である（4 集合の標本、対 `(M, n)` 12,000 個で確かめた: `v_N(r) ≠ V` になるのは、`n = 2` で `P` の守られた列がどれも数える子を持たないときだけ）。どちらの欄も、写しの列 `i + L` の行 1 の祖先（`r + L`・`r`）の `v` の成分が `v_N(i + L)` で押さえられる、という主張である。
- `FDIn` の欄 2 は、欄 1 と、辺 `r → r + L` での同じ主張（「`V` の成分は、どの段でも、`Ω_{V′}` 以下か `V′` の成分以下」）から `FDCopyRoot.rootDom_of_seed` で出る。辺の主張も測った（`../probe_fd.py` の欄 EDGE）: 対 `(M, n)` 22,541 個で失敗 0。`V′ = v_N(r) + 1` か、`N` で `r + L` が `k` へ上げるときは `V′ = v_N(k)` である（同じ標本で例外なし）。`V′` の形は、エージェント CpV のファイルで Lean になっている（`V3ACpVVDom2.lean`: `vP_eq_ctx`・`vx_shape_ctx`）。`V′ = V + 1` のとき `FDInLow2` の欄 2 は空である。
- この主張は先頭部分の話ではない。6 集合の上限つきの標本（`V < s` の書き換える枠を持つ守られた列 25,872 個）で、`V′` が `f(a)` の加数の先頭部分であるのは 42 %、`V` が `V′` の加数の先頭部分であるのは 94 % である。残りの列では和が加数を吸収している。
- 一般の形を、8 集合の行列そのもの（集合ごとに 2,000 個、すべての型）で測った: 「列 `j` とその行 1 の祖先 `p` について、すべての段 `u ≤ v(j)` で、`v(p)` の成分は `Ω_{v(j)}` 以下か `v(j)` の成分以下」。`j` に書き換える枠があるとき: 209,579 対で失敗 0。数える子はあるが書き換える枠がないとき: 369,283 対で失敗 0（ただし graftE の展開では破れる。上の 9 枠）。葉では 368,561 対のうち 152 対で破れる。
- `FDInLow2` には手をつけていない。証明には行列が要る: 項だけでは、エージェント CpV の対応する主張（`AbsBase` を持つ加数についての `a*` での上界）は偽である（`../../v-dom/absorbed-at-base/README-ja.md`、大きさ 8 以下の無作為な標準形の項）。欄 1 はそのディレクトリの残り `VDomUR2` に近い（同じ加数。こちらは書き換える枠のすべての段 `u < V` で、選択肢 `sh pre` なし。あちらはすべての写しの枠で、その列の段）。
- **新しい C2 の行列（2026-12-11。`fdin_rootw_ext1c2.log`）。** `../probe_fdin_rootw.py`（より強い `FDInW`）を `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` の `ext1_c2_prefix.json` と `ext1_c2_gen2.json` の C2 の行列 7,193 個に使った: 書き換える枠 55,693、欄 1 の成分 1,225,031、欄 2 の成分 `g` 2,894,799 で失敗 0。なので `FDInWLow` もそこで失敗しない。すべてのコピー枠での `VDomF`（古い数え上げ、`measure_hn86` の `VDK` と `probe_t2vrak` の `VD`）はそこで偽になる（639 件と 1,857 件、`agents/std-has-inv/t2leaves_ext1c2.log`）。これらの数え上げは枠が書き換えることを求めない。
