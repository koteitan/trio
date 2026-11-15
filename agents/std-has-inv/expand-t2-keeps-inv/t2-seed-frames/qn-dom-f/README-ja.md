[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

qn の場合: `s′ = v_N(q)` の成分は押さえられる（`T2SeedQNDomF`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

qn の場合: `P_0(x) = q ≠ r`、`CL M r = Lc ++ [q]`、`Lc ≠ []`。`V = v(r)`、`B = t2B V ρ Lc`（`q` の前の状態）、`s′ = qnS M ρ r L q`（`q` の新しい `v`）とする。`¬ V < u` となる段 `u` と、`s′` の段 `u` の成分 `g` について:

`g = 0`、または `g ≤ B`、または `g ≤ Ω_{s′}`、または `B` の段 `u` の成分 `d` で `g ≤ d`、または `V` の段 `u` の成分 `d` で `g ≤ d`。

下の 2 つの子と `qn-corner-v` から証明されている: `t2SeedQNDomF_of_res3`、最上位の定理の `hVF21` の欄 `qnDomF` の形では `qnDomF_of_res3`（`V3AQNLow.lean`）。`hVF21_of_fields`（`V3AQNPath.lean`）がこの欄を `hVF21` に入れる。

Lean: `T2SeedQNDomF` (`V3QNDomF.lean`), `t2SeedQNDom_ofF`; `t2SeedQNDomF_of_res`, `qnDomF_of_res`, `hVF21_of_fields` (`V3AQNPath.lean`); `t2SeedQNDomF_of_res2`, `qnDomF_of_res2`, `qn_targets_of_noCorner` (`V3AQNCorner.lean`); `t2SeedQNDomF_of_res3`, `qnDomF_of_res3`, `qn_targets_of_noCorner2` (`V3AQNLow.lean`); 項の補題は `V3AQNTerm.lean`

## ツリー

- 🚨 [qn-low-cuts](qn-low-cuts/README-ja.md) — `r` のどの段以上でもない切り口 `u`: `s′` の成分のうち、`Ω_{v(q)}` 以下でなく、`r` のどの段でも見えないもの（`QNLowF2`）
- 🚨 [qn-corner-f](qn-corner-f/README-ja.md) — `r` の道の段以上の切り口 `u`: `s′` の成分のうち `B + g′` の形のもの（`QNCornerF2`）

依存（子ではない）: [qn-corner-v](../../t2-copy-frames/vra-qn-dom/qn-corner-v/README-ja.md)（`QNCornerV2`）

## ポイント

- 主張の欄と使う場所。欄は 1 つ（切り口 `u ≤ V` と成分 `g` ごとの、5 つの上界の「または」）。使う場所は `t2SeedQNDom_ofF`（`V3QNDomF.lean`）だけで、`T2VRAQNDom` と合わせて `T2SeedQNDom` を出す。それを `seed_frames_qn3V3`（`V3SeedVF.lean`）と `seed_frames_qn`（`V3T2SeedFr.lean`）が、`N = M[n]` の種の列 `r`・`q` の枠に使う: 第 1 欄は `frameDom_prefixB`（`FrameDom`。すべての切り口 `u ≤ V` を求める）を通して、第 2 欄は段 `V` で。
- 記法: `S = 1 +`（`q` の `x` より前の子の bump 項）、`s′ = V + ω^S`。切り口は項 `u ≤ V` のこと。`comps u` は、現れる添字との比較を通してだけ `u` による。`r` の段は `V` か道の段（`LevAt`）。道の段は、`r` より上の列 `k` の `v(k)` で、枠 `(P_0(k), k)` が書き換える間だけ続く。
- 証明済み（`V3AQNPath.lean`、公理は `propext`・`Classical.choice`・`Quot.sound`）:
  - `qn_vq_eq`: `v_M(q) = V + ω^(S+1)`（`x` は `q` の最後の bump 子で葉、bump 項は `1`）。
  - `cl_last_of_anc`・`frame_up`・`path_arg`: 最後の列の祖先は、親の最後の数える子である。その上の書き換える枠は、加数がすべて高いとき、引数をそのまま渡す。だから `r` のどの段 `u` も、`o(k) = ψ_u(B + Ω_{v(q)})` となる列 `k` の `v(k)` である。
  - `qn_levels_lt`: `o(k)` は標準形なので、`r` の段 `u` での `v_M(q)` の成分はすべて `< B + Ω_{v(q)}`。
  - `qn_omega_comp_lt`・`qn_cases`: `r` の段での `ω^S` の成分 `g` は、`≤ B` か、`≤ Ω_{s′}`（`B = 0` のとき）か、`B + g′`（`B ≠ 0`、`g′ ≠ 0`、`g′ < Ω_{v(q)}`）の形（「角」と呼ぶ）。
  - `t2SeedQNDomF_of_res`: `r` の段 `u_0` 以上の切り口 `u` では `comps u ⊆ comps u_0` なので、角だけが残る。そのほかの切り口では、`ω^S` の成分 `g ≤ Ω_{v(q)}` は `≤ Ω_{s′}` なので、`Ω_{v(q)}` 以下でない成分だけが残る。
- 項の補題（`V3AQNTerm.lean`、標準形の仮定は `X` だけ）: `ω^X = ψ_s(A)`、`ω^(X+1) = ψ_s(A+1)`（`omega_succ_form`）。`[V + ω^X, V + ω^(X+1))` の項はどれも加数 `ω^X` を含むので、大きさがそれ以上（`size_between_add`）。よって `ω^X` の成分 `g` について、`g ≤ Ω_{V+ω^(X+1)}` なら `g ≤ Ω_{V+ω^X}`（`le_Om_of_size`）。`ω^X` の成分は、`+1` の違いを除いて `ω^(X+1)` の成分（`comps_omega_succ`）。
- 角を狭めた（`V3AQNCorner.lean`）: 段 `V` には角がない（`qn_no_corner_V`、`M` の枠 `(r, Lc, q)` の `VSmallF` から）。角があるところでは、`B` の加数の段はすべて `v(q)` より上（`qn_corner_levels`、大きさの比較）。
- 低い切り口を狭めた（`V3AQNLow.lean`、`qnLowF_of2`）: `r` の段 `u_0` でも `s′` の成分であるものは、そこで `T2VRAQNDom` を満たし、`u_0` での `V` の成分は、より低い切り口でも `V` の成分である。だから `r` のどの段でも見えない成分だけが残る（`QNLowF2`）。この補題が `qn-corner-v` に依存するのはこのためである。この狭め方を使わなければ、補題は `QNCornerF2` と `QNLowF` だけから出る（`t2SeedQNDomF_of_res2`）。
- 測定（`qn5.py`・`qn6.py`。ログは `qn4_expPt2.log`・`qn5_small_sets.log`・`qn6_*.log`）。目標そのものは測り直して失敗 0。100 MB 未満の 79 集合: `Lc = []` の枠 236,479 個、`Lc ≠ []` の枠 7,686 個。後者のうち、道の段を持つもの 2,822 個、`r` のどの段より下の切り口を持つもの 2,727 個、`B` の加数がすべて `v(q)` より上のもの 4,939 個。expPt2: 391,148 個と 4,068 個。残りは子を見よ。
- 古い `T2SeedQNDom` の第 1 欄は偽だった。反例は、展開した集合の `t = 2` の伸ばし（expPt2）にだけ現れ、基本の集合には現れなかった。この補題を変えるときは、そこでも測る。
- うまくいかなかった道、閉じた道。
  - 1 列落とし（`DropV3`・`VSmallNew`・`q` での `PV2`）は `v_{M.take x}(q) = V + ω^{W_T}` についての主張である。これが `s′` であることは証明されていない。証明されているのは、`Lc = []` の場合の `ω^{W_T} ≤ ω^S`（`qn_take_t1`）。使わなかった。
  - `M` の枠 `(r, Lc, q)` での `VSmallRAll`・`FrameClosed` は何も言わない: `o_M(q) = Ω_{v(q)}` の引数は `0` なので、枠が書き換えない。そこで使えるのは `VSmallF`（段 `V`、引き金なし）だけ。
  - 祖先の標準形が上界を与えるのは `r` の段だけ（引数 `B + Ω_{v(q)}` がそのまま渡る範囲）。一番低い段より下では、上の枠が書き換えず、上界は道の一番上の列の前の兄弟によるもので、`B` によるものではない。
- 作業ファイル（このディレクトリ）: `qn1.py`（欄ごと）、`qn2.py`（難しい成分）、`qn3.py`（祖先を通る道）、`qn4.py`・`qn5.py`・`qn6.py`（残りを Lean の形で。今のものは `qn6.py`）、`qn7.py`（すべての枠での `VSmallRAll` の引き金なしの形）、`graft_corner.py`・`graft2.py`（角の探索）、`qnshow.py`（1 つの行列の値）、`run_all.sh`（86 集合を順に流す）と、それらのログ。
