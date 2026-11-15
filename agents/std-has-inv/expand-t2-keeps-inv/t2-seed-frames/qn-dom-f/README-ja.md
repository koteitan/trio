[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# qn-dom-f

qn の場合: `s′ = v_N(q)` の成分は押さえられる（`T2SeedQNDomF`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

qn の場合: `P_0(x) = q ≠ r`、`CL M r = Lc ++ [q]`、`Lc ≠ []`。`V = v(r)`、`B = t2B V ρ Lc`（`q` の前の状態）、`s′ = qnS M ρ r L q`（`q` の新しい `v`）とする。`¬ V < u` となる段 `u` と、`s′` の段 `u` の成分 `g` について:

`g = 0`、または `g ≤ B`、または `g ≤ Ω_{s′}`、または `B` の段 `u` の成分 `d` で `g ≤ d`、または `V` の段 `u` の成分 `d` で `g ≤ d`。

下の 2 つの子から証明されている: `t2SeedQNDomF_of_res2`、最上位の定理の `hVF21` の欄 `qnDomF` の形では `qnDomF_of_res2`（`V3AQNCorner.lean`）。

Lean: `T2SeedQNDomF` (`V3QNDomF.lean`), `t2SeedQNDom_ofF`; `t2SeedQNDomF_of_res`, `qnDomF_of_res`, `hVF21_of_fields` (`V3AQNPath.lean`); `t2SeedQNDomF_of_res2`, `qnDomF_of_res2`, `qn_targets_of_noCorner` (`V3AQNCorner.lean`); 項の補題は `V3AQNTerm.lean`

## ツリー

- 🚨 [qn-low-cuts](qn-low-cuts/README-ja.md) — `r` のどの段以上でもない切り口 `u`: `s′` の成分のうち `Ω_{v(q)}` 以下でないもの（`QNLowF`）
- 🚨 [qn-corner-f](qn-corner-f/README-ja.md) — `r` の道の段以上の切り口 `u`: `s′` の成分のうち `B + g′` の形のもの（`QNCornerF2`）

## ポイント

- 主張の欄と使う場所。欄は 1 つ（切り口 `u ≤ V` と成分 `g` ごとの、5 つの上界の「または」）。使う場所は `t2SeedQNDom_ofF`（`V3QNDomF.lean`）だけで、`T2VRAQNDom` と合わせて `T2SeedQNDom` を出す。それを `seed_frames_qn3V3`（`V3SeedVF.lean`）が `N = M[n]` の枠 `(r, Lc, q)` の `FrameDom`（`Inv3V3 N` の欄 `fc`）に使う。`FrameDom` はすべての切り口 `u ≤ V` を求め、5 つの上界はどれもそこで使われる。
- 記法: `S = 1 +`（`q` の `x` より前の子の bump 項）、`s′ = V + ω^S`。切り口は項 `u ≤ V` のこと。`comps u` は、現れる添字との比較を通してだけ `u` による。`r` の段は `V` か道の段（`LevAt`）。道の段は、`r` より上の列 `k` の `v(k)` で、枠 `(P_0(k), k)` が書き換える間だけ続く。
- 証明済み（`V3AQNPath.lean`、公理は `propext`・`Classical.choice`・`Quot.sound`）:
  - `qn_vq_eq`: `v_M(q) = V + ω^(S+1)`（`x` は `q` の最後の bump 子で葉、bump 項は `1`）。
  - `cl_last_of_anc`・`frame_up`・`path_arg`: 最後の列の祖先は、親の最後の数える子である。その上の書き換える枠は、加数がすべて高いとき、引数をそのまま渡す。だから `r` のどの段 `u` も、`o(k) = ψ_u(B + Ω_{v(q)})` となる列 `k` の `v(k)` である。
  - `qn_levels_lt`: `o(k)` は標準形なので、`r` の段 `u` での `v_M(q)` の成分はすべて `< B + Ω_{v(q)}`。
  - `qn_omega_comp_lt`・`qn_cases`: `r` の段での `ω^S` の成分 `g` は、`≤ B` か、`≤ Ω_{s′}`（`B = 0` のとき）か、`B + g′`（`B ≠ 0`、`g′ ≠ 0`、`g′ < Ω_{v(q)}`）の形（「角」と呼ぶ）。
  - `t2SeedQNDomF_of_res`: `r` の段 `u_0` 以上の切り口 `u` では `comps u ⊆ comps u_0` なので、角だけが残る。そのほかの切り口では、`ω^S` の成分 `g ≤ Ω_{v(q)}` は `≤ Ω_{s′}` なので、`Ω_{v(q)}` 以下でない成分だけが残る。
- 項の補題（`V3AQNTerm.lean`、標準形の仮定は `X` だけ）: `ω^X = ψ_s(A)`、`ω^(X+1) = ψ_s(A+1)`（`omega_succ_form`）。`[V + ω^X, V + ω^(X+1))` の項はどれも加数 `ω^X` を含むので、大きさがそれ以上（`size_between_add`）。よって `ω^X` の成分 `g` について、`g ≤ Ω_{V+ω^(X+1)}` なら `g ≤ Ω_{V+ω^X}`（`le_Om_of_size`）。`ω^X` の成分は、`+1` の違いを除いて `ω^(X+1)` の成分（`comps_omega_succ`）。
- 角を狭めた（`V3AQNCorner.lean`）: 段 `V` には角がない（`qn_no_corner_V`、`M` の枠 `(r, Lc, q)` の `VSmallF` から）。角があるところでは、`B` の加数の段はすべて `v(q)` より上（`qn_corner_levels`、大きさの比較）。
- 測定: 2 つの子を見よ。目標そのものは `qn5.py` で欄ごとに測り直した。
- 古い `T2SeedQNDom` の第 1 欄は偽だった。反例は、展開した集合の `t = 2` の伸ばし（expPt2）にだけ現れ、基本の集合には現れなかった。この補題を変えるときは、そこでも測る。
- うまくいかなかった道、閉じた道。
  - 1 列落とし（`DropV3`・`VSmallNew`・`q` での `PV2`）は `v_{M.take x}(q) = V + ω^{W_T}` についての主張である。これが `s′` になるのは、`M` で `x − 1` が upgrade しないときだけ。一般には `ω^{W_T} ≤ ω^S` しか分かっていない（`qn_take_t1`）。使わなかった。
  - `M` の枠 `(r, Lc, q)` での `VSmallRAll`・`FrameClosed` は何も言わない: `o_M(q) = Ω_{v(q)}` の引数は `0` なので、枠が書き換えない。そこで使えるのは `VSmallF`（段 `V`、引き金なし）だけ。
  - 祖先の標準形が上界を与えるのは `r` の段だけ（引数 `B + Ω_{v(q)}` がそのまま渡る範囲）。一番低い段より下では、上の枠が書き換えず、上界は道の一番上の列の前の兄弟によるもので、`B` によるものではない。
- 作業ファイル（このディレクトリ）: `qn1.py`（欄ごと）、`qn2.py`（難しい成分）、`qn3.py`（祖先を通る道）、`qn4.py`・`qn5.py`（残りを Lean の形で）、`qnshow.py`（1 つの行列の値）と、それらのログ。
