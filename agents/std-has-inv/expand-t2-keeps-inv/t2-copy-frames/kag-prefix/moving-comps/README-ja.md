[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# moving-comps

`s − a` の動く位置の成分は押さえられる（`KG3`）

状態: 🚨 未証明

## 補題

写しの枠 `(a, Lv, cv)` と段 `u`（`T2VRAK` が与えるもの）で、`cv = ψ_s(y)`、`V < s` のとき:

- `a ≤ s` なら: `g ∈ compsAN V u n (s − a)` はすべて、`g ≤ Ω_s`、または `g ≤ spArg(a, 0, ΣLv)`、または、ある `d ∈ compsAN V u m (a − V)` で `g ≤ d`
- そうでなければ: `g ∈ compsAN V u n (s − V)` のすべてについて同じこと

`compsAN V u n t` は、`t` の段 `u` の成分のうち、`V` より大きい添字の下だけにあるもの（`σ` が動かす位置）。`s = v_P(c)`（`c` は `i` の数える子）、`a = v_P(i)`。

Lean: `KG3`, `kG2_of_kG3`, `kG3_of_kG2`, `compsAN_add` (`V3ACpVKG.lean`、名前空間 `Ytosk.ACpV`)。最上位の定理の形では `T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => KG3 V a Lv cv u) M)`。

## ツリー

子はない。この補題は葉である。

## ポイント

- 兄弟を複製した族で（2026-11-20。`agents/std-has-inv/make_sibdup_family.py`、標準形 196,645 個。`run_kg3_pkl.py`、ログ `kg3_sibdup.log`）: `s < a` の枠 1,636、動く成分はどれもどれかの場合に入る（`Ω_s` で 21,481）: 失敗 0。
- **2026-11-19 から最上位の定理の仮定**（`translation_order_res38`・`translation_surj_res48`、`V3TopKA.lean`: `T2VRAK KAG2P` の代わりに `T2VRAK KG3`。[kag-prefix](../README-ja.md) を見よ）。`t = 2` の伸ばした集合で測った（`run_kg3_pkl.py`。1 つの pickle に `probe_kg3.py` を走らせる）: `tmp/claude/ext1x_t2.pkl`（225,514 個。`s − a` の動く成分 34,979 個。`kg3_ext1x_t2.log`）と `tmp/claude/expP_t2_C.pkl`（92,388 個。388,002 個。`kg3_expP_t2_C.log`）で失敗 0。そこではどれも `≤ Ω_s` か、`a − V` の動く成分そのもので、「状態以下」の選択肢は一度も要らない。`tmp/claude/expP_t2.pkl` の全体（2,460,115 個。動く成分 2,054,961 個。`kg3_expP_t2.log`）でも同じ。
- これから `KAG2P` の第 2 欄 `KG2` が出る（`kG2_of_kG3`、緑）。逆に `KG2` からこれが出る（`kG3_of_kG2`）: 第 2 欄を、`a ≤ s` のとき `s − a` の動く成分だけに限ったものである。未証明。
- 帰着は項についての主張である: 標準形の `V ≤ a ≤ s` で `s − V = (a − V) + (s − a)`（`add_sub_cancel'`・`sub_add_dist`）。和の動く成分は、2 つの項のどちらかの動く成分である（`compsAN_add`）。`a − V` の動く成分は、第 3 の選択肢で `d = g` としたもの。
- `KG3` は `KG2` を限ったものなので、`KAG2` の前の測定がそのまま当てはまる: 86 集合で失敗 0（`tmp/claude/kag2_20261106.log`、`tmp/claude/t2vrak86_20261106.log`、2026-11-06）。
- 15 集合・各 1,500 行列での測定（`../probe_ka.py`、`../probe_ka_cap.log`）。`s − V` の動く成分 `g` ごとに: 3,256 個はそのまま `a − V` の動く成分。7,231 個は `≤ Ω_s`。134 個は `≤ spArg(a, 0, ΣLv)` が要る。第 3 の選択肢が `g ≠ d` で要ることはない。
- `a − V` のものでない動く成分がある枠はどれも、`P_1(c) = i`、`c` の行 2 が 1、`c` に上げがない。このとき `s = a + W` で、`s − a = W = ω^(1 + c の bump の項)`。だから未証明の部分は、子 `c` の bump の加数 `W` の動く成分についての主張である: `W = ψ_w(y′)` とすると、`y′`、その動く成分、`w − V` の動く成分。`w` は `c` の bump 子の子の `v` で、`y′` の高い部分はその列の `o` の引数から来る。
- 使う側が読む枠（`cv = ψ_s(y)`、`V < s`、書き換えの条件、`y` の高い部分が 0 でない）では、使う側 `qVRAshK_KVRA3` は `QVRAt a Lv cv u` も持っている。これは `P = M[n − 1]` の `VSmallRAll` の、この枠・この段での主張である: `s` の段 `u` の成分 `g` はすべて、`Ω_s` 以下、`spArg(a, 0, ΣLv)` 以下、または `a` の段 `u` の成分 `d` 以下。`s − a` の動く成分は `s` の成分である。だからそういう枠では `KG3` の最初の 2 つの選択肢はただで手に入り、中身は次のことだけ: `s − a` の動く成分が `Ω_s` も状態も超えるとき、`d` を `a − V` の動く位置にとれる。`hAGP` の型は、使う側が読まない枠も含めて、すべての写しの枠で `KG3` を求めている。
- 測定（`../../v-dom/probe_trig.py`、`../../v-dom/probe_trig_cap.log`、16 集合・各 1,500 行列。使う側が読む（枠, 段）の組 20,055 個、読まない組 30,989 個）: `s − a` の動く成分で `a − V` の動く成分でないものは、`Ω_s` 以下（読む 1,196 個、読まない 8,575 個）か、状態以下（読む 125 個、読まない 9 個）。第 3 の選択肢が要ったことはない。
- 位置で分けた測定（`probe_kg3.py`、`probe_kg3_cap.log`、16 集合・各 1,500 行列）。`s − a = ψ_w(Y) + c′` と書く。動く成分は、`Y`、`Y` の動く成分、`w − V` の動く成分のどれかで、`c′` から来たものはない。成り立つ最初の選択肢を、成分ごとに数えた:

  | `w` と `a` | 位置 | そのまま `a − V` にある | `≤ Ω_s` | 状態以下 |
  |---|---|---|---|---|
  | `w = a` | `Y` | 27 | 1,318 | 90 |
  | `w = a` | `Y` の中 | 438 | 2,485 | 44 |
  | `w = a` | `w − V` の中 | 564 | 0 | 0 |
  | `w < a` | `Y` | 194 | 63 | 0 |
  | `w < a` | `Y` の中 | 64 | 48 | 0 |
  | `w < a` | `w − V` の中 | 32 | 0 | 0 |
  | `w > a` | `Y` | 88 | 5,017 | 0 |
  | `w > a` | `w − V` の中 | 188 | 1,577 | 0 |

  `w = a` なら、`w − V` の成分は定義から `a − V` の成分である。状態が要るのは `w = a` のときだけで、`Y` とその動く成分に対して: `Y` は `c` の bump の加数 `ω^X` の引数。`w` は `c` の bump 子の子の `v` で（`bumpX_index`、`V3VAncPos.lean`）、`w = a` は、その列が `i` と同じ `v` を持つことを言う。（枠, 段）の組 437 個では `s < a`。
- 試していない道: `Cons P`（`c` での等式 `vRhs`）から `s = add a W` を出し、残りを行列の言葉で `W` についての主張にする。`W = 1` なら動く成分はない。
- 第 3 の選択肢のない前の形（`KAG`）は偽: 接ぎ木の集合で 2,643 件破れる（`tmp/claude/measure_kag2.py`、`V3T2VRAK2.lean`）。
- **新しい C2 の行列（2026-12-11。`kg3_ext1c2.log`）。** `run_kg3_pkl.py` を `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame/c2-chain-path` の `ext1_c2_prefix.json` と `ext1_c2_gen2.json` の C2 の行列 7,193 個に使った: `FAIL` はない（動く成分 291 個はすべて `≤ Ω_s`。`s < a` の枠 9,648）。
