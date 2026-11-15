[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-seeds

`g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

型 `t = 0` の歩で、`n ≥ 2`、`N = M[n]` の付値 `σ`、`g = P_0(r)` について:

- S1: `r` が `g` の数える子なら、`o_M(g) = ψ_{v(g)}(X)`、`o_N(g) = ψ_{v(g)}(X′)`、`o_N(g)` は標準形、`o_N(g) ◁ o_M(g)`、さらにすべての段の集合 `U` で `RClaimU U ρ σ g`
- S2: `r` が `g` の bump の子（`g` の行 1・2 が 0 でない）なら、`v_N(g) ◁ v_M(g)`
- S3: `g` が `p = P_0(g)` の bump の子（`p` の行 1・2 が 0 でない）なら、`v_N(p) ◁ v_M(p)`

`translation_order_res30` の仮定 `hSeeds` は、その型のまま、`hSeeds_of_R` で `HDropInputsV3` と未証明の 2 つの子から証明してある。S1 は証明済みで、S2・S3 は例外の場合だけが残る。細かい道（`hSeeds_of_comp`）では、未証明なのは、上げを失った列での成分の形（`T0S2CompW`・`T0S3CompW`）と、落とす側が破れる 2 つの種の列での吸収（`T0SeedAbsGW`・`T0SeedAbsPW`）である。

Lean: `T0SeedsN` (`V3T0Bad.lean`), `RClaimU` (`V3RelRU.lean`), `T0SeedS2`, `T0SeedS3`, `hSeeds_of_S2_S3` (`V3AT0Seeds.lean`), `hSeeds_of_sums` (`V3AT0S23.lean`), `hSeeds_of_sumsW` (`V3AT0S2W.lean`), `hSeeds_of_R`, `hSeeds_of_weak` (`V3AT0SeedMono.lean`), `hSeeds_of_R2` (`V3AT0SeedR2.lean`), `hSeeds_of_comp` (`V3AT0S2Comp.lean`), `hT0_of_comp` (`V3AT0S3Comp.lean`)

## ツリー

- ✅ [s1-node](s1-node/README-ja.md) — S1: `r` が `g` の数える子のとき、`o(g)` は節として `RClaimU` つきで下がる（`t0_S1_step`）
- 🟡 [s2-weak](s2-weak/README-ja.md) — `r` の子が `M.take x` で弱く変わるとき、または `g` で落とす側の吸収が破れるときの S2（`T0SeedS2R`）
- 🟡 [s3-weak](s3-weak/README-ja.md) — `r` での落としが弱いとき、または `p` で落とす側の吸収が破れるときの S3（`T0SeedS3R`）

依存（子ではない）: [drop-keeps-inv](../../drop-keeps-inv/README-ja.md)（`HDropInputsV3`: `hSeeds_of_R` では欄 `ws`、`hSeeds_of_R2` では欄 `ab` も）

## ポイント

- ここでの記法: `T = M.take x`、その付値を `τ`。`W_M(i)`・`W_T(i)`・`W_N(i)` は列 `i` の bump の項 `bumpW`（`M`・`T`・`N` での値）。`G0`・`G0′` は `r` の子 `k < x` についての `o_M(k)`・`o_T(k)` の和。`o_M(r) = ψ_{v(r)}(Y0 + 1)` のとき `omid = ψ_{v(r)}(Y0)`。
- 欄と、それを使う場所。S1（節の全体）: エンジン `t0_otdG2`（`WfDrL4.lean`）、`V3T0OTDAbsU.lean`、`V3T0OTDAbsU0.lean`。S1（`◁` だけ）・S2・S3: エンジン `t0_dep_lhdU`（`t0_coreG2` と `V3T0CoreAbsU.lean` 経由）。下界の側の上界: S1 は `hCntAtG0_of`（`V3LBT0Main.lean`）、S2 は `hT0BaseB_of`、S3 は `hT0BaseP_of`（`V3LBT0B.lean`、`<` だけ）。
- 今の形は `tmp/codex/inv3v3_inputs_audit_20261101.py` が 86 集合すべてで欄ごとに測定している（厳密な `◁`、`n = 2, 3`）: S1 7,814,666 件、S2 530,410 件、S3 348,832 件、失敗 0。
- 例外の場合の外で S2・S3 を証明する方法（`V3AT0S23.lean`・`V3AT0S2W.lean`・`V3AT0SeedMono.lean`）:
  - S2 は、和の段の事実 `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}` と吸収 `AbsAt M N g` から出る（`t0_S2_sum2`。`t0_S2_of_sum` を、吸収を列 `g` の 1 列だけにして `PV2` で写したもの）。S3 は `omid + o_T(r) ◁ o_M(r)` と `AbsAt M N p` から出る（`t0_S3_sum2`）。
  - S2 の和の段の事実は、`r` の子が弱く変わらなければ成り立つ: 落とす補題の入力 `ws` が強い関係 `BRelS G0′ (G0 + 1)` を与え（`g_levelB2`）、`s2Sum_of_brel` がそれを和の段の事実にする。S3 の和の段の事実は、`r` での落としが強ければ成り立つ（`lhd_sum_of_lhd`）。
  - 種の列での `AbsAt M N i` は、落とす側の吸収 `AbsDropAt`（`v(P_1 i)` の加数 `q` で `W_T(i) ≤ q < W_M(i)` のものが `q ◁ W_M(i)`）と `W_T(i) ≤ W_N(i)` から出る。種の列では `W_T(i) ≤ W_N(i)` をそのまま証明してある（`t0_mono_seedG`・`t0_mono_seedP`）: 種の列の bump の子の下の値は、`x` に依存する列を通らない。
- `N` の任意の付値の文脈は `T0NCtx` で、落とす補題の結論だけから作る（`t0NCtx2`）。下界のために計算した具体的な形（`t0_og_forms`・`t0_base_B`・`t0_base_P`）は `N` の `Good3` を仮定していて、それは `hSeeds` を入力にとる歩の出力なので、ここでは使えない。
- 偽の形: S3 の種の列での落とす側の吸収（すべての S3 の配置で `AbsDropAt M x ρ τ p`）。標準形の 38 列の行列 `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,2,1)(8,2,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,1)(11,2,0)(9,2,1)(10,2,1)(11,1,0)(12,2,1)(11,1,0)(12,0,0)(13,1,1)(14,1,1)(10,2,0)(11,3,1)(12,3,1)(13,1,0)(14,2,1)(14,0,0)` の `p = 33` で破れる（厳密な `◁` で測定、`resid.py`。そこでも S3 そのものは成り立つ。その加数は `W_N(p)` より小さいから）。このため残りでは、落とす側が破れる所に `AbsAt M N` を残してある。
- 旧い補題の偽の形: `t0_S2G`（`V3T0G.lean`）・`t0_S3`（`V3T0S3.lean`）は、`r` より前のすべての列での強い吸収 `AbsWN`（39 列の標準形で偽、`V3T0AbsFalse.lean`）、`ω^{G0′} ⊴ ω^{G0}`（下の測定の S2 の配置 139,963 件のうち 1,566 件で偽）、`o_T(r) ◁ o_M(r)`（S3 の配置 90,801 件のうち 914 件で偽）を仮定している。
- 部品の測定（`resid.py`、厳密な `◁`、100 MB 未満の 79 集合の全行列、5,142,121 行列、1,521,708 歩。ログ `resid_v2.log`、合計は `resid_sum.py`）:
  - S2: 139,963 配置。和の段の事実は全件で成り立つ。`r` の子が弱く変わるのは 9,388 件で、そのときその子は `x − 1` だけ。
  - S3: 90,801 配置。`r` での落としが弱いのは 914 件で、いつも `r = x − 1`、`o_T(r) = ψ_{w′}(0)`。和の段の事実は 914 件すべてで成り立つ。
  - 種の列での落とす側の窓（`[W_T, W_M)` の加数）: S2 は 202 配置で、すべて `q ◁ W_M`。S3 は 31 配置で、30 件が `q ◁ W_M`、1 件が上の反例。
  - 種の列での `AbsAt` の窓（`[W_N, W_M)` の加数、`n = 2, 3`）: S2 は 90 件、S3 は 1 件、すべて `q ◁ W_M`。S2 の最小の例: `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(1,1,1)(2,1,1)(2,1,1)(2,1,0)(3,2,1)(4,2,1)(5,0,0)`、`n = 2`、`g = 8`。
- S1 の分類（`cls.py`、8 集合、各 6,000 行列まで。ログ `cls_cap6000.log`）: 強い 21,858 件、弱くて `v(r) ≤ v(g)` 222 件、弱くて `v(r) > v(g)` 956 件。`r` での落としが弱いのは 14,258 歩のうち 589 歩で、`r = x − 1` が 111、`x − 1` より上の bump 型の `r` が 478。
- 接ぎ木の試験（`graft1.py`・`graft2.py`）: `t = 0` で `AbsWN` が偽になる既知の 2 つの行列と、`HUAC` の 32 列の反例（`V3HUACFalse.lean`）を、各列で切って列 `(a,0,0)` で閉じた行列。S1・S2・S3 の失敗はない。
- Lean のファイル `V3AT0S1.lean`・`V3AT0S23.lean`・`V3AT0SeedMono.lean` は `gen_s1.py`・`gen_s23.py`・`gen_mono.py` が既存のファイルの行範囲から生成する（`PV2`/`WCS2` にした写しと、吸収を 1 列にした写し）。元のファイルが変わったら、範囲を確かめて生成し直す。
- `t = 0` の 2 つの仮定をまとめて（`hT0_of_R2`、`V3AT0AbsFin.lean`。`hT0_of_R3`、`V3AT0AbsDep.lean`）: `HDropInputsV3` と 3 つの残り、`T0SeedS2R2`・`T0SeedS3R2`・吸収の残り `T0AbsWeakRes2`（またはその狭い形 `T0AbsWeakRes3`。`../t0-absorb` を見よ）から `hSeeds` と `hAbsU` が出る。そこでは `hAbsU` を `hSeeds` から証明している（`hAbsU_of_seeds_weak`）ので、種の事実は 2 回使われる: 最上位の定理の仮定 `hSeeds` としてと、`hAbsU` の証明の中で。
- いちばん狭い組み立て（`hT0_of_comp`、`V3AT0S3Comp.lean`）: `HDropInputsV3` と 5 つの残り、`T0S2CompW`・`T0SeedAbsGW`・`T0S3CompW`・`T0SeedAbsPW`（ここの子）と `T0AbsWeakRes4`（`../t0-absorb/abs-weak`）から `hSeeds` と `hAbsU`。そのうち 3 つは `M` と `M.take x` だけの主張である（`T0S2CompW`・`T0S3CompW`・`T0AbsWeakRes4` の 1 つ目の選択肢）。
- 組み立てのための型の確認（`draft_check_forms.lean`、緑、ビルドには入れていない）: `translation_order_res30 hDI hF (hT0_of_R2 hDI h2 h3 hw).2 (hT0_of_R2 hDI h2 h3 hw).1 …` は型が合う。ここで `h2 : T0AtV3 T0SeedS2R2`、`h3 : T0AtV3 T0SeedS3R2`、`hw : T0AtV3 T0AbsWeakRes2`。`hT0_of_R3`（`hw : T0AtV3 T0AbsWeakRes3`）と `hT0_of_comp hDI h2c h2a h3c h3a hw`（5 つの残り）でも同じ。これらの主張で、最上位の定理の 2 つの仮定 `hAbsU`・`hSeeds` を置き換えられる。
- 大きい集合（ロックのもとで `resid.py`、全行列。ログ `resid_big.log`、合計は `resid_sum.py`）: 100 MB を超える 7 集合 `graftQ3`・`graftA3`・`t2ext`・`ext2`・`ext2n2`・`expPt2`・`std_b`（14,545,072 行列、型 `t = 0` の歩 3,877,380）には S2 の配置が 125,242、S3 の配置が 83,615 ある。`r` の子が弱く変わることはなく、`r` での落としはいつも強い。落とす側の窓が空でないのは `g` で 280 配置、`p` で 9 配置で、いつも `q ◁ W_M`。`AbsAt` の窓が空でないのは `g` で 138 件、`p` で 2 件で、すべて `q ◁ W_M`。だから 7 つの大きい集合では残りの例外の場合は起きない。
