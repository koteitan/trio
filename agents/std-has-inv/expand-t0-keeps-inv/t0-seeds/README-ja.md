[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t0-seeds

`g = P_0(r)` のまわりの値は `M[n]` で `◁` の意味で下がる（`T0SeedsN`）

状態: 🟡 還元済み（未証明の補題から Lean で証明済み）

## 補題

型 `t = 0` の歩で、`n ≥ 2`、`N = M[n]` の付値 `σ`、`g = P_0(r)` について:

- S1: `r` が `g` の数える子なら、`o_M(g) = ψ_{v(g)}(X)`、`o_N(g) = ψ_{v(g)}(X′)`、`o_N(g)` は標準形、`o_N(g) ◁ o_M(g)`、さらにすべての段の集合 `U` で `RClaimU U ρ σ g`
- S2: `r` が `g` の bump の子（`g` の行 1・2 が 0 でない）なら、`v_N(g) ◁ v_M(g)`
- S3: `g` が `p = P_0(g)` の bump の子（`p` の行 1・2 が 0 でない）なら、`v_N(p) ◁ v_M(p)`

`translation_order_res30` の仮定 `hSeeds` は、その型のまま、子から証明してある:
`hSeeds_of_S2_S3`（2 つの欄 S2・S3 から）と `hSeeds_of_sums`（未証明の子の 4 つの残りから）。

Lean: `T0SeedsN` (`V3T0Bad.lean`), `RClaimU` (`V3RelRU.lean`), `T0SeedS2`, `T0SeedS3`, `hSeeds_of_S2_S3` (`V3AT0Seeds.lean`), `hSeeds_of_sums` (`V3AT0S23.lean`)

## ツリー

- ✅ [s1-node](s1-node/README-ja.md) — S1: `r` が `g` の数える子のとき、`o(g)` は節として `RClaimU` つきで下がる（`t0_S1_step`）
- 🚨 [s2-sum](s2-sum/README-ja.md) — S2: bump の子 `r` での和の段の事実 `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}`（`T0S2Sum`）
- 🚨 [s3-sum](s3-sum/README-ja.md) — S3: `r` での落としが弱いときの和の段の事実 `omid + o_T(r) ◁ o_M(r)`（`T0S3Sum`）
- 🚨 [seed-abs](seed-abs/README-ja.md) — 種の列 `g`（S2）・`p`（S3）での吸収 `AbsAt`（`T0SeedAbsG`・`T0SeedAbsP`）

## ポイント

- 欄と、それを使う場所。S1（節の全体: 形・標準形・`◁`・`RClaimU`）: エンジン `t0_otdG2`（`WfDrL4.lean`）、`V3T0OTDAbsU.lean`、`V3T0OTDAbsU0.lean`。S1（`◁` だけ）・S2・S3: エンジン `t0_dep_lhdU`（`t0_coreG2` と `V3T0CoreAbsU.lean` 経由）。下界の側の上界: S1 は `hCntAtG0_of`（`V3LBT0Main.lean`）、S2 は `hT0BaseB_of`、S3 は `hT0BaseP_of`（`V3LBT0B.lean`、`<` だけ）。
- 今の形は `tmp/codex/inv3v3_inputs_audit_20261101.py` が 86 集合すべてで欄ごとに測定している（厳密な `◁`、`n = 2, 3`）: S1 7,814,666 件、S2 530,410 件、S3 348,832 件、失敗 0。`RClaimU` は全件で十分条件により確認。
- 証明のための分類（`probes/cls.py`、8 集合、各 6,000 行列まで、14,258 歩、`n = 2, 3`、厳密な `◁`。ログ `probes/cls_cap6000.log`）。`T` = `M.take x`。
  - `r` での落としは 13,669 歩で強く（`o_T(r) ◁ o_M(r)`）、589 歩で弱い。弱い歩ではいつも `o_T(r) = ψ_{w′}(0)`、`w′ < v(r)`。そのうち `r = x − 1` が 111、`r ≠ x − 1`（`x − 1` より上の bump 型の `r`）が 478。
  - S1: 強い 21,858 件、弱くて `v(r) ≤ v(g)` 222 件、弱くて `v(r) > v(g)` 956 件。最初の写しの根が `N` で `g` の数える子でないのは 326 件で、すべて強い場合。
  - S2: 2,240 件、すべて `r` での落としが強い。`t0_S2G` の旧い仮定 `ω^{G0′} ⊴ ω^{G0}` はそのうち 512 件で偽。和の段の事実は全件で成り立つ。
  - S3: 強い 1,396 件、弱い 180 件。和の段の事実は全件で成り立つ。
  - この標本では、`AbsAt` の窓（`v(P_1 i)` の加数 `q` で `ω² ≤ q`、`W_N(i) ≤ q < W_M(i)`）はどの列にも現れない。
- 下界のために計算した具体的な形（`t0_og_forms`・`t0_base_B`・`t0_base_P`）は `N` の `Good3` を仮定している。それは `hSeeds` を入力にとる歩の出力なので、ここでは使えない。証明では、落とす補題の結論だけから作った `N` の任意の付値の文脈 `T0NCtx`（`t0NCtx2`、`V3AT0S1.lean`）を使う。
- 旧い補題 `t0_S2G`（`V3T0G.lean`）・`t0_S3`（`V3T0S3.lean`）は、`r` より前のすべての列での強い吸収 `AbsWN`（39 列の標準形で偽、`V3T0AbsFalse.lean`）と、強い形 `ω^{G0′} ⊴ ω^{G0}`・`o_T(r) ◁ o_M(r)`（上の標本の 512 件・180 件で偽）を仮定している。ここの証明は `t0_S2GW`・`t0_S3W`（`V3T0BadS2.lean`・`V3T0BadS3.lean`）を、吸収を実際に使う 1 列だけにして写したものを使う。
- 接ぎ木の試験（`probes/graft1.py`・`probes/graft2.py`）: `t = 0` で `AbsWN` が偽になる既知の 2 つの行列と、`HUAC` の 32 列の反例を、各列で切って列 `(a,0,0)` で閉じた行列。S1・S2・S3 の失敗はなく、種の列に窓もない。
