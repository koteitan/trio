[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# t2-seed-facts

各 `M[n]` の種 `r` で: `o_M(r)` と `o_N(r)` の引数の関係 `SeedRelN`（sv の場合は基本列の基と 1 つずらし `SVFs2`）。C の場合は `r` の数える子の減少も（`T2BelowSeedAtI`）

状態: 🚨 未証明

## 補題

型 `t = 2` の歩（`r = P_2(x)`、`V = v_M(r)`）で、種の場合ごとに 3 つの部分からなる。

sv の場合以外: `n ≥ 2`（`1 ≤ m < n` で `M[m]` の `Good3` を仮定）、`x` 以上の列の値が標準形で `v_N(r) = V` である `N = M[n]` の付値 `σ` について（`v_N(r) = V` は与えられる。`vr_N` で証明済み）:

- `SeedRelN ρ σ r`: `o_M(r) = ψ_V(X)`、`o_N(r) = ψ_V(X′)` となる `X`・`X′` があり、
  - `X′ < X`、`X′` は標準形
  - `X′` の加数はすべて `Ω_{V+1}` 以上
  - `REr X X′`: `X = P + ψ_a(b)`、`X′ = P + T′`、`T′ ≠ 0`
  - `RelR V X′ X`: 段 `u ≤ V`、`X′ < c ≤ X` である `c`、`g ∈ comps u X′` のすべてについて、`g < X′`、または `{0} ∪ comps u c ∪ comps u V` のある `d` で `g ≤ d`
- C の場合（`q = P_0(x) ≠ r` で、`q` が `M` での `r` の最後の数える子でない）: `N` での `r` の数える子の値は左から右へ増えない

sv の場合（`q = r` で、`x − 1` が `x` へ上げる）は、`M` と `T = M.take x` だけについての主張（`SVFs2 M ρ r L`）: `o_M(r) = ψ_V(X)`、`X₁` を `o_T(r)` の引数、`σ = sh V (V+1)`、`fs X j` を `X` の基本列の `j` 番目として、次を満たす自然数 `m` がある:

- 基: `X₁ = fs X m`
- ずらし: すべての `j ≥ m` で `σ(fs X j) = fs X (j+1)`
- 付帯条件: すべての `j > m` で、添字 `j` は範囲内（`ValidLt X j`）で、`fs X j` は `X` から最後の加数を除いたものではない

Lean: `SVFs2`, `svFs_of_2`, `T2BelowSeedAtI`, `t2Below_of_seedI_absW` (`V3ABlwFs2.lean`)。`SVFs`, `core_of_fs`, `svCore_of_fs` (`V3ABlwFs.lean`)。`seedRelN_of_fs` (`V3ABlwFsN.lean`)。`C1Fs2`, `seedRelN_C1` (`V3ABlwC1.lean`)。`SeedRelN`, `SVCore`, `hiAt_of_rer`, `svClosed_of_core` (`V3ABlwCore.lean`)。`SeedRel`, `seedFactsD_of_rel` (`V3ABlwRel.lean`)。`SVClosed`, `seedRel_sv` (`V3ABlwSV.lean`)。以前の形 `T2BelowSeedAtH` (`V3ABlwFs.lean`), `T2BelowSeedAtG` (`V3ABlwCore.lean`), `T2BelowSeedAtF` (`V3ABlwSV.lean`), `T2BelowSeedAtE` (`V3ABlwRel.lean`), `T2BelowSeedAt` (`V3ABlwSplit.lean`), `T2BelowSeedAtC` (`V3ABlwDec.lean`), `T2BelowSeedAtD`, `RwAbove` (`V3ABlwRw.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 2 つの部分からの sv の場合（証明済み、`svFs_of_2`）: `k` についての帰納法で、基とずらしから `σ^k(X₁) = fs X (m+k)` が出る。これが下の等式 `SVFs` である。ずらしは項 `X` と `V` だけについての主張である。測定（`../probe_svfs2.py`、`../svfs2_small_cap20000.log`。79 集合から各 20000 行列を抽出）: sv の場合の歩 20,826 個。基はすべてで成り立つ。ずらしと付帯条件は 124,956 件すべてで成り立つ（`j = m, …, m+5`）。`m = 1` が 19,854 歩、`2` が 670 歩、`3` が 246 歩、`4` が 54 歩、`5` が 2 歩。大きい 7 集合から各 100,000 行列を抽出（`../svfs2_big_cap100000.log`）: 5,948 歩、基はすべてで成り立ち、ずらしと付帯条件は 35,688 件すべてで成り立つ。測定したすべての歩で `v_M(x − 1) = V + ω` で、`v_T(x − 1)` は `V + ω` の基本列の `m` 番目である（`v_T(x − 1) = V + 1`）。つまり `m` は、`X₁` の中で `o(x − 1)` の添字がある位置の番号である。
- 等式 `SVFs`（範囲内のある自然数 `j` で `σ^k(X₁) = fs X j`、かつ `σ^k(X₁)` は `X` から最後の加数を除いたものではない）と、そこから出るもの（証明済み、`svCore_of_fs`・`core_of_fs`）: 自然数の添字での基本列の元 `fs X j` は `X` より小さく（`fs_lt`）、`fs X j ◁ X` を満たし（`lhd_fs`・`lhd_natT_z`）、よって `RelR V (fs X j) X`。`fs` は最後の加数に作用する（`fs_app`）ので、`X` との違いは右端だけである。だから `SVFs` から `SVCore`（`X_k < X`、`REr X X_k`、`RelR V X_k X`）が出て、そこから `SVClosed`、各 `M[n]` の各付値での `SeedRel` が出る。例: `M = (0,0,0)(1,1,1)(2,1,0)(1,1,1)`、`V = 0`、`X = ψ_ω(Ω_ω)`、`X₁ = ψ_ω(Ω_1)`、`X_k = ψ_ω(Ω_{k+1}) = fs X (k+1)`。
- `SVFs` の測定（`../probe_svfs.py`、`../svfs_small_cap20000.log`。79 集合から各 20000 行列を抽出）: sv の場合の歩 20,826 個、`k = 1, …, 4`、83,304 件、失敗 0。大きい 7 集合から各 100,000 行列を抽出（`../svfs_big_cap100000.log`）: 5,948 歩、23,792 件、失敗 0。そのすべてで `X` の共終数の類は `ω` である（だから `ValidLt` はどの添字でも成り立つ）。79 集合では、最小の添字は 79,416 件で `j = k + 1`、残りで `k + 2, …, k + 5`。
- C1 の場合も同じ構造で、シフトは `σ = sh V (v_N(q))`（`v_N(q) = qnS`）である: `C1Fs2`（`V3ABlwC1.lean`）は `SVFs2` に当たるもの（基、ずらし、`j > m` での付帯条件と `fs X j` の加数が高いこと）で、`seedRelN_C1` が、`C1Fs2`・束 `CRel`（閉じた形 `seed_r_value_CV3`）・`N` での `r` の数える子の減少から、各 `M[n]` の各付値での `SeedRelN ρ σ r` を導く。`CRel` は入口の定理の仮定ではない（その欄 `decP` は `HSibColV3` から来る）ので、上の補題の文はこの形を使っていない。測定（`../probe_c1fs.py`、`../c1fs_small_cap6000.log`。79 集合から各 6000 行列を抽出）: C1 の場合の歩 4,982 個。閉じた形は 9,964 回の照合のすべてで評価器の値と一致する。基はすべての歩で成り立つ。ずらし・付帯条件・加数が高いことは 29,892 件すべてで成り立つ（`j = m, …, m+5`）。`m = 1` が 3,534 歩、`2` が 1,438 歩、`3` が 10 歩。大きい 7 集合から各 100,000 行列を抽出（`../c1fs_big_cap100000.log`）: 4,657 歩、失敗 0（ずらし・付帯条件・加数が高いことは 27,942 件）。
- ほかの場合の `o_N(r)` の引数 `X′` についての同じ条件（`../probe_fsarg.py`、`../fsarg_small_cap6000.log`。79 集合から各 6000 行列を抽出、`n = 2, 3`）: ある自然数 `j` で `X′ = fs X j` となるのは、C1 の 9,964 件すべて（と sv の 18,372 件すべて）、qr の 113,882 件中 59,336 件（ちょうど `X′ ◁ X` が成り立つ件）、qn の 63,020 件中 23,894 件。C2 の 2,038 件では 1 件もない。成り立つ所では、これと `X′` の標準形・加数が高いことから `SeedRelN` が出る（`seedRelN_of_fs`）。qr・qn・C2 については補題の形にならない。
- 偽の形: 同じ等式を `fsD` と添字の条件 `DV` で書いたもの（`fsD_lt`・`lhd_fsD`）。`X` の共終数の類が `ω` のとき `DV X j` は偽で、測定した sv の件はすべてそうである。
- `SeedRel` は、`SeedRelN` に「`X` の加数はすべて `Ω_{V+1}` 以上」を足したもの。この欄は `X′ < X`、`X′` の加数が高いこと、`REr` から出る（`hiAt_of_rer`・`seedRel_of_N`）。`SVClosed` は、`SVCore` に反復の標準形と加数が高いことを足したもの。これらは証明済み（`svClosed_of_core`: `isOT_shIt`、および `T2SeedSVFix.hi` と `allGe_sh`）。
- `SeedRel` から出るもの（証明済み、`seedFactsD_of_rel`）: すべての `U` での `RClaimU U ρ σ r`、`REr`、`o_N(r) ◁ o_M(r)`、`o_N(r)` の標準形。加数が高いので `H V X = X`、`H V X′ = X′`（`H_of_high`）。`RelR` から `RelRU` が出る。`V` の成分 `d` で押さえられる成分は、`RClaimU` の前提で処理する。`RelR V X′ X` から `PRelA V X′ X`、よって `◁`（`lhdE_psi_of_prelA`）。標準形は Buchholz 氏の補題 3.4（`closed_of_relR`）。
- sv の場合の閉じた形、等式の 1 つ手前の段（証明済み、`seedRel_sv`）: `seed_r_value_svV3` で `o_N(r) = ψ_V(σ^{n−1}(X₁))`。その入力 `SVRel` は歩の文脈で証明済み（`sv_rw_ofV3`・`t2SVStrict_holds`）で、もう 1 つの入力である `N` での `r` の数える子の減少は `seed_dec_notC`。だから `SVClosed` から、各 `M[n]` の各付値での `SeedRel` が出る。直接の測定（`../probe_sv.py`、`../sv_small_cap20000.log`。79 集合から各 20000 行列を抽出）: sv の場合の歩 20,826 個、`k = 1, …, 4`、83,304 件、どの欄も失敗 0。閉じた形は 41,652 回の照合（`k = 1, 2`）のすべてで評価器の値と一致する。
- `SVFs2`・`SVFs`・`SeedRel` のどれかがどこかで強すぎると分かった場合のために、弱い形でも足りることを証明してある: `T2BelowSeedAtH`（sv の場合は `SVFs`）、`T2BelowSeedAtG`（sv の場合は `SVCore`）、`T2BelowSeedAtF` と `T2BelowSeedAtE`（すべての欄のある `SeedRel`。`T2BelowSeedAtE` ではすべての場合に、閉じた形なしで）、`T2BelowSeedAtC`（`t2-below` の 4 欄そのまま、減少は C の場合だけ）と、`T2BelowSeedAtD`（さらに `RClaimU` は `RwAbove M ρ r` のときだけ。`RwAbove` は、`r` がある `k` の最後の数える子で、`k` の `r` での枠が `M` で書き換えること。そうでなければ `r` に道の段がなく、`RClaimU` は前件が空で成り立つ。`rclaimU_vacuous`）。
- `SeedRel` の欄ごとの測定（`../probe_rel.py`。`relR` は `tools/lhd_exact.py` で厳密に判定。断らない限り `n = 2, 3`）:
  - 100 MB 未満の 79 集合のすべての行列（5,142,121 行列。`../rel_full_part0.log`・`../rel_full_A.log`・`../rel_full_B.log`）: 2,116,124 件、どの欄も失敗 0
  - 大きい 7 集合から各 100,000 行列を抽出（`../rel_big_cap100000.log`）: 344,746 件、どの欄も失敗 0（その前の、各 20000 行列の抽出 `../rel_big_cap20000.log` では 68,942 件、失敗 0）。この 7 集合は全数では測っていない
  - `n = 4, 5`、79 集合から各 1500 行列を抽出（`../rel_small_n45_cap1500.log`）: 62,922 件、どの欄も失敗 0
  - 抽出した測定（79 集合から各 6000 行列、7 集合から各 20000 行列。276,218 件）のうち 262,078 件では、`V` 以下の段での `X′` の成分がすべて `X′` より小さい（`RelR` は第 1 の選択肢で成り立つ）。14,140 件は `c` か `V` の成分による押さえが要る
  - C の場合の減少: 抽出した測定で 12,002 + 1,870 件、失敗 0（`../probe_fields.py`）
- 測定した構造、場合ごと（`../probe_fields.py`・`../probe_seed.py`。79 集合、103,638 歩、207,276 件）:
  - すべての件で `X = P + t`、`X′ = P + t′`、`t′ < t` は加数 1 つずつ。`t′` の添字は、qr・qn のすべての件と、sv・C1・C2 の大半で、`t` の添字より小さい。等しいのは sv の 18,372 件中 4,356 件、C1 の 9,964 件中 560 件、C2 の 2,038 件中 62 件
  - qr: `CL_N(r) = CL_M(r)`、前の子は `o` を保つ、`o_N(x) < o_M(x)`。すべての段での `X′ ◁ X` は 59,336 件で成り立ち、54,546 件で成り立たない（最小: `(0,0,0)(1,1,1)(1,1,1)`、`n = 2`）。`RelR V X′ X` はすべてで成り立つ
  - qn: `CL_N(r) = CL_M(r)`、前の子は `o` を保つ、`o_N(q) < o_M(q)` で、`o_N(q) ◁ o_M(q)` は一度も成り立たない（`o(q)` の添字が変わる: `v_N(q) = V + ω^E`、`v_M(q) = V + ω^{E+1}`）。`r` の `q` での枠は、いつも、`M` で書き換えず `N` で書き換える
  - sv: `CL_N(r) = CL_M(r) ++ [x]`。C1・C2: `CL_N(r) = CL_M(r) ++ [q]`。この 3 つの場合、`r` の前の子のどれかの `o` が `N` と `M` で違う（sv と C1 では `M.take x` の値である: `data_sv`・`data_C`）
  - `RwAbove M ρ r` は 103,638 歩のうち 50,014 歩で成り立つ
- 偽の形: 「`X = P + t`、`X′ = P + t′` で、段 `u ≤ V` での `t′` の成分はどれも、`X′` 以下か、段 `u` での `P` か `V` の成分以下」（`../probe_tail.py` の欄 `dom`。79 集合、`../tail_small_cap6000.log`）。qn の場合の 63,020 件中 102 件、C1 の場合の 9,964 件中 118 件で破れる。qr・sv・C2 ではすべての件で成り立つ。破れる所では、`X′` と `X` の間の項 `c` の成分による押さえが要る。見つかった最小の反例: `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,0)(3,2,1)`、`n = 2`、段 `u = 0`。
- C の場合以外の `r` の数える子の減少は証明済み（`seed_dec_notC`。`../README-ja.md`）。C1 の場合は `data_C` と `CRel.decP`（`M.take x` での `r` の最後の数える子の添字が `v_N(q)` より大きい）から出るはずである。`CRel.decP` は未証明の補題 `HSibColV3` と `SeedVFResV3R21` から来る。行っていない。C2 の場合には、そのような補題がまだない。
- 核心（`X′ < X`、`REr`、`RelR`）への既知の道は閉じた形によるもの。ここでは sv の場合について、`SVFs2` まで進めた。`SVFs2` の 3 つの部分は試していない。ほかの場合も試していない。Lean のソースを読んで分かった、今あるもの:
  - `seed_r_value_qrV3`・`seed_r_value_qnV3`・`seed_r_value_svV3`・`seed_r_value_CV3`（`V3SeedPF.lean`）が、束 `QRRel`・`QNRel`・`SVRel`・`CRel` から `o_N(r)` の閉じた形（シフト `sh V V′` の反復）を与える
  - `SVRel` は歩の文脈で証明済み（`sv_rw_ofV3`・`t2SVStrict_holds`）。`QRRel.w1` は `QRNoSwitchD`（補題 `qr-no-switch`）から、`QNRel.σB` と `CRel.decP` は `HSibColV3`（補題 `sibling-v-le`）から来る。だから、この道がほかの未証明の補題によらないのは sv の場合だけである。これらの束を作る鎖 `seedPFResV3R18_of` … `seedPFResV3_of` は `t2-below` を使わない。`SeedVFResV3R*` の鎖は使う（`seedVFResV3R8_of`）ので、ここでは使えない
  - 古い文脈では、種での `◁` を、証明されなかった閉じた形の残りから導いていた: `T2SeedQRRes.vs`・`T2SeedQRRes.dom`（`seqZ_lhd`）、`k ≥ 1` の `T2SeedQNRes.base`、`T2SeedSVRes.lhd`、`T2SeedCRes.lhd`（`seedL_qr`・`seedL_qn`・`seedL_sv`・`seedL_C`）。標準形は `T2SeedQROT`・`T2SeedQNOT`・`T2SeedSVOT`・`T2SeedCOT` から
  - C2 の場合には閉じた形がない。未証明の補題 `c2-kids` と `c2-root-rel` が、そこでの `r` の子と引数を述べている
