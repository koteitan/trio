[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# engine-on-call-set

`DepX`・`glueQ` に縛られない、任意の呼び出しの集合についてのエンジン

状態: ✅ 証明済み

## 補題

`D` を値が変わる呼び出しの集合（呼び出しは `(o, i)` か `(v, i)`）、`E` を呼び出しの集合（関係を運ぶ鎖）、`Bo`・`Bv` を基の呼び出し、`X ≤ |M|` を `E ⊆ {i < X}` となる上界とし、付値 `σ` が次を満たすとする:

- 列が `X` より前で `D` の外のすべての呼び出しで、`σ` は `ρ` と等しい
- `E` の基でないすべての呼び出しで、`σ` は `M` の定義の等式を満たす
- `E` の基でない呼び出しは、`D` の中の依存がちょうど 1 つで、その依存は `E` に入る（`OShapeS`・`VShapeS`）
- 基の呼び出しで関係（`o` には `RO`、`v` には `RS`）が成り立つ
- `o` の基を `D` の子に持つ `E` の `o` の枠で、親の上界・新しい側に引き金がない・「基の 0 の引数が 0 のまま」のどれかが成り立つ（`hLeaf`）

このとき、`E` のすべての呼び出しで関係が成り立つ。とくに `E` の `(o, i)` で `fsD(ρ.o i, η) ≤ σ.o i`。

Lean: `Ytosk.ALbE.lb_engine_chain`（順位の帰納法）、`lb_engine_chain'`（`E` のすべての呼び出しについての結論）、`lb_chain_fsD`（`E` の `o` の呼び出しでの下界）、`lb_engine_set`（`E = D` の場合）、`OShapeS`、`VShapeS`（`V3ALbESet.lean`）。`lb_engine_val`・`lb_val_fsD`（値の形。`D` と `X` がない）、`OShapeV`、`VShapeV`、`lb_engine_depX`（`o(x)` に届く呼び出しの上の形。既存の形 `OShapeD`・`VShape` から）（`V3ALbEVal.lean`）。`lb_engine_depS`・`lb_depS_fsD`（`D = DepS M S` の中の閉包 `DepS M SE` の上の形。順序保存の側の形 `OShW`・`VSh` から）（`V3ALbEDepS.lean`）。`lb_assemble`・`lb_assemble_fsD`（2 つの行列。`t2_assembleOT` の仮定）（`V3ALbEAsm.lean`）

## ツリー

子はない。この補題は葉である。

## ポイント

- Interface: Lean の主張（`Ytosk/lean/Ytosk/V3ALbESet.lean`、名前空間 `Ytosk.ALbE`。緑、`leanman check` の終了コード 0、公理は `propext`・`Classical.choice`・`Quot.sound`。モジュール `Ytosk.V3ALbESet` はビルド済みで import できる）。`M` は古い行列 `A`、`ρ` はその付値、`σ` は `N = A[n]` の付値（任意の付値でよい）、`D`・`E : Bool → Nat → Prop`（`true` = `o`、`false` = `v`）、`Bo`・`Bv : Nat → Prop`、`X : Nat`（`t = 2` では `X = x`、または基を `(o, r)` として `X = r + 1`）。

  ```
  theorem lb_engine_chain' (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
      {D E : Bool → Nat → Prop} {Bo Bv : Nat → Prop} {X : Nat} (hXM : X ≤ M.length)
      (hEX : ∀ b i, E b i → i < X)
      (hOffO : ∀ i, i < X → ¬ D true i → σ.o i = ρ.o i)
      (hOffV : ∀ i, i < X → ¬ D false i → σ.v i = ρ.v i)
      (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
      (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
      (hEo : ∀ i, E true i → ¬ Bo i → σ.o i = oRhs M σ i)
      (hEv : ∀ i, E false i → ¬ Bv i → σ.v i = vRhs M σ i)
      (hOS : ∀ i, E true i → ¬ Bo i → OShapeS M D E i)
      (hVS : ∀ i, E false i → ¬ Bv i → VShapeS M D E i)
      (hSo : ∀ i, E true i → Single (σ.o i))
      (hSv : ∀ i, E false i → isOT (σ.v i) = true)
      (hLeaf : ∀ i L c R, E true i → ¬ Bo i → ¬ D false i → children M i = L ++ c :: R → Bo c →
        σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
          (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
      (∀ i, E true i → RO η (ρ.o i) (σ.o i)) ∧ (∀ i, E false i → RS η (ρ.v i) (σ.v i))
  ```

  - `lb_chain_fsD` は同じ仮定で、結論が `E true i → fsD (ρ.o i) η ≤ σ.o i`。`lb_engine_chain` は順位つきで、結論が `EngLBG η ρ σ Bo b i` の形（`V3LBEngineG.lean`: `RO` と「`i` が基でなければ、0 の引数は 0 のまま」、または `RS`）。`lb_engine_set` は `E = D` の場合。
  - `OShapeS M D E i`: `E false i` で `i` の子がすべて数えない子であるか、`¬ D false i` で `children M i = L ++ c :: R`、`c` は数える子、`E true c`、`R` の子はすべて数えない子、`L` の数える子は `D` に入らない。
  - `VShapeS M D E i`: `entry M 1 i ≠ 0`、`i` の行 1 の親は `D` に入らない、かつ、`entry M 2 i = 0` で `upg M i = some k`・`E false k`（`k` は `i + 1` に限らない）であるか、`entry M 2 i ≠ 0` で `children M i = L ++ [j]`、`col M j = bump M i`、`children M j = K ++ [k]`、`E true k`、`K` の `d` は `D` に入らない、`L` の bump の子 `d` の子は `D` に入らない。
  - `DepX`・`glueQ`・最後の列は現れない。基は `o` の呼び出しでも `v` の呼び出しでもよく、いくつあってもよい。`E ⊆ D` と `Bo`・`Bv ⊆ E` は要求しない。
  - 値の形 `lb_engine_val`（`V3ALbEVal.lean`、緑、モジュールはビルド済み）: `D` も `X` もない。仮定は `hEM : ∀ b i, E b i → i < M.length`、上と同じ `hBo`・`hBv`・`hEo`・`hEv`・`hSo`・`hSv`、`hOS : … → OShapeV M ρ σ E i`、`hVS : … → VShapeV M ρ σ E i`、`¬ D false i` を `σ.v i = ρ.v i` に替えた `hLeaf`。結論は同じ。`OShapeV`・`VShapeV` は `OShapeS`・`VShapeS` の「`D` に入らない」を「`σ` の値が `ρ` の値と同じ」に替えたもの（`σ.v i = ρ.v i`、`σ.o d = ρ.o d`、行 1 の親 `m` で `σ.v m = ρ.v m`）。`D` を「`σ` と `ρ` の値が違う呼び出し」に取った `lb_engine_chain'` である。
  - `o(x)` に届く呼び出しの上の形 `lb_engine_depX`（`V3ALbEVal.lean`）: `D = E = DepX M x` の `X` より前の部分。既存の形 `OShapeD M x i`・`VShape M x i`（`hOS_t1X` と `oShapeD_of_oShape`、`dv_shapeX` が与える）と、`hScO`・`hScU`・`hScB`（「集合の中の依存は `X` より前にある」）を仮定する。`lb_engine_gen` の仮定で、つないだ付値を `σ.o i = oRhs M σ i`・`hOffO`・`hOffV` に替えたもの。cnt の型に `X = x`・`Bo = {q}` で合う。
  - 種の閉包の上の形 `lb_engine_depS`（`V3ALbEDepS.lean`、緑、モジュールはビルド済み）: `D = DepS M S`（順序保存の側の集合。`S` はその種）、鎖 `E = DepS M SE` の `bnd` より前の部分、基 = 種 `SE`（`hsub : ∀ b j, SE b j → DepS M S b j`）。形は `V3T2Top.lean` の形で受け取る: `hDvNil : ∀ c, c < bnd → DepS M S false c → CL M c = []`、`hOSh : OShW M S W bnd`（`OSh` は `oShW_of_oSh` で変換）、`hVSh : VSh M S bnd`。`qr_shapes`・`sv_shapes`・`qn_shapes`・`qu_shapes`・`qnu_shapes` が与える形である。追加の仮定: 鎖の基でない呼び出しは `S` の種でも弱い呼び出しでもない（`hnSo`・`hnSv`）、鎖の中の依存は `bnd` より前にある（`hScO`・`hScU`・`hScB`）。`oShapeS_of_depS`・`vShapeS_of_depS` が呼び出しごとの橋で、鎖の呼び出しは作り方から鎖の中に依存を持ち（`depS_o_cases`・`depS_v_cases`）、`D` の形がそれを `D` の中のただ 1 つの依存と言う。
  - 2 つの行列の形 `lb_assemble`（`V3ALbEAsm.lean`、緑、モジュールはビルド済み）: `t2_assembleOT`（`V3ExpT2AO.lean`）の仮定を同じ名前で取る — `bnd` より前の `M` と `N` の構造の一致（`hchA`・`he`・`hpar1`・`hupg`・`hcnt`・`hxSW`・`hupS`・`hbjN`・`hbjS`・`hbkS`）、`D = DepS M S` の形（`hDvNil`・`hOS`・`hVSh`）— に加えて、`Cons N σ`、`Good3 N σ`、`D` の外の値（`hoff`、`t2_off_gen` の結論）、`hsub`、`hnSo`、`hnSv`、基、`hLeaf`。「`σ` が `M` の等式を満たす」ことは導く（`oRhs_eq_chain`・`vRhs_eq_chain`）。`hSo`・`hSv` と上界 `hScO`・`hScU`・`hScB` も導く。この形を使っている型の補題は今のところない。具体的な場合に当てはめたことはない。
  - 型ごとの補題が渡すもの: `D`（列が `x` より前で値が変わる呼び出し。`hOffO`・`hOffV` は「`x` より前でほかに変わるものがない」）、基から `(o, Rt)` までの鎖 `E`、基での `RO`（上界と下界の両方。下界は狭義か `η ≠ 0`）、`E` の基でない呼び出しで「`σ` が `A` の等式を満たす」こと（`Cons N σ` と 2 つの右辺の一致から）、2 つの形、`hSo`・`hSv`（`Good3 N σ` から）、`hLeaf`。
- `D` と `E` を分ける理由: `t = 2` では、値は変わるが下界が成り立たない呼び出しがある（下の「偽の形」）。それらは `D` に入り、`E` には入らない。`E` に入らない変わる呼び出しは、`E` の基でない呼び出しの枠に現れなければよい。
- エンジンの使い手（2026-11-15）: upg の型は `lb_chain_fsD` を、`D = E` =「`A.take x` で `o(x − 1)` に届く `r` より前の呼び出し」と `(o, r)`、基 `(o, r)`、`X = r + 1` で使う（`t2_engine_upg`、`V3ALbUMain.lean`）。bump の型は `lb_engine_chain'` を、`D = E` =「`o(r)` に依存する `r + 1` より前の呼び出し」（`DX M r (r + 1)`）、基 `(o, r)`、`X = r + 1` で使う（`t2_engine_bump`、`V3ALbBMain.lean`。形は接頭辞 `M.take (r + 1)` から取っている。`V3ALbBShape.lean`）。cnt の型は古い `lb_engine_gen` を使う（`t2_engine_cnt`、`V3ALbCMain.lean`）。cnt では値が変わる呼び出しが `o(x)` に届く呼び出しだからである。
- 測定（`probe_walk.py`、33 集合、それぞれ標本は多くて 4,000 個、`n = 2, 3, 4`、ログ `walk_33sets_cap4000_n4.log`。型 2 の行列 33,346 個、組 `(A, n)` 100,038 個: cnt 61,110、bump 26,961、upg 11,967）。`D` = `x` より前で値が変わる呼び出し。`(o, Rt)`（`Rt` = 最後の根）から、呼び出しが `σ` で `A` の等式を満たし `D` についての形を持つあいだ下へたどる。どちらかが破れる最初の呼び出しで止まる（`sb`）。`rb` = たどった道の上で、それ自身とそれより上のすべての呼び出しで関係が成り立つ一番下の呼び出し。下の数はどれも例外 0。
  - 道は `D` の外に出ない。`sb` は `(o, q)` か `(o, P_0(q))` で、`rb` も同じ。3 つの型のどれでも基は `o` の呼び出しである。`v` の呼び出しを基にする必要はない。
  - cnt: すべての `n` で `sb = rb = (o, q)`（61,110）。`(o, q)` では `σ` で `A` の等式が成り立ち、子 `x` だけが範囲の外にある。
  - upg: すべての `n` で `sb = rb = (o, q)`（11,967）。`(o, q)` では等式が破れる（`x` が数える子になる）。
  - bump: 20,529 組で `sb = (o, q)`、6,432 組で `sb = (o, P_0(q))`。`n = 2, 3` では `rb = sb`。`n = 4` では 8,987 のうち 7,643 で `rb = (o, P_0(q))`、1,344 で `rb = (o, q)`。5,499 で下界が `(o, q)` で破れ、`(o, P_0(q))` から上で成り立つ。（型の担当の報告では cnt・upg で `q = r`、bump で `P_0(q) = r`。どの型でも基は `(o, r)`、`r = P_2(x)` である。）
  - `E` = `rb` に依存する呼び出しの閉包（`x` より前）、基 = `rb` だけ、とすると、`rb` 以外の `E` の呼び出しはすべて `D` に入り、`σ` で `A` の等式を満たし、`D` についての形を持ってその依存が `E` に入り、関係が成り立つ（1,420,620 呼び出し）。閉包が道より大きい組が 51,744 ある（横の枝）が、差し支えない。
  - この閉包の外にある `D` の呼び出しは、bump と upg ではすべての組にあり、cnt では 1 つもない。
  - 範囲の形（`probe_walk.py`、8 集合、それぞれ標本は多くて 2,500 個、`n = 2, 3, 4`、ログ `walk_scope_8sets_cap2500_n4.log`。cnt 9,408 組、upg 1,968 組、bump 5,586 組）: `X = col(rb) + 1` とすると、cnt・upg のすべての組で、列が `col(rb)` 以下の値が変わる呼び出しはちょうど `rb` の閉包である。だから cnt・upg では `lb_engine_set`（`E = D`）が `X = q + 1` で使える。bump では、`rb = (o, P_0(q))` の 2,268 組で成り立ち、`rb = (o, q)` の 3,318 組で破れる。破れる組では、`rb` の列にある `(v, q)` が閉包の外の値が変わる呼び出しである。
  - 大きい `n`（`probe_walk.py`、std_a・Cprime・graftM36、それぞれ標本 500 個、`n = 2 … 6`、ログ `walk_3sets_cap500_n6.log`。型 2 の行列 696 個、3,480 組、例外 0）: cnt・upg はすべての `n` で `rb = (o, q)`。bump は `n = 4` で 278 行列のうち 181、`n = 5` と `n = 6` では 278 のすべてで `rb = (o, P_0(q))`。bump の基は `(o, P_0(q))` で、それより上には動かない。
  - 大きい `t = 2` の 2 集合（共有ロックの下の `probe_walk.py`、t2ext と expPt2、それぞれ標本 3,000 個、`n = 2, 3, 4`、ログ `walk_t2ext_cap3000_n4.log`・`walk_expPt2_cap3000_n4.log`。3,030 組と 9,000 組）: 結果は同じで例外 0。`sb` と `rb` は `(o, q)` か `(o, P_0(q))`。
  - `sb = (o, P_0(q))` となる bump の組（この 8 集合で 1,488）は、ちょうど「`q` が上げの的で、`x` が `q` の最後の子」の組である。`q` は `A` で topped なので `A` では `P_0(q)` の数える子でなく、`N` では数える子になる。
  - 道の上の枠の種類: 最後の数える子 747,336、添字だけ 181,647、bump の枠 181,647、上げの枠 66,921。
  - `rb` のすぐ上の枠での `hLeaf`（それが `o` の枠のとき。72,925 枠）: 1 つめの選択肢（`σ.o i ≤ ρ.o i`）はすべての例で成り立つ。cnt・upg では 3 つめもすべての例で成り立つ。bump では、基が `(o, q)` のとき 1 つめだけが成り立ち（15,030）、基が `(o, P_0(q))` のとき 3 つめも成り立つ。
  - `hSo`・`hSv`（道の上の新しい値が単項・標準形）と `(o, Rt)` での関係は、すべての組で成り立つ。
- 偽の形（`probe_set.py`・`probe_walk.py` で見つけた。前の測定 `tmp/claude/t2base.py` は `n = 2, 3` だけだった。`lb-t2-bump`・`lb-t2-upg` の担当も独立に同じことを見つけている。件数はそれぞれの README にある）:
  - `v` の基 `(v, q)`（bump）・`(v, x − 1)`（upg）での `RS` は `n = 2` ですでに偽。古い値の最後の加数 `W` の引数が後続（bump は `W = ω^(P + 1)`、upg は `W = ω`）なので、`RO` の欄 `isSucc y = false` が破れる。最小の例: bump `(0,0,0)(1,1,1)(2,1,1)`（`v_A(1) = ω^2`、`v_N(1) = ω`）、upg `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`（`v_A(6) = ω`、`v_N(6) = 1`）。
  - bump の型の `(v, q)` と `(o, q)` での下界は `n ≥ 4` で偽。`(0,0,0)(1,1,1)(2,1,1)`、`n = 4`: `v_A(1) = ω^2`、`v_N(1) = ω`、`fsD(v_A(1), 2) = ω·2`。`o_A(1) = Ω_{ω^2}`、`o_N(1) = ψ_ω(Ω_{ω·4})`、`fsD(o_A(1), 2) = Ω_{ω·2} > o_N(1)`。`(o, 0) = (o, P_0(q))` では下界が成り立つ: `o_N(0) = ψ_0(Ω_{ω·4})`、`fsD(o_A(0), 2) = ψ_0(Ω_{ω·2})`。
  - upg の型の `(v, x − 1)`・`(o, x − 1)` と、`x − 1` から `q` までの間の呼び出しでの下界は `n ≥ 4` で偽。`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`（`x − 1 = 6`、`q = 0`）、`n = 4`: `v_A(6) = ω → 1`、`o_A(6) = Ω_ω → Ω_1`、`o_A(4) = ψ_{ω^2}(Ω_ω) → ψ_{ω^2}(Ω_1)` で、古い値の `fsD(·, 2)` のほうが大きい。`(o, q) = (o, 0)` では下界が成り立つ。
  - `n = 2, 3` でこれらの下界が成り立つのは、`fsD(·, 0)`・`fsD(·, 1)` が小さいからにすぎない。`n ≥ 4` で測ること。
- 証明は `lb_engine_gen` の証明で、つないだ付値を `σ` に替えたもの。`oRhs_frame_gen`・`v_upgQ`・`v_bumpQ` はもともと任意の 2 つめの付値について述べてある。`σ` の bump の項は証明の中で計算する（前の bump の子の子が `X` より前にあることは `sib_before_lt` から）。
- `t = 0` では、つないだ付値 `glueQ` がすべての列で `σ` と一致した。エンジンを `σ` で直接述べれば、その回り道がなくなる。
