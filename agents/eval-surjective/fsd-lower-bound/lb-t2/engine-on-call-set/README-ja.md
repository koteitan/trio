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

Lean: `Ytosk.ALbE.lb_engine_chain`（順位の帰納法）、`lb_engine_chain'`（`E` のすべての呼び出しについての結論）、`lb_chain_fsD`（`E` の `o` の呼び出しでの下界）、`lb_engine_set`（`E = D` の場合）、`OShapeS`、`VShapeS`（`V3ALbESet.lean`）。`lb_engine_val`・`lb_val_fsD`（値の形。`D` と `X` がない）、`OShapeV`、`VShapeV`、`lb_engine_depX`（`o(x)` に届く呼び出しの上の形。既存の形 `OShapeD`・`VShape` から）（`V3ALbEVal.lean`）

## ツリー

子はない。この補題は葉である。

## ポイント

- Interface: Lean の主張（`Ytosk/lean/Ytosk/V3ALbESet.lean`、名前空間 `Ytosk.ALbE`。緑、`leanman check` の終了コード 0、公理は `propext`・`Classical.choice`・`Quot.sound`。モジュール `Ytosk.V3ALbESet` はビルド済みで import できる）。`M` は古い行列 `A`、`ρ` はその付値、`σ` は `N = A[n]` の付値（任意の付値でよい）、`D`・`E : Bool → Nat → Prop`（`true` = `o`、`false` = `v`）、`Bo`・`Bv : Nat → Prop`、`X : Nat`（`t = 2` では `X = x`）。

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
  - 型ごとの補題が渡すもの: `D`（列が `x` より前で値が変わる呼び出し。`hOffO`・`hOffV` は「`x` より前でほかに変わるものがない」）、基から `(o, Rt)` までの鎖 `E`、基での `RO`（上界と下界の両方。下界は狭義か `η ≠ 0`）、`E` の基でない呼び出しで「`σ` が `A` の等式を満たす」こと（`Cons N σ` と 2 つの右辺の一致から）、2 つの形、`hSo`・`hSv`（`Good3 N σ` から）、`hLeaf`。
- `D` と `E` を分ける理由: `t = 2` では、値は変わるが下界が成り立たない呼び出しがある（下の「偽の形」）。それらは `D` に入り、`E` には入らない。`E` に入らない変わる呼び出しは、`E` の基でない呼び出しの枠に現れなければよい。
- 測定（`probe_walk.py`、std_a の 3,000 個の標本、`n = 2 … 5`、ログ `walk_std_a_cap3000_n5.log`）。`D` = `x` より前で値が変わる呼び出し。`(o, Rt)`（`Rt` = 最後の根）から、呼び出しが `σ` で `A` の等式を満たし形を持つあいだ下へたどる。どちらかが破れる最初の呼び出しで止まる（`sb`）。`rb` = たどった道の上で、それ自身とそれより上のすべての呼び出しで関係が成り立つ一番下の呼び出し。`E` = `rb` までの道、基 = `rb` だけ、とすると、エンジンの仮定はすべて成り立つ（形と等式は作り方から。`hLeaf`・`hSo`・`hSv` は測定で例外 0）。
  - cnt（387 行列）: すべての `n` で `sb = rb = (o, q)`。`(o, q)` では `σ` で `A` の等式が成り立ち、子 `x` だけが範囲の外にある。
  - upg（39）: すべての `n` で `sb = rb = (o, q)`。`(o, q)` では等式が破れる（`x` が数える子になる）。
  - bump（38）: 36 個で `sb = (o, q)`、2 個で `sb = (o, P_0(q))`（`q` が上げの的で `x` によって topped になっている場合。`q` は `A` では `P_0(q)` の数える子でなく、`N` では数える子になる）。`n = 2, 3` では `rb = sb`。`n = 4, 5` では 38 個すべてで `rb = (o, P_0(q))`。
  - 3 つの型のどれでも基は `o` の呼び出しである。`v` の呼び出しを基にする必要はない。
  - `rb` のすぐ上の枠での `hLeaf`: 1 つめの選択肢（`σ.o i ≤ ρ.o i`）はすべての例で成り立つ。cnt・upg では 3 つめもすべての例で成り立つ。基が `(o, q)` の bump（`n = 2, 3`）では 1 つめだけが成り立つ。
  - `(o, Rt)` での関係は、`n = 2 … 5` のすべての例で成り立つ。
- 偽の形（`probe_set.py`・`probe_walk.py` で見つけた。`lb-t2-bump`・`lb-t2-upg` の README は、これらの呼び出しでの上下の評価を `n = 2, 3` だけの測定から述べている）:
  - `v` の基 `(v, q)`（bump）・`(v, x − 1)`（upg）での `RS` は `n = 2` ですでに偽。古い値の最後の加数 `W` の引数が後続（bump は `W = ω^(P + 1)`、upg は `W = ω`）なので、`RO` の欄 `isSucc y = false` が破れる。最小の例: bump `(0,0,0)(1,1,1)(2,1,1)`（`v_A(1) = ω^2`、`v_N(1) = ω`）、upg `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`（`v_A(6) = ω`、`v_N(6) = 1`）。
  - bump の型の `(v, q)` と `(o, q)` での下界は `n ≥ 4` で偽。`(0,0,0)(1,1,1)(2,1,1)`、`n = 4`: `v_A(1) = ω^2`、`v_N(1) = ω`、`fsD(v_A(1), 2) = ω·2`。`o_A(1) = Ω_{ω^2}`、`o_N(1) = ψ_ω(Ω_{ω·4})`、`fsD(o_A(1), 2) = Ω_{ω·2} > o_N(1)`。`(o, 0) = (o, P_0(q))` では引き金が `Ω_{ω·4}` を取り出し、下界が成り立つ。
  - upg の型の `(v, x − 1)` と、`x − 1` から `q` までの間の `o` の呼び出しでの下界は `n ≥ 4` で偽。`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(2,1,0)(1,1,1)`、`n = 4`: `v_A(6) = ω → 1`、`o_A(6) = Ω_ω → Ω_1`、`o_A(4) = ψ_{ω^2}(Ω_ω) → ψ_{ω^2}(Ω_1)` で、古い値の `fsD(·, 2)` のほうが大きい。`(o, q) = (o, 0)` では下界が成り立つ。
  - `n = 2, 3` でこれらの下界が成り立つのは、`fsD(·, 0)`・`fsD(·, 1)` が小さいからにすぎない。`n ≥ 4` で測ること。
- 証明は `lb_engine_gen` の証明で、つないだ付値を `σ` に替えたもの。`oRhs_frame_gen`・`v_upgQ`・`v_bumpQ` はもともと任意の 2 つめの付値について述べてある。`σ` の bump の項は証明の中で計算する（前の bump の子の子が `X` より前にあることは `sib_before_lt` から）。
- `t = 0` では、つないだ付値 `glueQ` がすべての列で `σ` と一致した。エンジンを `σ` で直接述べれば、その回り道がなくなる。
