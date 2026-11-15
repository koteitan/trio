[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# engine-on-call-set

`DepX`・`glueQ` に縛られない、任意の呼び出しの集合についてのエンジン

状態: 🚨 未証明

## 補題

`D` を呼び出しの集合（呼び出しは `(o, i)` か `(v, i)`）、`Bo`・`Bv ⊆ D` を基の呼び出しとし、付値 `σ` が次を満たすとする:

- `D` の外のすべての呼び出しで、`σ` は `ρ` と等しい
- `D` の基でないすべての呼び出しで、`σ` は `M` の定義の等式を満たす
- `D` の基でない呼び出しは、`D` の中の依存がちょうど 1 つ
- 基の呼び出しで関係（`o` には `RO`、`v` には `RS`）が成り立つ

このとき、`D` のすべての呼び出しで関係が成り立つ。

Lean: not stated yet; template: `lb_engine_gen` (`V3LBEngineG.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- Interface: 予定している Lean の主張（予定のファイル `Ytosk/lean/Ytosk/V3ALbESet.lean`、名前空間 `Ytosk.ALbE`。2026-11-15 22:20 の状態で、Lean での確認も測定もまだ）。`M` は古い行列 `A`、`ρ` はその付値、`σ` は `N = A[n]` の付値（任意の付値でよい）、`D : Bool → Nat → Prop` は値が変わる呼び出しの集合（`true` = `o`、`false` = `v`）、`Bo`・`Bv : Nat → Prop` は基の呼び出し、`X` は `D` の列の上界（`t = 2` では `X = x`）。

  ```
  theorem lb_engine_set (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
      (hXM : X ≤ M.length) (hDX : ∀ b i, D b i → i < X)
      (hOffO : ∀ i, i < X → ¬ D true i → σ.o i = ρ.o i)
      (hOffV : ∀ i, i < X → ¬ D false i → σ.v i = ρ.v i)
      (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
      (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
      (hEo : ∀ i, D true i → ¬ Bo i → σ.o i = oRhs M σ i)
      (hEv : ∀ i, D false i → ¬ Bv i → σ.v i = vRhs M σ i)
      (hOS : ∀ i, D true i → ¬ Bo i → OShapeS M D i)
      (hVS : ∀ i, D false i → ¬ Bv i → VShapeS M D i)
      (hSo : ∀ i, D true i → Single (σ.o i))
      (hSv : ∀ i, D false i → isOT (σ.v i) = true)
      (hLeaf : ∀ i L c R, D true i → ¬ Bo i → ¬ D false i → children M i = L ++ c :: R → Bo c →
        σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
          (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
      ∀ b i, D b i → EngLBG η ρ σ Bo b i
  ```

  - `EngLBG η ρ σ Bo true i` は `RO η (ρ.o i) (σ.o i)` と「`i` が基でなければ、0 の引数は 0 のまま」。`EngLBG η ρ σ Bo false i` は `RS η (ρ.v i) (σ.v i)`（`V3LBEngineG.lean`）。
  - `OShapeS M D i`（`OShapeD` の `DepX M x` を `D` に替えたもの）: `D false i` で `i` の子がすべて数えない子であるか、`¬ D false i` で `children M i = L ++ c :: R`、`c` は数える子、`D true c`、`R` の子はすべて数えない子、`L` の数える子は `D` に入らない。
  - `VShapeS M D i`（`VShape` の `D` 版）: `entry M 1 i ≠ 0`、`i` の行 1 の親は `D` に入らない、かつ、`entry M 2 i = 0` で `upg M i = some k`・`D false k`（`k` は `i + 1` に限らない）であるか、`entry M 2 i ≠ 0` で `children M i = L ++ [j]`、`col M j = bump M i`、`children M j = K ++ [k]`、`D true k`、`K` の `d` は `D` に入らない、`L` の bump の子 `d` の子は `D` に入らない。
  - 型ごとの補題が渡すもの: 集合 `D`（列が `x` より前で値が変わる呼び出しの全部。`hOffO`・`hOffV` は「`x` より前でほかに変わるものがない」）、基での `RO`・`RS`（上界と下界の両方。下界は狭義か `η ≠ 0`）、基でない呼び出しで「`σ` が `A` の等式を満たす」こと（`Cons N σ` と 2 つの右辺の一致から）、2 つの形、`o` の基を `D` の子に持つ `o` の枠での `hLeaf`（親の上界・新しい側に引き金がない・基の 0 の引数が 0 のまま、のどれか）。
  - `DepX`・`glueQ`・最後の列 `x` は現れない。基は `o` の呼び出しでも `v` の呼び出しでもよく、いくつあってもよい。
- 理由: `t = 2` では依存の集合が `DepX` でない（親のポイントを見る）。
- `t = 0` では、つないだ付値 `glueQ` がすべての列で `σ` と一致した。エンジンを `σ` で直接述べれば、その回り道がなくなる。
- `lb_engine_gen` の証明は順位の帰納法で、枠の 1 歩は項の補題と形の仮定だけを使う。だからそのまま移ると見込んでいる。確かめてはいない。
