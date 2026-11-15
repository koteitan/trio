/-
**下界のエンジン: 種の閉包 `DepS M S` の上で。2026-11-15。**

t = 2 の順序保存の側は、値が変わる呼び出しの集合を「種 `S` の依存の閉包」`DepS M S` で持ち、その形を
`OSh`・`OShW`・`VSh`（V3T2Top）と「`v` が `D` に入る列は数える子を持たない」で述べている
（`qr_shapes`・`sv_shapes`・`qn_shapes`・`qu_shapes`・`qnu_shapes`）。
ここでは、その形の仮定から `lb_engine_chain'`（V3ALbESet）の仮定を出す。

- `D = DepS M S`: 値が変わりうる呼び出し（`S` は順序保存の側の種。例: sv の型は `{o(r), v(x−1)}`、qn の型は `{v(q), o(P_0 q)}`）。
- `E = DepS M SE` の列が `bnd` より前の部分: はさみうちを運ぶ鎖。`SE` は基（例: `{o(r)}`）。`SE ⊆ D`。
- 鎖の基でない呼び出しは `S` の種でも弱い呼び出し `W` でもないこと（`hnSo`・`hnSv`）、`E` の中の依存が
  `bnd` より前にあること（`hScO`・`hScU`・`hScB`）を仮定する。

`E` の呼び出しは作り方から `E` の中に依存を 1 つ持つ（`depS_o_cases`・`depS_v_cases`）。`D` の形が
「`D` の中の依存はちょうど 1 つ」を言うので、その依存が `E` の依存と一致する。
-/
import Ytosk.V3ALbESet
import Ytosk.V3T2Top

namespace Ytosk.ALbE
open T Ytosk Ytosk.LB

/-- A closure whose seeds lie in another closure is contained in it. -/
theorem depS_trans {M : Mat} {S S' : Bool → Nat → Prop} (h : ∀ b i, S' b i → DepS M S b i) :
    ∀ {b i}, DepS M S' b i → DepS M S b i := by
  intro b i hd
  induction hd with
  | seed hs => exact h _ _ hs
  | ochild hc hcb hcu _ ih => exact DepS.ochild hc hcb hcu ih
  | ov _ ih => exact DepS.ov ih
  | vpar h1 hp _ ih => exact DepS.vpar h1 hp ih
  | vupg h1 h2 hu _ ih => exact DepS.vupg h1 h2 hu ih
  | vbump h1 h2 hj hjb hk _ ih => exact DepS.vbump h1 h2 hj hjb hk ih

/-- An `o` call of a closure is a seed, or has its `v` or a counted child in the closure. -/
theorem depS_o_cases {M : Mat} {S : Bool → Nat → Prop} {i : Nat} (h : DepS M S true i) :
    S true i ∨ DepS M S false i ∨ ∃ c, c ∈ children M i ∧ Counted M i c ∧ DepS M S true c := by
  cases h with
  | seed hs => exact Or.inl hs
  | ochild hc hcb hcu hd => exact Or.inr (Or.inr ⟨_, hc, ⟨hcb, hcu⟩, hd⟩)
  | ov hv => exact Or.inr (Or.inl hv)

/-- A `v` call of a closure is a seed, or has one of its three kinds of dependencies in the closure. -/
theorem depS_v_cases {M : Mat} {S : Bool → Nat → Prop} {i : Nat} (h : DepS M S false i) :
    S false i ∨ (entry M 1 i ≠ 0 ∧
      ((∃ m, par M 1 i = some m ∧ DepS M S false m) ∨
       (entry M 2 i = 0 ∧ ∃ k, upg M i = some k ∧ DepS M S false k) ∨
       (entry M 2 i ≠ 0 ∧ ∃ j k, j ∈ children M i ∧ col M j = bump M i ∧ k ∈ children M j ∧
          DepS M S true k))) := by
  cases h with
  | seed hs => exact Or.inl hs
  | vpar h1 hp hd => exact Or.inr ⟨h1, Or.inl ⟨_, hp, hd⟩⟩
  | vupg h1 h2 hu hd => exact Or.inr ⟨h1, Or.inr (Or.inl ⟨h2, _, hu, hd⟩)⟩
  | vbump h1 h2 hj hjb hk hd => exact Or.inr ⟨h1, Or.inr (Or.inr ⟨h2, _, _, hj, hjb, hk, hd⟩)⟩

/-- The calls of the closure of `SE` with a column below `bnd`. -/
def DSb (M : Mat) (SE : Bool → Nat → Prop) (bnd : Nat) : Bool → Nat → Prop :=
  fun b i => DepS M SE b i ∧ i < bnd

/-- **The `o` shape of the chain** from the `o` shape of `D = DepS M S` (the body of `OSh` / `OShW` at `i`). -/
theorem oShapeS_of_depS {M : Mat} {S SE : Bool → Nat → Prop} {bnd i : Nat}
    (hsub : ∀ b j, SE b j → DepS M S b j) (hi : i < bnd)
    (hE : DepS M SE true i) (hnS : ¬ SE true i)
    (hDv : DepS M S false i → CL M i = [])
    (hO : ¬ DepS M S false i → ∃ Lp c R, children M i = Lp ++ c :: R ∧ Counted M i c ∧
      DepS M S true c ∧ (∀ d ∈ R, ¬ Counted M i d) ∧ (∀ d ∈ Lp, Counted M i d → ¬ DepS M S true d))
    (hc : ∀ c ∈ children M i, DepS M SE true c → c < bnd) :
    OShapeS M (DepS M S) (DSb M SE bnd) i := by
  rcases depS_o_cases hE with hs | hv | ⟨c', hc', hcnt', hd'⟩
  · exact absurd hs hnS
  · have hnil := hDv (depS_trans hsub hv)
    exact Or.inl ⟨⟨hv, hi⟩, fun d hd => not_counted_iff (no_cnt_of_cl_nil hnil d hd)⟩
  · have hnv : ¬ DepS M S false i := fun hv => no_cnt_of_cl_nil (hDv hv) c' hc' hcnt'
    obtain ⟨Lp, c, R, hch, hcnt, -, hR, hL⟩ := hO hnv
    have hcc : c' = c := by
      have hc'' := hc'
      rw [hch] at hc''
      rcases List.mem_append.mp hc'' with h | h
      · exact absurd (depS_trans hsub hd') (hL c' h hcnt')
      · rcases List.mem_cons.mp h with h | h
        · exact h
        · exact absurd hcnt' (hR c' h)
    have hEc : DepS M SE true c := hcc ▸ hd'
    exact Or.inr ⟨hnv, Lp, c, R, hch, hcnt.1, hcnt.2, fun d hd => not_counted_iff (hR d hd), hL,
      ⟨hEc, hc c (by rw [hch]; simp) hEc⟩⟩

/-- **The `v` shape of the chain** from the `v` shape of `D = DepS M S` (the body of `VSh` at `i`). -/
theorem vShapeS_of_depS {M : Mat} {S SE : Bool → Nat → Prop} {bnd i : Nat}
    (hsub : ∀ b j, SE b j → DepS M S b j)
    (hE : DepS M SE false i) (hnS : ¬ SE false i)
    (hV : (∀ m, par M 1 i = some m → ¬ DepS M S false m) ∧
      (entry M 2 i ≠ 0 → ∃ Lb Kb j k, children M i = Lb ++ [j] ∧ col M j = bump M i ∧
        children M j = Kb ++ [k] ∧ (∀ d ∈ Kb, ¬ DepS M S true d) ∧
        (∀ d ∈ Lb, ∀ e ∈ children M d, ¬ DepS M S true e)))
    (hU : ∀ k, upg M i = some k → DepS M SE false k → k < bnd)
    (hB : ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, DepS M SE true k → k < bnd) :
    VShapeS M (DepS M S) (DSb M SE bnd) i := by
  rcases depS_v_cases hE with hs | ⟨h1, hcase⟩
  · exact absurd hs hnS
  refine ⟨h1, hV.1, ?_⟩
  rcases hcase with ⟨m, hm, hd⟩ | ⟨h2, k, hu, hd⟩ | ⟨h2, j', k', hj', hjb', hk', hd'⟩
  · exact absurd (depS_trans hsub hd) (hV.1 m hm)
  · exact Or.inl ⟨h2, k, hu, hd, hU k hu hd⟩
  · obtain ⟨Lb, Kb, j, k, hch, hjb, hchj, hK, hL⟩ := hV.2 h2
    have hjj : j' = j := by
      have hj'' := hj'
      rw [hch] at hj''
      rcases List.mem_append.mp hj'' with h | h
      · exact absurd (depS_trans hsub hd') (hL j' h k' hk')
      · exact List.mem_singleton.mp h
    have hk'' : k' ∈ children M j := hjj ▸ hk'
    have hkk : k' = k := by
      rw [hchj] at hk''
      rcases List.mem_append.mp hk'' with h | h
      · exact absurd (depS_trans hsub hd') (hK k' h)
      · exact List.mem_singleton.mp h
    have hEk : DepS M SE true k := hkk ▸ hd'
    exact Or.inr ⟨h2, Lb, Kb, j, k, hch, hjb, hchj,
      ⟨hEk, hB j (by rw [hch]; simp) hjb k (by rw [hchj]; simp) hEk⟩, hK,
      fun d hd _ e he => hL d hd e he⟩

/-- `OSh` is `OShW` without weak calls. -/
theorem oShW_of_oSh {M : Mat} {S : Bool → Nat → Prop} {bnd : Nat} (h : OSh M S bnd) :
    OShW M S (fun _ _ => False) bnd :=
  fun i hi hs _ hd hv => h i hi hs hd hv

section
variable {M : Mat} {ρ σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The engine on the closure of the base seeds `SE` inside `D = DepS M S`**, with the shapes of `D` in the
form of the order side (`OShW`, `VSh`, and "a column whose `v` is in `D` has no counted child"). The base
calls are the seeds `SE`. -/
theorem lb_engine_depS (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {S SE W : Bool → Nat → Prop} {bnd : Nat} (hbM : bnd ≤ M.length)
    (hsub : ∀ b j, SE b j → DepS M S b j)
    (hOffO : ∀ i, i < bnd → ¬ DepS M S true i → σ.o i = ρ.o i)
    (hOffV : ∀ i, i < bnd → ¬ DepS M S false i → σ.v i = ρ.v i)
    (hBo : ∀ i, SE true i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, SE false i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, i < bnd → DepS M SE true i → ¬ SE true i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, i < bnd → DepS M SE false i → ¬ SE false i → σ.v i = vRhs M σ i)
    (hDvNil : ∀ c, c < bnd → DepS M S false c → CL M c = [])
    (hOSh : OShW M S W bnd) (hVSh : VSh M S bnd)
    (hnSo : ∀ i, i < bnd → DepS M SE true i → ¬ SE true i → ¬ S true i ∧ ¬ W true i)
    (hnSv : ∀ i, i < bnd → DepS M SE false i → ¬ SE false i → ¬ S false i)
    (hScO : ∀ i c, i < bnd → c ∈ children M i → DepS M SE true c → c < bnd)
    (hScU : ∀ i k, i < bnd → upg M i = some k → DepS M SE false k → k < bnd)
    (hScB : ∀ i j k, i < bnd → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepS M SE true k → k < bnd)
    (hSo : ∀ i, i < bnd → DepS M SE true i → Single (σ.o i))
    (hSv : ∀ i, i < bnd → DepS M SE false i → isOT (σ.v i) = true)
    (hLeaf : ∀ i L c R, i < bnd → DepS M SE true i → ¬ SE true i → ¬ DepS M S false i →
      children M i = L ++ c :: R → SE true c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
    (∀ i, i < bnd → DepS M SE true i → RO η (ρ.o i) (σ.o i)) ∧
      (∀ i, i < bnd → DepS M SE false i → RS η (ρ.v i) (σ.v i)) := by
  have key := lb_engine_chain' (η := η) (D := DepS M S) (E := DSb M SE bnd) (Bo := SE true)
    (Bv := SE false) hC hG hRM hbM (fun _ _ h => h.2) hOffO hOffV hBo hBv
    (fun i hi hB => hEo i hi.2 hi.1 hB) (fun i hi hB => hEv i hi.2 hi.1 hB)
    (fun i hi hB => oShapeS_of_depS hsub hi.2 hi.1 hB (hDvNil i hi.2)
      (fun hnv => hOSh i hi.2 (hnSo i hi.2 hi.1 hB).1 (hnSo i hi.2 hi.1 hB).2 (depS_trans hsub hi.1) hnv)
      (fun c hc hd => hScO i c hi.2 hc hd))
    (fun i hi hB => vShapeS_of_depS hsub hi.1 hB
      (hVSh i hi.2 (hnSv i hi.2 hi.1 hB) (depS_trans hsub hi.1))
      (fun k hu hd => hScU i k hi.2 hu hd) (fun j hj hjb k hk hd => hScB i j k hi.2 hj hjb hk hd))
    (fun i hi => hSo i hi.2 hi.1) (fun i hi => hSv i hi.2 hi.1)
    (fun i L c R hi hB hv hch hBc => hLeaf i L c R hi.2 hi.1 hB hv hch hBc)
  exact ⟨fun i hi hd => key.1 i ⟨hd, hi⟩, fun i hi hd => key.2 i ⟨hd, hi⟩⟩

/-- **The lower bound at an `o` call of the closure of the base seeds.** -/
theorem lb_depS_fsD (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {S SE W : Bool → Nat → Prop} {bnd : Nat} (hbM : bnd ≤ M.length)
    (hsub : ∀ b j, SE b j → DepS M S b j)
    (hOffO : ∀ i, i < bnd → ¬ DepS M S true i → σ.o i = ρ.o i)
    (hOffV : ∀ i, i < bnd → ¬ DepS M S false i → σ.v i = ρ.v i)
    (hBo : ∀ i, SE true i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, SE false i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, i < bnd → DepS M SE true i → ¬ SE true i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, i < bnd → DepS M SE false i → ¬ SE false i → σ.v i = vRhs M σ i)
    (hDvNil : ∀ c, c < bnd → DepS M S false c → CL M c = [])
    (hOSh : OShW M S W bnd) (hVSh : VSh M S bnd)
    (hnSo : ∀ i, i < bnd → DepS M SE true i → ¬ SE true i → ¬ S true i ∧ ¬ W true i)
    (hnSv : ∀ i, i < bnd → DepS M SE false i → ¬ SE false i → ¬ S false i)
    (hScO : ∀ i c, i < bnd → c ∈ children M i → DepS M SE true c → c < bnd)
    (hScU : ∀ i k, i < bnd → upg M i = some k → DepS M SE false k → k < bnd)
    (hScB : ∀ i j k, i < bnd → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepS M SE true k → k < bnd)
    (hSo : ∀ i, i < bnd → DepS M SE true i → Single (σ.o i))
    (hSv : ∀ i, i < bnd → DepS M SE false i → isOT (σ.v i) = true)
    (hLeaf : ∀ i L c R, i < bnd → DepS M SE true i → ¬ SE true i → ¬ DepS M S false i →
      children M i = L ++ c :: R → SE true c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z))
    {i : Nat} (hi : i < bnd) (hd : DepS M SE true i) : fsD (ρ.o i) η ≤ σ.o i :=
  ro_lb ((lb_engine_depS hC hG hRM hbM hsub hOffO hOffV hBo hBv hEo hEv hDvNil hOSh hVSh hnSo hnSv
    hScO hScU hScB hSo hSv hLeaf).1 i hi hd)

end

end Ytosk.ALbE

#print axioms Ytosk.ALbE.lb_engine_depS
#print axioms Ytosk.ALbE.lb_depS_fsD
