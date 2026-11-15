/-
**下界のエンジン（任意の呼び出しの集合の上で）。2026-11-15。**

`lb_engine_gen`（V3LBEngineG）を `DepX`・`glueQ`・最後の列 `x` から切り離す。

- `M`: 古い行列、`ρ`: その値。`σ`: 新しい値（展開 `M[n]` の値。ここでは任意の付値）。
- `D b i`: 値が変わる呼び出し（`true` = o、`false` = v）。`D` の外で `σ = ρ`（`hOffO`・`hOffV`、列は `X` より前）。
- `E b i`: はさみうちを運ぶ呼び出し（鎖）。基 `Bo`・`Bv` では `RO`・`RS` を仮定する。基でない `E` の呼び出しでは、
  `σ` が `M` の等式を満たし（`hEo`・`hEv`）、`D` の中の依存はちょうど 1 つで、それは `E` に入る（`OShapeS`・`VShapeS`）。
- 結論: `E` のすべての呼び出しで `RO`・`RS`。

`D` と `E` を分ける理由（測定 agents/…/engine-on-call-set/probe_walk.py）: t = 2 では、値は変わるが下界が成り立たない
呼び出しがある（bump の型の `(v, q)`・`(o, q)`、upg の型の `(v, x−1)` から `q` の子まで。n ≥ 4 で下界が破れる）。
それらは `D` に入るが `E` には入らない。`E` は最後の根から基までの 1 本の鎖。
`E = D` とした形が `lb_engine_set`。
-/
import Ytosk.V3LBEngineG
import Ytosk.V3RootPath

namespace Ytosk.ALbE
open T Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.WfQrL2 Ytosk.WfQrL3 Ytosk.WfQrL4 Ytosk.WfQrL10

/-- The shape of a non-base `o` call of the chain `E`: its only dependency in `D` is its own `v` (and no child
is counted), or its last counted child (and no earlier counted child is in `D`). The dependency is in `E`. -/
def OShapeS (M : Mat) (D E : Bool → Nat → Prop) (i : Nat) : Prop :=
  (E false i ∧
    ∀ d ∈ children M i, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true)) ∨
  (¬ D false i ∧ ∃ L c R, children M i = L ++ c :: R ∧ col M c ≠ bump M i ∧
    ¬ (isUpg M c = true ∧ topped M c = true) ∧
    (∀ d ∈ R, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true)) ∧
    (∀ d ∈ L, Counted M i d → ¬ D true d) ∧ E true c)

/-- The shape of a non-base `v` call of the chain `E`: the row-1 parent is not in `D`, and the only dependency
in `D` is the target of the upgrade, or the last child of the last child, which is a bump child. The dependency
is in `E`. -/
def VShapeS (M : Mat) (D E : Bool → Nat → Prop) (i : Nat) : Prop :=
  entry M 1 i ≠ 0 ∧ (∀ m, par M 1 i = some m → ¬ D false m) ∧
    ((entry M 2 i = 0 ∧ ∃ k, upg M i = some k ∧ E false k) ∨
     (entry M 2 i ≠ 0 ∧ ∃ L K j k, children M i = L ++ [j] ∧ col M j = bump M i ∧
        children M j = K ++ [k] ∧ E true k ∧ (∀ d ∈ K, ¬ D true d) ∧
        (∀ d ∈ L, col M d = bump M i → ∀ e ∈ children M d, ¬ D true e)))

/-- The lower bound read off `RO`. -/
theorem ro_lb {η a a' : T} (h : RO η a a') : fsD a η ≤ a' := by
  obtain ⟨s, y, s', y', rfl, rfl, -, -, -, -, hl, -, -⟩ := h
  exact hl

section
variable {M : Mat} {ρ σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The lower-bound engine on a chain of calls.** `D` is the set of changed calls, `E` the chain that carries
the sandwich, `Bo` and `Bv` the base calls. -/
theorem lb_engine_chain (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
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
    ∀ n b i, rkM b i < n → E b i → EngLBG η ρ σ Bo b i := by
  intro n
  induction n with
  | zero => intro b i h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro b i hrk hd
    cases b with
    | true =>
      show RO η (ρ.o i) (σ.o i) ∧ (¬ Bo i → ∀ s, ρ.o i = psi s z z → ∃ s', σ.o i = psi s' z z)
      by_cases hB : Bo i
      · exact ⟨hBo i hB, fun h => absurd hB h⟩
      have hiX : i < X := hEX true i hd
      have hiM : i < M.length := by omega
      obtain ⟨hrv, hrc, hr1⟩ := hRM i hiM
      have hEo' := hEo i hd hB
      rcases hOS i hd hB with ⟨hv, hnc⟩ | ⟨hv, L, c, R, hch, hcb, hcu, hR, hLnd, hcd⟩
      · -- subscript only
        have hrs : RS η (ρ.v i) (σ.v i) := ih false i (by omega) hv
        have e1 : σ.o i = psi (σ.v i) z z := by
          rw [hEo', oRhs_sub hnc, sf_ot (WfQrL10.isOT_om (hSv i hv))]
        have e2 : ρ.o i = psi (ρ.v i) z z := by
          rw [(hC i hiM).1, oRhs_sub hnc, sf_ot (WfQrL10.isOT_om (hG.ot_v i hiM))]
        refine ⟨?_, fun _ _ _ => ⟨_, e1⟩⟩
        rw [e1, e2]
        exact RO.sub hrs (WfQrL10.isOT_om (hG.ot_v i hiM)) (WfQrL10.isOT_om (hSv i hv))
      · -- the last counted child
        have hc : c ∈ children M i := by rw [hch]; simp
        have hcM := (mem_children hc).2
        have hic := (mem_children hc).1
        have hcX : c < X := hEX true c hcd
        obtain ⟨hro, hzero⟩ : EngLBG η ρ σ Bo true c :=
          ih true c (by have := hrc c hc hcb hcu; omega) hcd
        have hcS := hSo c hcd
        have hle : σ.o c ≤ ρ.o c := hro.le
        have hsplit := cvals_split hch hcb hcu hR (single_ne_z (single_o hC hG hcM))
        have hdec := hG.dec i hiM
        rw [hsplit] at hdec
        have hp' : (nzs (L.map (cnt M ρ i)) ++ [σ.o c]).Pairwise (fun a b => b ≤ a) := by
          rw [List.pairwise_append] at hdec ⊢
          refine ⟨hdec.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb; subst hb
          exact le_trans hle (hdec.2.2 a ha _ (List.mem_singleton_self _))
        have e1 : σ.o i = psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (σ.o c)) z := by
          rw [hEo']
          apply oRhs_frame_gen hiM hch hcb hcu hR (hOffV i hiX hv) ?_ rfl
            (hG.ot_v i hiM) ?_ hcS hp'
          · intro d hd'
            by_cases hcd' : Counted M i d
            · have hdc : d < c := by
                have hsort := children_sorted M i
                rw [hch] at hsort
                exact (List.pairwise_append.mp hsort).2.2 d hd' c List.mem_cons_self
              rw [cnt_cnt _ hcd'.1 hcd'.2, cnt_cnt _ hcd'.1 hcd'.2]
              exact hOffO d (by omega) (hLnd d hd' hcd')
            · have : col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true) := by
                by_cases h1 : col M d = bump M i
                · exact Or.inl h1
                · right; by_contra h2; exact hcd' ⟨h1, h2⟩
              rw [cnt_unc _ this, cnt_unc _ this]
          · intro t ht
            exact cnt_single hC hG i t (by rw [hch, List.map_append]; exact List.mem_append_left _ ht)
        have e2 : ρ.o i = psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (ρ.o c)) z :=
          o_frame_eq hC hG hiM hch hcb hcu hR
        have hpre : isOT (preState M ρ i L) = true :=
          V3Main.preState_ot_of_good hG (fun d hdL => by
            have hdM : d ∈ children M i := by rw [hch]; simp [hdL]
            exact (mem_children hdM).2)
        have hoti : isOT (psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (ρ.o c)) z) = true := by
          rw [← e2]; exact hG.ot_o i hiM
        have hoti' : isOT (psi (ρ.v i) (spArg (ρ.v i) (preState M ρ i L) (σ.o c)) z) = true := by
          rw [← e1]; exact (hSo i hd).1
        have hub : spArg (ρ.v i) (preState M ρ i L) (σ.o c) ≤
            spArg (ρ.v i) (preState M ρ i L) (ρ.o c) := by
          by_cases hBc : Bo c
          · rcases hLeaf i L c R hd hB hv hch hBc with h | h | h
            · rw [e1, e2] at h
              rcases psi_z_le_iff.mp h with h | ⟨_, h⟩
              · exact absurd h (lt_irrefl _)
              · exact h
            · exact hro.arg_ub_notrig h
            · exact hro.arg_ub h
          · exact hro.arg_ub (hzero hBc)
        refine ⟨?_, ?_⟩
        · rw [e1, e2]
          exact RO.frame hpre hro hoti hoti' hub
        · intro _ s hsy
          exfalso
          rw [e2] at hsy
          obtain ⟨-, h2, -⟩ := T.psi.inj hsy
          obtain ⟨s0, y0, s0', y0', hs0, -, ha0, -⟩ := hro
          rw [hs0, WfQrL4.spArg_single] at h2
          rw [hs0] at ha0
          exact step_ne_z ha0 h2
    | false =>
      show RS η (ρ.v i) (σ.v i)
      by_cases hB : Bv i
      · exact hBv i hB
      have hiX : i < X := hEX false i hd
      have hiM : i < M.length := by omega
      obtain ⟨hrv, hrc, hr1⟩ := hRM i hiM
      have hEv' := hEv i hd hB
      obtain ⟨h1, hpd, hcase⟩ := hVS i hd hB
      have hA : vOpt σ (par M 1 i) = vOpt ρ (par M 1 i) := by
        cases hp : par M 1 i with
        | none => rfl
        | some m =>
          have hm : m < i := par_lt M 1 i m hp
          exact hOffV m (by omega) (hpd m hp)
      rcases hcase with ⟨h2, k, hu, hkd⟩ | ⟨h2, L, K, j, k, hch, hjb, hchj, hkd, hKnd, hLnd⟩
      · -- upgrade frame
        have hrs : RS η (ρ.v k) (σ.v k) :=
          ih false k (by have := (hr1 h1).2.1 h2 k hu; omega) hkd
        have hlast := hrs.last
        obtain ⟨hV, hV'⟩ := hlast.single
        obtain ⟨B, Q, hB', hB'', hQ⟩ := v_upgQ (σ := σ) hC hiM h1 h2 hu hA (vOpt_ot hG hiM) hV hV'
          hlast.le
        exact ⟨B, Q, _, _, hB', by rw [hEv', hB''], hQ, hlast⟩
      · -- bump frame
        have hj : j ∈ children M i := by rw [hch]; simp
        have hk : k ∈ children M j := by rw [hchj]; simp
        have hjM := (mem_children hj).2
        have hkM := (mem_children hk).2
        have hjk := (mem_children hk).1
        have hkX : k < X := hEX true k hkd
        obtain ⟨hro, -⟩ : EngLBG η ρ σ Bo true k :=
          ih true k (by have := (hr1 h1).2.2 h2 j hj hjb k hk; omega) hkd
        obtain ⟨hkS, hkS'⟩ := hro.single
        have hKot : ∀ d ∈ K, isOT (ρ.o d) = true := fun d hdK => by
          have hdM : d ∈ children M j := by rw [hchj]; simp [hdK]
          exact hG.ot_o d (mem_children hdM).2
        have hLot : ∀ d ∈ L, isOT (bumpTerm M ρ i d) = true := fun d _ => by
          unfold bumpTerm
          split
          · exact isOT_omega (isOT_sumN _ (fun t ht => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
              exact hG.ot_o e (mem_children he).2))
          · rfl
        have hK0 : isOT (sumN (K.map ρ.o)) = true := isOT_sumN _ (fun t ht => by
          obtain ⟨d, hd', rfl⟩ := List.mem_map.mp ht; exact hKot d hd')
        have hP0 : isOT (sumN (one :: L.map (bumpTerm M ρ i))) = true := isOT_sumN _ (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · rfl
          · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp ht; exact hLot d hd')
        have hWW : RO η (bumpW M ρ i) (bumpWQ M ρ i L K (σ.o k)) := by
          rw [bumpW_eq_bumpWQ hch hjb hchj, bumpWQ_eq hKot hkS.1 hLot, bumpWQ_eq hKot hkS'.1 hLot]
          exact RO.omega hP0 (RO.omega hK0 hro)
        obtain ⟨hW, hW'⟩ := hWW.single
        -- the bump term of `σ`
        have eg : bumpW M σ i = bumpWQ M ρ i L K (σ.o k) := by
          have hKe : ∀ d ∈ K, σ.o d = ρ.o d := by
            intro d hd'
            have hsort := children_sorted M j
            rw [hchj] at hsort
            have hdk : d < k := (List.pairwise_append.mp hsort).2.2 d hd' k (List.mem_singleton_self _)
            exact hOffO d (by omega) (hKnd d hd')
          have hLe : ∀ d ∈ L, bumpTerm M σ i d = bumpTerm M ρ i d := by
            intro d hd'
            unfold bumpTerm
            by_cases hdb : col M d = bump M i
            · rw [if_pos hdb, if_pos hdb]
              congr 2
              apply List.map_congr_left
              intro e he
              have hdj : d < j := by
                have hsort := children_sorted M i
                rw [hch] at hsort
                exact (List.pairwise_append.mp hsort).2.2 d hd' j (List.mem_singleton_self _)
              have hdi : d ∈ children M i := by rw [hch]; simp [hd']
              have hej : e < j := sib_before_lt (mem_children_iff.mp hj).2 hdi hdj he
              exact hOffO e (by omega) (hLnd d hd' hdb e he)
            · rw [if_neg hdb, if_neg hdb]
          unfold bumpW bumpWQ
          rw [hch, List.map_append, List.map_congr_left hLe, List.map_singleton]
          unfold bumpTerm
          rw [if_pos hjb, hchj, List.map_append, List.map_congr_left hKe, List.map_singleton]
        obtain ⟨B, Q, hB', hB'', hQ⟩ := v_bumpQ (σ := σ) hC hiM h1 h2 hA (vOpt_ot hG hiM) hW
          (by rw [eg]; exact hW') (by rw [eg]; exact hWW.le)
        rw [eg] at hB'' hQ
        exact ⟨B, Q, _, _, hB', by rw [hEv', hB''], hQ, hWW⟩

/-- **The engine on a chain, as a statement on the calls.** -/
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
    (∀ i, E true i → RO η (ρ.o i) (σ.o i)) ∧ (∀ i, E false i → RS η (ρ.v i) (σ.v i)) :=
  ⟨fun i h => (lb_engine_chain hC hG hRM hXM hEX hOffO hOffV hBo hBv hEo hEv hOS hVS hSo hSv hLeaf
      (rkM true i + 1) true i (Nat.lt_succ_self _) h).1,
   fun i h => lb_engine_chain hC hG hRM hXM hEX hOffO hOffV hBo hBv hEo hEv hOS hVS hSo hSv hLeaf
      (rkM false i + 1) false i (Nat.lt_succ_self _) h⟩

/-- **The lower bound at an `o` call of the chain.** -/
theorem lb_chain_fsD (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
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
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z))
    {i : Nat} (hi : E true i) : fsD (ρ.o i) η ≤ σ.o i :=
  ro_lb ((lb_engine_chain' hC hG hRM hXM hEX hOffO hOffV hBo hBv hEo hEv hOS hVS hSo hSv hLeaf).1 i hi)

/-- **The engine on a set of calls** (`E = D`): every changed call carries the sandwich. -/
theorem lb_engine_set (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    {D : Bool → Nat → Prop} {Bo Bv : Nat → Prop} {X : Nat} (hXM : X ≤ M.length)
    (hDX : ∀ b i, D b i → i < X)
    (hOffO : ∀ i, i < X → ¬ D true i → σ.o i = ρ.o i)
    (hOffV : ∀ i, i < X → ¬ D false i → σ.v i = ρ.v i)
    (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, D true i → ¬ Bo i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, D false i → ¬ Bv i → σ.v i = vRhs M σ i)
    (hOS : ∀ i, D true i → ¬ Bo i → OShapeS M D D i)
    (hVS : ∀ i, D false i → ¬ Bv i → VShapeS M D D i)
    (hSo : ∀ i, D true i → Single (σ.o i))
    (hSv : ∀ i, D false i → isOT (σ.v i) = true)
    (hLeaf : ∀ i L c R, D true i → ¬ Bo i → ¬ D false i → children M i = L ++ c :: R → Bo c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c = psi s z z → ∃ s', σ.o c = psi s' z z)) :
    ∀ b i, D b i → EngLBG η ρ σ Bo b i :=
  fun b i h => lb_engine_chain hC hG hRM hXM hDX hOffO hOffV hBo hBv hEo hEv hOS hVS hSo hSv hLeaf
    (rkM b i + 1) b i (Nat.lt_succ_self _) h

end

end Ytosk.ALbE

#print axioms Ytosk.ALbE.lb_engine_chain
#print axioms Ytosk.ALbE.lb_engine_chain'
#print axioms Ytosk.ALbE.lb_chain_fsD
#print axioms Ytosk.ALbE.lb_engine_set
