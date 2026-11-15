/-
**下界のエンジン（基の呼び出しつき）。2026-11-15。**

`lb_engine`（V3LBEngine）を一般化する。範囲は「X より前の列」と「基の呼び出し」（`Bo`: o、`Bv`: v）。
基の呼び出しでは、はさみうち `RO`・`RS` を仮定する。基でない範囲内の呼び出しでは、枠が `M` と同じ（`hEo`・`hEv`）で、
D の中の依存が範囲内にある（`hScO`・`hScU`・`hScB`）ことを仮定する。
t = 1 は X = x、基 = {(o, x)}。t = 0 は X = r、基 = g = P_0(r) のまわりの枠が変わる呼び出し。
-/
import Ytosk.V3LBEngine

namespace Ytosk.LB
open T Ytosk Ytosk.WfQrL1 Ytosk.WfQrL2 Ytosk.WfQrL3 Ytosk.WfQrL4 Ytosk.WfQrL10

/-- The relation carried by the engine with base calls. At a non-base `o` call, a zero argument stays zero. -/
def EngLBG (η : T) (ρ σ : Valn) (Bo : Nat → Prop) (b : Bool) (i : Nat) : Prop :=
  match b with
  | true => RO η (ρ.o i) (σ.o i) ∧
      (¬ Bo i → ∀ s, ρ.o i = psi s z z → ∃ s', σ.o i = psi s' z z)
  | false => RS η (ρ.v i) (σ.v i)

section
variable {M : Mat} {x : Nat} {ρ ρN σ : Valn} {rkM : Bool → Nat → Nat} {η : T}

/-- **The lower-bound engine with base calls.** The calls in scope are the columns before `X` and the base
calls `Bo` (`o`) and `Bv` (`v`), where the sandwich is given. A non-base call in scope must have the same frame
in `M` and for `σ` (`hEo`, `hEv`), and its dependency in `D` must be in scope (`hScO`, `hScU`, `hScB`). -/
theorem lb_engine_gen (hC : Cons M ρ) (hG : Good3 M ρ) (hx : x + 1 = M.length) (hRM : Rk M rkM)
    (hη : η ≠ z) (hxN : ρN.o x = σ.o x)
    {X : Nat} (hXx : X ≤ x) {Bo Bv : Nat → Prop}
    (hBo : ∀ i, Bo i → RO η (ρ.o i) (σ.o i))
    (hBv : ∀ i, Bv i → RS η (ρ.v i) (σ.v i))
    (hEo : ∀ i, i < X → ¬ Bo i → DepX M x true i → oRhs M (glueQ M x ρ ρN σ.o σ.v) i = σ.o i)
    (hEv : ∀ i, i < X → ¬ Bv i → DepX M x false i → vRhs M (glueQ M x ρ ρN σ.o σ.v) i = σ.v i)
    (hOS : ∀ i, i < X → ¬ Bo i → DepX M x true i → OShapeD M x i)
    (hVS : ∀ i, i < X → ¬ Bv i → DepX M x false i → VShape M x i)
    (hSo : ∀ c, c ≤ x → DepX M x true c → Single (σ.o c))
    (hSv : ∀ i, i < x → DepX M x false i → isOT (σ.v i) = true)
    (hScO : ∀ i c, i < X → ¬ Bo i → c ∈ children M i → col M c ≠ bump M i →
      ¬ (isUpg M c = true ∧ topped M c = true) → DepX M x true c → c < X ∨ Bo c)
    (hScU : ∀ i, i < X → ¬ Bv i → DepX M x false (i + 1) → i + 1 < X ∨ Bv (i + 1))
    (hScB : ∀ i j k, i < X → ¬ Bv i → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepX M x true k → k < X ∨ Bo k)
    (hLeaf : ∀ i L c R, i < X → ¬ Bo i → DepX M x true i → ¬ DepX M x false i →
      children M i = L ++ c :: R → Bo c →
      σ.o i ≤ ρ.o i ∨ (∀ s' y', σ.o c = psi s' y' z → ¬ Trig (ρ.v i) (preState M ρ i L) s' y') ∨
        (∀ s, ρ.o c ≠ psi s z z)) :
    ∀ n b i, rkM b i < n → DepX M x b i →
      (match b with | true => i < X ∨ Bo i | false => i < X ∨ Bv i) → EngLBG η ρ σ Bo b i := by
  intro n
  induction n with
  | zero => intro b i h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro b i hrk hd hsc
    cases b with
    | true =>
      show RO η (ρ.o i) (σ.o i) ∧ (¬ Bo i → ∀ s, ρ.o i = psi s z z → ∃ s', σ.o i = psi s' z z)
      by_cases hB : Bo i
      · exact ⟨hBo i hB, fun h => absurd hB h⟩
      have hiX : i < X := hsc.resolve_right hB
      have hi : i < x := by omega
      have hiM : i < M.length := by omega
      obtain ⟨hrv, hrc, hr1⟩ := hRM i hiM
      have hEo' := hEo i hiX hB hd
      rcases hOS i hiX hB hd with ⟨hv, hnc⟩ | ⟨hv, L, c, R, hch, hcb, hcu, hR, hLnd, hcd⟩
      · -- subscript only
        have hrs : RS η (ρ.v i) (σ.v i) := ih false i (by omega) hv (Or.inl hiX)
        have e1 : σ.o i = psi (σ.v i) z z := by
          rw [← hEo', oRhs_sub hnc, glueQ_v_dep hi hv, sf_ot (WfQrL10.isOT_om (hSv i hi hv))]
        have e2 : ρ.o i = psi (ρ.v i) z z := by
          rw [(hC i hiM).1, oRhs_sub hnc, sf_ot (WfQrL10.isOT_om (hG.ot_v i hiM))]
        refine ⟨?_, fun _ _ _ => ⟨_, e1⟩⟩
        rw [e1, e2]
        exact RO.sub hη hrs (WfQrL10.isOT_om (hG.ot_v i hiM)) (WfQrL10.isOT_om (hSv i hi hv))
      · -- the last counted child
        have hc : c ∈ children M i := by rw [hch]; simp
        have hcM := (mem_children hc).2
        have hic := (mem_children hc).1
        have hcx : c ≤ x := by omega
        obtain ⟨hro, hzero⟩ : EngLBG η ρ σ Bo true c :=
          ih true c (by have := hrc c hc hcb hcu; omega) hcd (hScO i c hiX hB hc hcb hcu hcd)
        have hcS := hSo c hcx hcd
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
          rw [← hEo']
          apply oRhs_frame_gen hiM hch hcb hcu hR (glueQ_v_lt hi hv) ?_ (glueQ_o_D hxN hcx hcd)
            (hG.ot_v i hiM) ?_ hcS hp'
          · intro d hd'
            by_cases hcd' : Counted M i d
            · have hdc : d < c := by
                have hsort := children_sorted M i
                rw [hch] at hsort
                exact (List.pairwise_append.mp hsort).2.2 d hd' c List.mem_cons_self
              rw [cnt_cnt _ hcd'.1 hcd'.2, cnt_cnt _ hcd'.1 hcd'.2]
              exact glueQ_o_lt (by omega) (hLnd d hd' hcd')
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
          rw [← e1]; exact (hSo i (by omega) hd).1
        have hub : spArg (ρ.v i) (preState M ρ i L) (σ.o c) ≤
            spArg (ρ.v i) (preState M ρ i L) (ρ.o c) := by
          by_cases hBc : Bo c
          · rcases hLeaf i L c R hiX hB hd hv hch hBc with h | h | h
            · rw [e1, e2] at h
              rcases psi_z_le_iff.mp h with h | ⟨_, h⟩
              · exact absurd h (lt_irrefl _)
              · exact h
            · exact hro.arg_ub_notrig h
            · exact hro.arg_ub (fun s hs => absurd hs (h s))
          · exact hro.arg_ub (hzero hBc)
        refine ⟨?_, ?_⟩
        · rw [e1, e2]
          exact RO.frame hη hpre hro hoti hoti' hub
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
      have hiX : i < X := hsc.resolve_right hB
      have hi : i < x := by omega
      have hiM : i < M.length := by omega
      obtain ⟨hrv, hrc, hr1⟩ := hRM i hiM
      have hEv' := hEv i hiX hB hd
      obtain ⟨h1, hpd, hcase⟩ := hVS i hiX hB hd
      rcases hcase with ⟨h2, hu, hk, hkd⟩ | ⟨h2, L, K, j, k, hch, hjb, hchj, hkd, hKnd, hLnd⟩
      · -- upgrade frame
        have hrs : RS η (ρ.v (i + 1)) (σ.v (i + 1)) :=
          ih false (i + 1) (by have := (hr1 h1).2.1 h2 (i + 1) hu; omega) hkd (hScU i hiX hB hkd)
        have hlast := hrs.last
        obtain ⟨hV, hV'⟩ := hlast.single
        have ek : (glueQ M x ρ ρ (fun _ => z) σ.v).v (i + 1) = σ.v (i + 1) := glueQ_v_dep hk hkd
        obtain ⟨B, Q, hB, hB', hQ⟩ := v_upgQ (σ := glueQ M x ρ ρ (fun _ => z) σ.v) hC hiM h1 h2 hu
          (vOpt_glueQ hi hpd) (vOpt_ot hG hiM) hV (by rw [ek]; exact hV') (by rw [ek]; exact hlast.le)
        rw [ek] at hB' hQ
        have e : σ.v i = sf (add (vOpt ρ (par M 1 i)) (last (σ.v (i + 1)))) := by
          rw [← hEv']
          unfold vRhs
          rw [if_neg h1, if_pos h2, hu, vOpt_glueQ hi hpd]
          simp only
          rw [glueQ_v_dep hk hkd]
        have e' : vRhs M (glueQ M x ρ ρ (fun _ => z) σ.v) i =
            sf (add (vOpt ρ (par M 1 i)) (last (σ.v (i + 1)))) := by
          unfold vRhs
          rw [if_neg h1, if_pos h2, hu, vOpt_glueQ hi hpd]
          simp only
          rw [ek]
        exact ⟨B, Q, _, _, hB, by rw [e, ← e', hB'], hQ, hlast⟩
      · -- bump frame
        have hj : j ∈ children M i := by rw [hch]; simp
        have hk : k ∈ children M j := by rw [hchj]; simp
        have hjM := (mem_children hj).2
        have hkM := (mem_children hk).2
        have hkx : k ≤ x := by omega
        obtain ⟨hro, -⟩ : EngLBG η ρ σ Bo true k :=
          ih true k (by have := (hr1 h1).2.2 h2 j hj hjb k hk; omega) hkd
            (hScB i j k hiX hB hj hjb hk hkd)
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
          exact RO.omega hη hP0 (RO.omega hη hK0 hro)
        obtain ⟨hW, hW'⟩ := hWW.single
        have eg := bumpW_glueQ (ρ := ρ) (ρN := ρN) (oq := σ.o) (vq := fun _ => z) hx hxN hch hjb hchj hkd
          hKnd hLnd
        obtain ⟨B, Q, hB, hB', hQ⟩ := v_bumpQ (σ := glueQ M x ρ ρN σ.o (fun _ => z)) hC hiM h1 h2
          (vOpt_glueQ hi hpd) (vOpt_ot hG hiM) hW (by rw [eg]; exact hW') (by rw [eg]; exact hWW.le)
        rw [eg] at hB' hQ
        have e : σ.v i = sf (add (vOpt ρ (par M 1 i)) (bumpWQ M ρ i L K (σ.o k))) := by
          rw [← hEv']
          unfold vRhs
          rw [if_neg h1, if_neg h2, vOpt_glueQ hi hpd]
          have e1 : omega (sumN (one :: (children M i).map (bumpTerm M (glueQ M x ρ ρN σ.o σ.v) i))) =
              bumpW M (glueQ M x ρ ρN σ.o σ.v) i := rfl
          rw [e1, bumpW_glueQ hx hxN hch hjb hchj hkd hKnd hLnd]
        have e' : vRhs M (glueQ M x ρ ρN σ.o (fun _ => z)) i =
            sf (add (vOpt ρ (par M 1 i)) (bumpWQ M ρ i L K (σ.o k))) := by
          unfold vRhs
          rw [if_neg h1, if_neg h2, vOpt_glueQ hi hpd]
          have e2 : omega (sumN (one :: (children M i).map
              (bumpTerm M (glueQ M x ρ ρN σ.o (fun _ => z)) i))) =
              bumpW M (glueQ M x ρ ρN σ.o (fun _ => z)) i := rfl
          rw [e2, eg]
        exact ⟨B, Q, _, _, hB, by rw [e, ← e', hB'], hQ, hWW⟩

end

end Ytosk.LB

#print axioms Ytosk.LB.lb_engine_gen
