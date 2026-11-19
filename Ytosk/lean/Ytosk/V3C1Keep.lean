import Ytosk.V3C1LitChain

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

theorem bump_link_v {N : Mat} {τ : Valn} (hC : Cons N τ) (hG : Good3 N τ)
    {a b c : Nat} (ha1 : entry N 1 a ≠ 0) (ha2 : entry N 2 a ≠ 0)
    (hb : b ∈ children N a) (hbb : col N b = bump N a) (hbl : ∀ d ∈ children N a, d ≤ b)
    (hc : c ∈ children N b) (hcl : ∀ d ∈ children N b, d ≤ c)
    {u g : T} (hg : g ∈ comps u (τ.o c)) : g ∈ comps u (τ.v a) := by
  have haN : a < N.length := by
    have := (mem_children hb).1
    have := (mem_children hb).2
    omega
  have hcN : c < N.length := (mem_children hc).2
  obtain ⟨preB, hpreB⟩ := c1_last_list (children_sorted N a) hb hbl
  obtain ⟨preC, hpreC⟩ := c1_last_list (children_sorted N b) hc hcl
  let G0 := sumN ((children N b).map τ.o)
  let Y := sumN (one :: (children N a).map (bumpTerm N τ a))
  have hGo : isOT G0 = true := isOT_sumN _ (by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o d (mem_children hd).2)
  have hYlist : ∀ t ∈ one :: (children N a).map (bumpTerm N τ a), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG a d
  have hYo : isOT Y = true := isOT_sumN _ hYlist
  have hGcomp : g ∈ comps u (omega G0) := by
    dsimp [G0]
    rw [hpreC, List.map_append]
    simp only [List.map_cons, List.map_nil]
    apply c1_comps_snoc_omega
    · intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      have hdN : d ∈ children N b := by rw [hpreC]; simp [hd]
      exact hG.ot_o d (mem_children hdN).2
    · exact single_o hC hG hcN
    · exact hg
  have hbt : bumpTerm N τ a b = omega G0 := by
    unfold bumpTerm
    rw [if_pos hbb]
  have hYsplit : one :: (children N a).map (bumpTerm N τ a) =
      (one :: preB.map (bumpTerm N τ a)) ++ [omega G0] := by
    rw [hpreB, List.map_append]
    simp only [List.map_cons, List.map_nil, hbt]
    rfl
  have hYcomp : g ∈ comps u (omega Y) := by
    dsimp [Y]
    rw [hYsplit]
    apply c1_comps_snoc_omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact isOT_one
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
        exact isOT_bumpTerm hG a d
    · exact ⟨isOT_omega hGo, omega_single _⟩
    · exact hGcomp
  have hP : isOT (vOpt τ (par N 1 a)) = true := by
    cases hp : par N 1 a with
    | none => rfl
    | some p => exact hG.ot_v p (Nat.lt_trans (par_lt N 1 a p hp) haN)
  have hva : τ.v a = add (vOpt τ (par N 1 a)) (omega Y) := by
    rw [(hC a haN).2]
    unfold vRhs
    rw [if_neg ha1, if_neg ha2]
    exact sf_ot (isOT_add hP (isOT_omega hYo))
  rw [hva]
  exact c1_comps_add_right u hYcomp _

def C1UntopPath (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
      Anc0 (M.take (r + L)) c0 (q - 1) ∧
      ∀ p a, Anc0 (M.take (r + L)) c0 p → a ∈ children (M.take (r + L)) p →
        Anc0 (M.take (r + L)) a (q - 1) → col (M.take (r + L)) a ≠ bump (M.take (r + L)) p →
        Counted (M.take (r + L)) p a

def C1Keep (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] → topped (M.take (r + L)) c0 = false →
    ∀ p a, Anc0 (M.take (r + L)) c0 p → a ∈ children (M.take (r + L)) p →
      Anc0 (M.take (r + L)) a (q - 1) → col (M.take (r + L)) a ≠ bump (M.take (r + L)) p →
      (a = q - 1 ∨ ∃ b ∈ children (M.take (r + L)) a,
        (∀ d ∈ children (M.take (r + L)) a, d ≤ b) ∧ col (M.take (r + L)) b = bump (M.take (r + L)) a) →
      τ.o a ∈ summands (argT (M.take (r + L)) τ p)

theorem c1LitU_of_keep {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hP : C1UntopPath M) (hK : C1Keep M) : C1LitU M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop u _hlev hu g hg
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hkx : q - 1 < r + L := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hkT : q - 1 < (M.take (r + L)).length := by rw [hTlen]; exact hkx
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := cl_mem_children hcCL
  obtain ⟨hEnd, hCountPath⟩ := hP r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  obtain ⟨hpq, hnqT, _⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqT : q ∈ children (M.take (r + L)) r := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨mem_children_iff.mpr ⟨by omega, hpq⟩, by simpa using hqx⟩
  have hcq : c0 ≠ q := by
    intro he
    subst c0
    exact hnqT (by simpa [CL] using (List.mem_filter.mp hcCL).2)
  have he0 : EndAt (M.take (r + L)) c0 (q - 1) := by
    refine ⟨hEnd.le, fun t hct htk => anc_between hEnd t hct htk, ?_⟩
    rw [show q - 1 + 1 = q by have := (mem_children hqT).1; omega]
    exact not_anc_sib hcT hqT hcq
  have hup := c1_upg_pred hM hS I hlen hr hq hqr hncl
  have hux : ∀ d, upg M (r + L - 1) = some d → d = r + L := by
    intro d hd
    rw [hun] at hd
    cases hd
  have hvk : τ.v (q - 1) = qnS M ρ r L q := by
    rw [v_upg_takeG I hlen hτ hG hux hup hqx]
    exact c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ
  have hk2 : entry (M.take (r + L)) 2 (q - 1) ≠ 1 := by
    rw [entry_take M 2 hkx]
    exact (upg_e12 hup).2

  change g ∈ comps u (add (ρ.v r)
    (omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))))) at hg
  rcases comps_add _ _ _ _ hg with hgV | hgW
  · exact Or.inl hgV
  right
  have hgvk : g ∈ comps u (τ.v (q - 1)) := by
    rw [hvk]
    exact c1_comps_add_right u hgW (ρ.v r)
  let TailBump : Nat → Prop := fun a => ∃ b ∈ children (M.take (r + L)) a,
    (∀ d ∈ children (M.take (r + L)) a, d ≤ b) ∧ col (M.take (r + L)) b = bump (M.take (r + L)) a
  have key : ∀ n a, q - 1 - a = n → Anc0 (M.take (r + L)) c0 a →
      Anc0 (M.take (r + L)) a (q - 1) →
      g ∈ comps u (argT (M.take (r + L)) τ a) ∨
        (g ∈ comps u (τ.v a) ∧ (a = q - 1 ∨ TailBump a)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hna hca hak
      by_cases heq : a = q - 1
      · exact Or.inr ⟨by rwa [heq], Or.inl heq⟩
      have haT : a < (M.take (r + L)).length := Nat.lt_of_le_of_lt hak.le hkT
      have haEnd : EndAt (M.take (r + L)) a (q - 1) := by
        refine ⟨hak.le, fun t hat htk => anc_between hak t hat htk, ?_⟩
        intro h
        exact he0.2.2 (hca.trans h)
      obtain ⟨b, hb, hbk, hbl⟩ := c1_last_on_path haEnd heq hkT
      have hab : a < b := (mem_children hb).1
      have hcb : Anc0 (M.take (r + L)) c0 b := hca.trans (anc0_of_child hb)
      by_cases hbb : col (M.take (r + L)) b = bump (M.take (r + L)) a
      · have hbne : b ≠ q - 1 := by
          intro hbq
          have he2b := congrArg (fun t : Nat × Nat × Nat => t.2.2) hbb
          change entry (M.take (r + L)) 2 b = 1 at he2b
          rw [hbq] at he2b
          exact hk2 he2b
        have hbEnd : EndAt (M.take (r + L)) b (q - 1) := by
          refine ⟨hbk.le, fun t hbt htk => anc_between hbk t hbt htk, ?_⟩
          intro h
          exact he0.2.2 (hcb.trans h)
        obtain ⟨c, hc, hck, hcl⟩ := c1_last_on_path hbEnd hbne hkT
        have hbc : b < c := (mem_children hc).1
        have hcc : Anc0 (M.take (r + L)) c0 c := hcb.trans (anc0_of_child hc)
        have hgc := ih (q - 1 - c) (by have := hck.le; omega) c rfl hcc hck
        have hcT : c < (M.take (r + L)).length := (mem_children hc).2
        have hcu := c1_path_v_bound hM hS I Ctx hlen hr hq hqr hncl hτ hCL hcc hck hu
        have hgoc : g ∈ comps u (τ.o c) := by
          rw [o_cl_eq hτ hG hcT]
          rcases hgc with harg | ⟨hval, _⟩
          · exact comps_psi_mem_of hcu (Or.inr (Or.inl harg))
          · exact comps_psi_mem_of hcu (Or.inr (Or.inr (Or.inl hval)))
        have hax : a < r + L := by rw [hTlen] at haT; exact haT
        have hbx : b < r + L := by have := hbk.le; omega
        have hbM : b ∈ children M a := by
          rw [children_take] at hb
          exact (List.mem_filter.mp hb).1
        have hbbM : col M b = bump M a := by
          rwa [col_take M hbx, bump_take M hax] at hbb
        have he2a : entry M 2 a = 1 := I.be a b hbM hbbM
        have ha2 : entry (M.take (r + L)) 2 a ≠ 0 := by
          rw [entry_take M 2 hax, he2a]
          decide
        have ha1 : entry (M.take (r + L)) 1 a ≠ 0 := by
          rw [entry_take M 1 hax]
          intro h0
          have := I.r12 a h0
          omega
        exact Or.inr ⟨bump_link_v hτ hG ha1 ha2 hb hbb hbl hc hcl hgoc,
          Or.inr ⟨b, hb, hbl, hbb⟩⟩
      · have hgb := ih (q - 1 - b) (by have := hbk.le; omega) b rfl hcb hbk
        have hbu := c1_path_v_bound hM hS I Ctx hlen hr hq hqr hncl hτ hCL hcb hbk hu
        have hbT : b < (M.take (r + L)).length := (mem_children hb).2
        have hcount := hCountPath a b hca hb hbk hbb
        have hbCL : b ∈ CL (M.take (r + L)) a := List.mem_filter.mpr ⟨hb, by simpa using hcount⟩
        obtain ⟨pre, hpre⟩ := c1_last_list ((children_sorted (M.take (r + L)) a).filter _)
          hbCL (fun d hd => hbl d (cl_mem_children hd))
        change CL (M.take (r + L)) a = pre ++ [b] at hpre
        left
        rcases hgb with harg | ⟨hval, hshape⟩
        · rw [c1_arg_last_step hτ hG hpre]
          exact comps_step_of_arg (by have hot := hG.ot_o b hbT; rw [o_cl_eq hτ hG hbT] at hot; exact hot) hbu harg
        · have hmem := hK r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hCL htop a b hca hb hbk hbb hshape
          apply comps_of_mem_summands hmem
          rw [o_cl_eq hτ hG hbT]
          exact comps_psi_mem_of hbu (Or.inr (Or.inr (Or.inl hval)))
  have hc0T : c0 < (M.take (r + L)).length := (mem_children hcT).2
  have hleaf : children (M.take (r + L)) (q - 1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact end_no_child he0 (by have := hEnd.le; omega) (by rw [hTlen]; exact hqx)
  have hc0ne : c0 ≠ q - 1 := by
    intro he
    rw [he] at htop
    simp [topped, hleaf] at htop
  have hNoBump : ¬ TailBump c0 := by
    rintro ⟨b, hb, hbl, hbb⟩
    obtain ⟨pre, hpre⟩ := c1_last_list (children_sorted (M.take (r + L)) c0) hb hbl
    have hget : (children (M.take (r + L)) c0).getLast? = some b := by
      rw [hpre, List.getLast?_append]
      simp
    unfold topped at htop
    rw [hget] at htop
    simp [hbb] at htop
  have harg0 : g ∈ comps u (argT (M.take (r + L)) τ c0) := by
    rcases key (q - 1 - c0) c0 rfl (Anc0.refl _) hEnd with harg | ⟨_, hshape⟩
    · exact harg
    · exact False.elim (hshape.elim hc0ne hNoBump)
  change g ∈ comps u (argT (M.take (r + L)) τ r)
  rw [c1_arg_last_step hτ hG hCL]
  have hcu := c1_path_v_bound hM hS I Ctx hlen hr hq hqr hncl hτ hCL (Anc0.refl c0) hEnd hu
  exact comps_step_of_arg (by have hot := hG.ot_o c0 hc0T; rw [o_cl_eq hτ hG hc0T] at hot; exact hot) hcu harg0

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF
section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R22Q M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hK : T2AtV3 (fun M _ => ACpF.C1Keep M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hP hK hLev hLast2 hCopy hKG3

theorem translation_order_res44
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res43 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun M ρ rk C hz h2 => c1LitU_of_keep C.std C.ne (coreW C.S C.I) C
      (hP M ρ rk C hz h2) (hK M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res54
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res53 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun M ρ rk C hz h2 => c1LitU_of_keep C.std C.ne (coreW C.S C.I) C
      (hP M ρ rk C hz h2) (hK M ρ rk C hz h2))
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.bump_link_v
#print axioms Ytosk.ACpF.c1LitU_of_keep
#print axioms Ytosk.V3Main.SeedPF.translation_order_res44
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res54
