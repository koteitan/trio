import Ytosk.V3TopC1
import Ytosk.V3ACpFFDLow

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

def FDRootWLow (V V' a B s : T) : Prop :=
  ∀ u, u < V → ∀ g, (g ∈ comps u B ∨ g ∈ comps u s) → ¬ g ≤ app B (psi s z z) →
    (∃ d ∈ comps u a, g ≤ d ∧ (d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e)) ∨
    ∀ e ∈ comps u V, e ∉ comps u V' → g ≤ e →
      (e ≤ psi (shf V V' a) z z ∨ ∃ e' ∈ comps u (shf V V' a), e ≤ e')

def FDInWLow (V V' a : T) (Lv : List T) (cv : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s → lt (spArg a z (sumN Lv)) y = true →
    lt (psi a z z) (psi s y z) = true →
    (∀ u, u < V → ∀ q, AbsBase V V' u (desc V (size a) a) q → ∀ g ∈ comps u q,
      g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps u (shf V V' a), g ≤ d) ∧
    FDRootWLow V V' a (spArg a z (sumN Lv)) s

theorem fdInW_of_low {V V' a : T} {Lv : List T} {cv : T}
    (hV : isOT V = true) (hV' : isOT V' = true) (hVV : V < V')
    (ha : isOT a = true) (h : FDInWLow V V' a Lv cv) : FDInW V V' a Lv cv := by
  intro s y hcv hVs h1 h2
  obtain ⟨hAbs, hLow⟩ := h s y hcv hVs h1 h2
  have hVD : VDomF V V' a := by
    intro u _ g hg
    by_cases hVu : V ≤ u
    · exact vDomF_ge hV hV' hVV ha hVu g hg
    · have huV : u < V := lt_of_not_ge hVu
      rcases vdf_desc hV hV' hVV (le_of_lt (lt_trans huV hVV)) (size a) a (le_refl _) ha g hg with
          hDom | ⟨q, hq, hgq⟩
      · exact hDom
      · exact hAbs u huV q hq g hgq
  refine ⟨hVD, ?_⟩
  intro u huV g hg hlarge
  rcases (le_iff _ _).mp huV with hlt | heq
  · rcases hLow u hlt g hg hlarge with hParent | hRoot
    · exact Or.inl hParent
    · right
      intro e he hge
      by_cases he' : e ∈ comps u V'
      · have hVf : V' ≤ shf V V' a := by
          have h := add_le_add_left V' (z_le (sh V V' (sub a V)))
          simpa only [add_z_right, shf] using h
        exact hVD u (not_lt.mpr (le_trans (le_of_lt hlt) (le_trans (le_of_lt hVV) hVf))) e he'
      · exact hRoot e he he' hge
  · right
    intro e he hge
    rw [heq, comps_nil_of_le hV (le_refl _)] at he
    simp at he

theorem t2CopyK_FDInW_of_low {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : T2CopyK FDInWLow M) : T2CopyK FDInW M := by
  have I := coreW C.S C.I
  have hCR := t2CopyResV3 C.std C.ne I hz h2
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
  change Cons (G2 M r L n) σ at hCN
  change Cons (G2 M r L (n - 1)) ρP at hCP
  change Good3 (G2 M r L (n - 1)) ρP at hGP
  change i < (G2 M r L (n - 1)).length at hi
  obtain ⟨_, _, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  exact fdInW_of_low (hGP.ot_v r hrP) hV' hVV (hGP.ot_v i hi)
    (h r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL)

theorem hInW_of_low (h : T2AtV3 (fun M _ => T2CopyK FDInWLow M)) :
    T2AtV3 (fun M _ => T2CopyK FDInW M) :=
  fun M ρ rk C hz h2 => t2CopyK_FDInW_of_low C hz h2 (h M ρ rk C hz h2)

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
    (hNK : T2AtV3 (fun M _ => ACpF.C1TopNoKid M))
    (hLU : T2AtV3 (fun M ρ => ACpF.C1LitU M ρ))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hNK hLU hLev hLast2 hCopy hKG3


theorem translation_order_res40
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res39 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 (hInW_of_low hInL)
    hNK hLU hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res50
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res49 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 (hInW_of_low hInL)
    hNK hLU hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.fdInW_of_low
#print axioms Ytosk.ACpF.hInW_of_low
#print axioms Ytosk.V3Main.SeedPF.translation_order_res40
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res50
