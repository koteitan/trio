import Ytosk.V3TopNoVF
import Ytosk.V3AQSC2Chain
import Ytosk.V3ACpFChain

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G V3Main V3Main.SeedPF

/-- The root contributes only its normalization-step condition. -/
def C2ChainSidesR (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ pre c0, CL M r = pre ++ [c0] →
      ChainSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) c0 (q - 1) ∧
      RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
        (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)

theorem rootSide_of_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q k : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ pre, CL M r = pre ++ [q])
    (hu : upg M (r + L - 1) = some k) {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {pre : List Nat} {c0 : Nat} (hCL : CL M r = pre ++ [c0])
    (hstep : RootStepSide (qnS M ρ r L q) (ρ.v q) (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o)))
      (ρ.v c0) (argT M ρ c0) (σ.v c0) (argT (G2 M r L n) σ c0)) :
    RootSide M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) r pre c0 := by
  have hKids := ACpF.chain_hK AQS.hK6_holds M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  obtain ⟨hCLN, _, hKids⟩ := hKids n hn σ hCN hGN
  have hcN : c0 ∈ CL (G2 M r L n) r := by rw [hCLN, hCL]; simp
  have hrN : r < (G2 M r L n).length := by
    have hc := mem_children (cl_mem_children hcN)
    omega
  have hp := (cl_vals hCN hGN hrN).2
  rw [hCLN, List.map_append] at hp
  refine ⟨?_, (List.pairwise_append.mp hp).1, hstep⟩
  apply List.map_congr_left
  intro d hd
  exact ((hKids pre c0 hCL).1 d hd).symm

theorem hC2Side_of_R
    (hR : T2AtV3 (fun M ρ => C2At C2ChainSidesR M ρ)) : T2AtV3 (fun M ρ => C2At C2ChainSides M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN pre c0 hCL
  obtain ⟨hchain, hstep⟩ := hR M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN pre c0 hCL
  exact ⟨hchain, rootSide_of_step C hz h2 hlen hr hq hqr hncl hu hn hCN hGN hCL hstep⟩

end Ytosk.AC2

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
    (hC2Path : T2AtV3 (fun M ρ => AC2.C2At (fun M _ r L q => AC2.C2ChainShape M r L q) M ρ))
    (hC2SideR : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainSidesR M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hP : T2AtV3 (fun M _ => ACpF.C1UntopPath M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2Path hC2SideR hInL hP hLev hLast2 hCopy hKG3

theorem translation_order_res50
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res49 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hC2Path (AC2.hC2Side_of_R hC2SideR) hInL hP
    hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res60
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res59 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
    hC2Path (AC2.hC2Side_of_R hC2SideR) hInL hP
    hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.rootSide_of_step
#print axioms Ytosk.AC2.hC2Side_of_R
#print axioms Ytosk.V3Main.SeedPF.translation_order_res50
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res60
