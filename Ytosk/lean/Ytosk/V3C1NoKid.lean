import Ytosk.V3TopC1U

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- All children of a topped prefix column are bump children, hence uncounted. -/
theorem cl_nil_of_topped {M : Mat} (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M)
    (hZ1 : Z1C M) (hBE : BumpE2 M)
    {k c0 : Nat} (hk : k ≤ M.length) (hc0 : c0 < k)
    (htop : topped (M.take k) c0 = true) : CL (M.take k) c0 = [] := by
  have hTlen : (M.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  have hall : ∀ d ∈ children (M.take k) c0, col (M.take k) d = bump (M.take k) c0 := by
    intro d hdT
    unfold topped at htop
    cases hl : (children (M.take k) c0).getLast? with
    | none =>
      have hnil := List.getLast?_eq_none_iff.mp hl
      rw [hnil] at hdT
      simp at hdT
    | some c =>
      rw [hl] at htop
      have hcT : c ∈ children (M.take k) c0 := List.mem_of_getLast? hl
      have hck : c < k := by have := (mem_children hcT).2; rwa [hTlen] at this
      have hdk : d < k := by have := (mem_children hdT).2; rwa [hTlen] at this
      have hcM : c ∈ children M c0 := by
        rw [children_take] at hcT
        exact (List.mem_filter.mp hcT).1
      have hdM : d ∈ children M c0 := by
        rw [children_take] at hdT
        exact (List.mem_filter.mp hdT).1
      have hcolc : col M c = bump M c0 := by
        have h : col (M.take k) c = bump (M.take k) c0 := by simpa using htop
        rwa [col_take M hck, bump_take M hc0] at h
      have hdc : d ≤ c := by
        obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hl
        have hs := children_sorted (M.take k) c0
        rw [hpre] at hs hdT
        rcases List.mem_append.mp hdT with hd | hd
        · exact le_of_lt ((List.pairwise_append.mp hs).2.2 d hd c (by simp))
        · simp only [List.mem_singleton] at hd
          omega
      have he2 : entry M 2 c0 = 1 := hBE c0 c hcM hcolc
      have hp0d := (mem_children_iff.mp hdM).2
      have hp0c := (mem_children_iff.mp hcM).2
      have hcol : col M d = bump M c0 := by
        rcases Nat.eq_or_lt_of_le hdc with rfl | hdc
        · exact hcolc
        have hle := AC2.sib_le_lt hSD hdM hcM hdc
        rw [hcolc] at hle
        have he0d := hR0 d c0 hp0d
        have he1d := hZ1 c0 d he2 hdM
        have he2d := hZ2 d
        have he1eq : entry M 1 d = entry M 1 c0 := by
          change colLe (entry M 0 c0 + 1, entry M 1 c0, 1)
            (entry M 0 d, entry M 1 d, entry M 2 d) at hle
          unfold colLe at hle
          simp only at hle
          omega
        have he2eq : entry M 2 d = 1 := by
          change colLe (entry M 0 c0 + 1, entry M 1 c0, 1)
            (entry M 0 d, entry M 1 d, entry M 2 d) at hle
          unfold colLe at hle
          simp only at hle
          omega
        change (entry M 0 d, entry M 1 d, entry M 2 d) =
          (entry M 0 c0 + 1, entry M 1 c0, 1)
        rw [he0d, he1eq, he2eq]
      rwa [col_take M hdk, bump_take M hc0]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  have hCount : Counted (M.take k) c0 d := by
    simpa using (List.mem_filter.mp hd).2
  exact hCount.1 (hall d (List.mem_filter.mp hd).1)

theorem c1TopNoKid_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (I : Inv3W M ρ rk) : C1TopNoKid M := by
  intro r L hlen hr q hq hqr hncl hun Lc c0 hCL htop
  have hcCL : c0 ∈ CL (M.take (r + L)) r := by rw [hCL]; simp
  have hcT := (mem_children (cl_mem_children hcCL)).2
  have hc0 : c0 < r + L := by rw [List.length_take] at hcT; omega
  exact cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be (by omega) hc0 htop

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
    (hSh : T2AtV3 (fun M _ => ACpF.C1UntopShape M))
    (hLev : T2AtV3 (fun M ρ => ACpF.C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL hSh hLev hLast2 hCopy hKG3


theorem translation_order_res42
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res41 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun _ _ _ C _ _ => c1TopNoKid_holds (coreW C.S C.I))
    hSh hLev hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res52
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res51 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hC2R4 hInL
    (fun _ _ _ C _ _ => c1TopNoKid_holds (coreW C.S C.I))
    hSh hLev hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.cl_nil_of_topped
#print axioms Ytosk.ACpF.c1TopNoKid_holds
#print axioms Ytosk.V3Main.SeedPF.translation_order_res42
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res52
