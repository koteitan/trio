import Ytosk.V3VDomUPrefix
import Ytosk.WfCofC5

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open WfCofH2 WfCofH3 WfCofC1 WfCofC5

private theorem singleton_value : Val [(0, 0, 0)] one := by
  refine ⟨⟨fun _ => one, fun _ => z⟩, (fun b _ => if b then 1 else 0), ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    decide
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    decide
  · decide

private theorem expand_seqlex {M : Mat} (hM : Std M) (hne : M ≠ []) (n : Nat) :
    TRIO.seqlex (expand M n) M := by
  have hs := (std_stts hM).resolve_left hne
  by_cases hl : 1 < M.length
  · by_cases hn : n = 0
    · subst n
      have hp : ∃ k, k < M.length ∧ expand M 0 = M.take k := by
        unfold expand
        split
        · contradiction
        · dsimp only
          split
          · exact ⟨M.length - 1, by omega, rfl⟩
          · split
            · exact ⟨M.length - 1, by omega, rfl⟩
            · rename_i r hr
              exact ⟨r, by have := par_lt _ _ _ _ hr; omega, by simp⟩
      obtain ⟨k, hk, he⟩ := hp
      rw [he]
      have hd : M.drop k ≠ [] := by simpa using hk
      have hh := TRIO.seqlex_prefix hd (M.take k)
      simpa using hh
    · rw [expand_eq_oper M n (by omega)]
      have hd := TRIO.m_step_decreases (M := M) hl (by omega : 1 ≤ n)
      have he : TRIO.oper M n ≠ M := by
        intro he
        rw [he] at hd
        exact TRIO.Three.olt_irrefl _ hd
      exact (TRIO.olt_ST_iff_seqlex (TRIO.ST_TS.oper hs (by omega)) hs he).mp hd
  · rw [expand_len_one (by have := TRIO.stps_len_pos hs; omega)]
    exact hne

/-- Order preservation also gives descent when the expansion is empty. -/
theorem desc3_of_order
    (H : ∀ {A B : Mat}, Std A → Std B → A ≠ SRO → B ≠ [] → TRIO.seqlex B A →
      ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA) : Desc3 := by
  intro M n hM hS hne
  by_cases he : expand M n = []
  · have hs := (std_stts hM).resolve_left hne
    have hsingle : Std [(0, 0, 0)] := by
      have hh := Std.exp 0 Std.sro
      change Std (expand SRO 0) at hh
      convert hh using 1
    by_cases hl : M.length = 1
    · have hm := TRIO.Wset.stts_len_one hs hl
      subst M
      exact ⟨one, z, singleton_value, by rw [he]; exact val_nil, by decide, by decide⟩
    · have hlex : TRIO.seqlex [(0, 0, 0)] M := by
        have hhead := TRIO.stps_head hs
        cases M with
        | nil => contradiction
        | cons c cs =>
          simp only [List.headD_cons] at hhead
          subst c
          rw [TRIO.seqlex_cons_cons]
          exact Or.inr ⟨rfl, by simpa using hl⟩
      obtain ⟨t, tB, hv, hvB, hot, _, hlt⟩ := H hM hsingle hS (by decide) hlex
      have ht := val_unique hvB singleton_value
      subst tB
      exact ⟨t, z, hv, by rw [he]; exact val_nil, hot, lt_trans (by decide : z < one) hlt⟩
  · obtain ⟨t, t', hv, hv', hot, _, hlt⟩ := H hM (Std.exp n hM) hS he (expand_seqlex hM hne n)
    exact ⟨t, t', hv, hv', hot, hlt⟩

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- Surjectivity from the order residuals and the decomposed cofinality leaves. -/
theorem translation_surj_res30L
    (hG : HGood3) (hT : HDiagT1) (hE : HEngPath) (hRS : HRootSP)
    (hDL : WfCofC2.HDiagLoc) (hDS : WfCofC2.HDiagStep) (hG0 : HCntAtG0) (hSt : HCntStep0)
    (h1 : WfCofC3.HNoSucc1) (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t := by
  apply WfCofC5.surj_of_C5 (desc3_of_order ?_) hG hT hE hRS hDL hDS hG0 hSt h1 hC hot hvN hlt
  exact fun hA hB hAS hBE hlt =>
    translation_order_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
      hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt

end

#print axioms desc3_of_order
#print axioms translation_surj_res30L

end Ytosk.V3Main.SeedPF
