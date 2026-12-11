/-
**`RootHiSame` as shape and the bump sum** (2026-12-11).

For a column `n` with row 1 and row 2 nonzero, `v(n) = sf(v(P_1 n) + bumpW(n))` (`vRhs`).  Row-0 siblings with
the same column have the same `P_1` (`par1_sib`).  So at the root step, `v(d) = v(c₀)` follows from
`col(d) = col(c₀)`, row 2 of `c₀` nonzero, and `bumpW(d) = bumpW(c₀)` (`v_eq_of_sib_bumpW`).  Measured on the
1,049 root steps of the C2 sets (`probe_hiwhy.py` of `c2-chain-path`): `d` and `c₀` have the same column with
row 2 equal to `1`, the same `P_1`, and the same `bumpW`.  The leaf `C2ChainPathR18` asks `RootHiBW` in place of
`RootHiSame`.  Top theorems `translation_order_res92`, `translation_surj_res102`.
-/
import Ytosk.V3C2HiPar

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfT2X G V3Main V3Main.SeedPF

/-- Row-0 siblings with the same column, of row-2 entry nonzero, and the same `bumpW` have the same `v`. -/
theorem v_eq_of_sib_bumpW {M : Mat} {ρ : Valn} (hC : Cons M ρ) {c n r : Nat} (hc : c < M.length)
    (hn : n < M.length) (hpc : par M 0 c = some r) (hpn : par M 0 n = some r) (hcol : col M c = col M n)
    (h2 : entry M 2 n ≠ 0) (hw : bumpW M ρ c = bumpW M ρ n) : ρ.v c = ρ.v n := by
  have he1 : entry M 1 c = entry M 1 n := by
    have : (col M c).2.1 = (col M n).2.1 := by rw [hcol]
    simpa [entry, col] using this
  have he2 : entry M 2 c = entry M 2 n := by
    have : (col M c).2.2 = (col M n).2.2 := by rw [hcol]
    simpa [entry, col] using this
  have hp1 := WfH7W.par1_sib hpc hpn he1
  have hw' : omega (sumN (one :: (children M c).map (bumpTerm M ρ c))) =
      omega (sumN (one :: (children M n).map (bumpTerm M ρ n))) := hw
  rw [(hC c hc).2, (hC n hn).2]
  unfold vRhs
  rw [he1, he2, hp1]
  by_cases h1 : entry M 1 n = 0
  · simp only [h1, if_true]
  · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, hw']

/-- The fact at the step of `r` for `c₀`, as shape and the bump sum. -/
def RootHiBW (M : Mat) (ρ : Valn) (pre : List Nat) (c0 : Nat) : Prop :=
  CL M c0 ≠ [] → ∀ pre' d, pre = pre' ++ [d] → ∀ P t, argT M ρ c0 = app P t → Single t →
    psi (succ (ρ.v c0)) z z ≤ t → col M d = col M c0 ∧ entry M 2 c0 ≠ 0 ∧ bumpW M ρ d = bumpW M ρ c0

theorem rootHiSame_of_BW {M : Mat} {ρ : Valn} (hC : Cons M ρ) {r c0 : Nat} {pre : List Nat}
    (hCL : CL M r = pre ++ [c0]) (h : RootHiBW M ρ pre c0) : RootHiSame M ρ pre c0 := by
  intro hnil pre' d hpre P t hy ht hhi
  obtain ⟨hcol, h2, hw⟩ := h hnil pre' d hpre P t hy ht hhi
  subst hpre
  have hdCL : d ∈ CL M r := by rw [hCL]; simp
  have hcCL : c0 ∈ CL M r := by rw [hCL]; simp
  have hdch := cl_mem_children hdCL
  have hcch := cl_mem_children hcCL
  exact v_eq_of_sib_bumpW hC (mem_children hdch).2 (mem_children hcch).2 (mem_children_iff.mp hdch).2
    (mem_children_iff.mp hcch).2 hcol h2 hw

/-- **The leaf with the bump sum:** `C2ChainPathR17` with `RootHiBW`. -/
def C2ChainPathR18 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  (∃ pre c0, CL M r = pre ++ [c0] ∧ topped M c0 = true) ∨
  (∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∃ pre c0, CL M r = pre ++ [c0] ∧ c0 ≠ q - 1 ∧
      (ChainPathC12 M (G2 M r L n) ρ σ (qnS M ρ r L q) (ρ.v q) r c0 (q - 1) c0 ∨ BumpOne M c0 q) ∧
      RootHiBW M ρ pre c0)

theorem hC2PathR17_of_R18 (h : T2AtV3 (fun M ρ => C2At C2ChainPathR18 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2ChainPathR17 M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have I := coreW C.S C.I
  rcases h M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu with htop | h'
  · exact Or.inl htop
  · right
    intro n hn σ hCN hGN
    obtain ⟨pre, c0, hCL, hne, hp, hroot⟩ := h' n hn σ hCN hGN
    exact ⟨pre, c0, hCL, hne, hp, rootHiSame_of_BW I.cons hCL hroot⟩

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
    (hC2PathR18 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR18 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ9 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ9 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR18 hInL hChZ9 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C2ChainPathR18`** (2026-12-11): `RootHiSame` from the shape and the bump sum
(`hC2PathR17_of_R18`). -/
theorem translation_order_res92
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res91 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR17_of_R18 hC2PathR18) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res102
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res101 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 (AC2.hC2PathR17_of_R18 hC2PathR18) hInL
    hChZ9 hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AC2.v_eq_of_sib_bumpW
#print axioms Ytosk.AC2.hC2PathR17_of_R18
#print axioms Ytosk.V3Main.SeedPF.translation_order_res92
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res102
