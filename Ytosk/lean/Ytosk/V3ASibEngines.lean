/-
**The sibling comparison from the engine outputs (agent Sib, 2026-11-16).**

The interface of the joint induction with nothing global about siblings in it:

- `ExpOutV3S t` (`t = 0, 1, 2`): the engine output of each type of the last column, with the sibling comparison of
  the step matrix `M` and of its proper prefixes as a local input;
- `StepMonoV3S`: step monotonicity of `v` (`v_N(i) ≤ v_M(i)` for `i < x`), asked only at the steps where the sibling
  comparison of `M` and of its proper prefixes holds;
- the drop lemma and the frame lemma.

`inv3V3_sib_of_engines`: every standard `M ≠ SRO` has `Inv3V3 M ρ rk ∧ SibColW M ρ` (the comparison for every pair of
adjacent same-column siblings).  `hSibColV3_of_engines : HSibColV3`.  A reduction of a residual that reads the sibling
comparison only at the step matrix and at its prefixes can be placed behind `ExpOutV3S` without a cycle.

`inv3V3_sib_of_others`: the same conclusion from the other 16 order residuals of `translation_order_res30`.
-/
import Ytosk.V3ASibMonoAll

namespace Ytosk.ASib
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **Step monotonicity of `v`, asked only where the sibling comparison holds** at the step matrix and at its
proper prefixes. -/
def StepMonoV3S : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ →
    (∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk)) →
    col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i

theorem stepMonoV3S_of (h : StepMonoV3) : StepMonoV3S :=
  fun M ρ rk C _ _ hz n hn σ rkN IN i hi => h M ρ rk C hz n hn σ rkN IN i hi

/-- **The expansion step of the sibling comparison from the engine outputs** (induction on `n`; the comparison of
`P = M[n − 1]` is the prefix case for `n = 2` and the induction hypothesis for `n ≥ 3`). -/
theorem sibStepV3_of_engines (hD : HDropV3) (hF : HFrameV3) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2)
    (hMono : StepMonoV3S) : SibStepV3 := by
  intro M ρ rk C hW hz
  have hpW := sibColW_prefix hD C.std C.ne C.I C.pre hW
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    have := par_lt M _ _ r hr
    omega
  have hs3 : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
      TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow; split_ifs <;> simp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn σ rkN IN
    have hNstd : Std (expand M n) := Std.exp n C.std
    have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
    have hX := (sInvXJ_std hNstd hNS).1
    have hPP : ∀ t, ExpOutV3S t → TRIO.srow M (M.length - 1) = t →
        ∃ ρP rkP, Inv3V3 (expand M (n - 1)) ρP rkP ∧ SibColW (expand M (n - 1)) ρP := by
      intro t ht hs
      by_cases hn3 : 3 ≤ n
      · obtain ⟨ρP, rkP, IP, _⟩ := ht M ρ rk C hW hpW hz hs (n - 1) (by omega)
        exact ⟨ρP, rkP, IP, ih (n - 1) (by omega) (by omega) ρP rkP IP⟩
      · have hn2 : n = 2 := by omega
        subst hn2
        refine ⟨drop1 M (M.length - 1) rk, rk, ?_, ?_⟩
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact C.pre (M.length - 1) (by omega) (by omega)
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact hpW (M.length - 1) (by omega) (by omega)
    have hU4 : SibColU4 (expand M n) σ := by
      intro p u w hu hw huw hnext hcol hb hc hnon hA
      by_cases hwx : w < M.length - 1
      · exact sib_before_copies hD hF C hW (by omega) IN hu hw huw hnext hcol hwx
          (hMono M ρ rk C hW hpW hz n hn σ rkN IN w hwx)
      · rcases hs3 with h0 | h1' | h2'
        · exact sibCopy_t0 hD C hW hz h0 hn IN hu hw huw hnext hcol (by omega)
        · obtain ⟨ρP, rkP, IP, hWP⟩ := hPP 1 h1 h1'
          exact sibCopy_t1_step hD hF C hz h1' hn IN IP hWP hu hw huw hnext hcol (by omega)
        · obtain ⟨ρP, rkP, IP, hWP⟩ := hPP 2 h2 h2'
          exact sibCopy_t2_step C hz h2' hn IN IP hWP hu hw huw hnext hcol
            (e2_ne_zero_of_not_counted hcol hb hc) (by omega)
    exact sibColW_of_U hX IN.cons IN.good
      (sibColU_of_3 hNstd hNS IN.cons IN.rank IN.good (sibColU3_of_4 hNstd hNS IN.cons IN.good hU4))

/-- **`Inv3V3 ∧ SibColW` at every standard matrix, from the engine outputs.** -/
theorem inv3V3_sib_of_engines (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hMono : StepMonoV3S) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_all hD hF h0 h1 h2 sibBase_holds (sibStepV3_of_engines hD hF h1 h2 hMono)

/-- **`HSibColV3` from the engine outputs.** -/
theorem hSibColV3_of_engines (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hMono : StepMonoV3S) : HSibColV3 :=
  hSibColV3_of_joint hD hF h0 h1 h2 sibBase_holds (sibStepV3_of_engines hD hF h1 h2 hMono)

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`Inv3V3 ∧ SibColW` at every standard matrix, from the other order residuals**: every pair of adjacent
same-column siblings `u < w` has `v(w) ≤ v(u)`. -/
theorem inv3V3_sib_of_others :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_engines (hDropV3_of_inputs hDI) hF
    (expOutV3S_of 0 (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds)))
    (expOutV3S_of 1 (expOut1_of_step_inputs hF hQR hQN))
    (expOutV3S_2 hF hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    (stepMonoV3S_of (stepMonoV3_all hF hAbsU hSeeds hQR hQN hBXU2))

end

#print axioms sibStepV3_of_engines
#print axioms inv3V3_sib_of_engines
#print axioms hSibColV3_of_engines
#print axioms inv3V3_sib_of_others

end Ytosk.ASib
