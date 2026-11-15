/-
**V3AC2Kids (2026-11-15): case C2, the hypothesis `hK6` from `T2BelowAtV3U2`.**

`V3AC2Root.kids_field2_holds` proves the second field of `C2Kids6` from the open lemma `T2BelowAtV3U2` (the value of the
last counted child `c₀` of `r` goes down by `◁` or stays, `C2LastShape`; a `◁` that lowers the subscript has argument
`0`).  `V3AQSC2KidsF1.hK6_of_K7` proves `C2Kids6` from its second field (`C2Kids7`).  Together: `hK6` follows from
`hBXU2`, and the C2 statements about the root `r` need `hK6` no longer as a separate hypothesis.

- `hK6_of_below`: `hK6` from `hBXU2`.
- `hC2R4_of_below_hi`: `hC2R4` from `hBXU2` and the residual `C2LastRwHi` (`hC2R4_of_below`: with `C2LastRw`).
- `hVF21_of_below_M`: `hVF21` from its two other fields, `hBXU2` and the two residuals `C2LastRwHi`, `C2QFrameM`
  (`hVF21_of_below_D`: with `C2QFrameD` in place of `C2QFrameM`).
- `hC2r_QPF_of_below_D`, `hC2r_QVF_of_below_D`: the fields `C2r` from `hBXU2`, `hC2R4` and the residual `C2QFrameD`.
- `hC2r_QPF_of_below_W`, `hC2r_QVF_of_below_W`, `hVF21_of_below_W`: the fields `C2r` from `hBXU2`, `hSC` and the
  residual `C2QFrameW` (`hC2r_QPF_of_below`, `hC2r_QVF_of_below`, `hVF21_of_below`: from `hBXU2` and `C2QFrame`).

**2026-11-16.**  The residuals `C2QFrameM` and `C2QFrameD` are false on grafted matrices (see `V3AC2Root.lean`).  The
entry point with true residuals is `V3AC2QCut.hVF21_of_below_cut` (`hBXU2`, `C2LastRwHi`, `C2QCut`).
-/
import Ytosk.V3AC2Root
import Ytosk.V3AQSC2KidsF1

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **`C2Kids7`** (the second field of `C2Kids6`) from the open lemma `T2BelowAtV3U2`. -/
theorem hK7_of_below (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) :
    T2AtV3 (fun M ρ => Ytosk.AQS.C2Kids7 M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN Lc0 c0 hT _ _ =>
    kids_field2_holds hBXU2 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu n hn σ hCN hGN Lc0 c0 hT

/-- **The hypothesis `hK6`** of `translation_order_res30` from the open lemma `T2BelowAtV3U2`. -/
theorem hK6_of_below (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) :
    T2AtV3 (fun M ρ => C2Kids6 M ρ) :=
  Ytosk.AQS.hK6_of_K7 (hK7_of_below hBXU2)

/-- **The hypothesis `hC2R4`** from the open lemma `T2BelowAtV3U2` and the residual `C2LastRw`. -/
theorem hC2R4_of_below (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hRw : T2AtV3 (fun M ρ => C2At C2LastRw M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  hC2R4_of_rw (hK6_of_below hBXU2) hBXU2 hRw

/-- **The hypothesis `hC2R4`** from the open lemma `T2BelowAtV3U2` and the residual `C2LastRwHi`. -/
theorem hC2R4_of_below_hi (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  hC2R4_of_below hBXU2 (hRw_of_hi hBXU2 hHi)

/-- **The field `C2r` of `SeedPFResV3R19`** from the open lemma `T2BelowAtV3U2` and the residual `C2QFrame`. -/
theorem hC2r_QPF_of_below (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_q (hK6_of_below hBXU2) hBXU2 hQf

/-- **The field `C2r` of `SeedVFResV3R21`** from the open lemma `T2BelowAtV3U2` and the residual `C2QFrame`. -/
theorem hC2r_QVF_of_below (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_q (hK6_of_below hBXU2) hBXU2 hQf

/-- **The hypothesis `hVF21`** from its two other fields, the open lemma `T2BelowAtV3U2` and the residual
`C2QFrame`. -/
theorem hVF21_of_below (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hQf : T2AtV3 (fun M ρ => C2At C2QFrame M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_q (hK6_of_below hBXU2) hBXU2 hQf hqr hqn

/-- **The field `C2r` of `SeedPFResV3R19`** from the open lemmas `T2BelowAtV3U2`, `T2VRASeedC` and the residual
`C2QFrameW`. -/
theorem hC2r_QPF_of_below_W (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M)) (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_below hBXU2 (hQf_of_W hSC hW)

/-- **The field `C2r` of `SeedVFResV3R21`** from the open lemmas `T2BelowAtV3U2`, `T2VRASeedC` and the residual
`C2QFrameW`. -/
theorem hC2r_QVF_of_below_W (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M)) (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_below hBXU2 (hQf_of_W hSC hW)

/-- **The hypothesis `hVF21`** from its two other fields, the open lemmas `T2BelowAtV3U2`, `T2VRASeedC` and the
residual `C2QFrameW`. -/
theorem hVF21_of_below_W (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M)) (hW : T2AtV3 (fun M ρ => C2At C2QFrameW M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below hBXU2 (hQf_of_W hSC hW) hqr hqn

/-- **The field `C2r` of `SeedPFResV3R19`** from `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameD`. -/
theorem hC2r_QPF_of_below_D (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_below hBXU2 (hQf_of_D hBXU2 hC2R4 hD)

/-- **The field `C2r` of `SeedVFResV3R21`** from `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameD`. -/
theorem hC2r_QVF_of_below_D (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_below hBXU2 (hQf_of_D hBXU2 hC2R4 hD)

/-- **The hypothesis `hVF21`** from its two other fields, `T2BelowAtV3U2` and the two residuals `C2LastRwHi`,
`C2QFrameD` of the case C2. -/
theorem hVF21_of_below_D (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ))
    (hD : T2AtV3 (fun M ρ => C2At C2QFrameD M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below hBXU2 (hQf_of_D hBXU2 (hC2R4_of_below_hi hBXU2 hHi) hD) hqr hqn

/-- **The hypothesis `hVF21`** from its two other fields, `T2BelowAtV3U2` and the two residuals `C2LastRwHi`,
`C2QFrameM` of the case C2. -/
theorem hVF21_of_below_M (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ))
    (hQM : T2AtV3 (fun M ρ => C2At C2QFrameM M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below hBXU2 (hQf_of_M hBXU2 (hC2R4_of_below_hi hBXU2 hHi) hQM) hqr hqn

#print axioms hVF21_of_below_M
#print axioms hC2r_QPF_of_below_D
#print axioms hC2r_QVF_of_below_D
#print axioms hVF21_of_below_D
#print axioms hC2r_QPF_of_below_W
#print axioms hC2r_QVF_of_below_W
#print axioms hVF21_of_below_W
#print axioms hK7_of_below
#print axioms hK6_of_below
#print axioms hC2R4_of_below
#print axioms hC2R4_of_below_hi
#print axioms hC2r_QPF_of_below
#print axioms hC2r_QVF_of_below
#print axioms hVF21_of_below

end Ytosk.AC2
