/-
**V3AC2Min (2026-11-16): case C2, the two targets about `r` from the smallest set of inputs.**

The entry points of `V3AC2Root.lean` … `V3AC2QCutB.lean` take the open lemma `T2BelowAtV3U2` as a whole.  Only two
of its consequences are used for the case C2:
- `C2LastShape`: the value of the last counted child `c₀` of `r` goes down by `◁` or stays; when its subscript
  changes, `c₀` is argument-free in `M` and the subscript goes down by `◁` (`c2LastShape_holds`);
- `C2SeedFact`: `o_N(r) ◁ o_M(r)` (`c2SeedFact_holds`).
`C2Kids6` is proved with no open lemma (`Ytosk.AQS.hK6_holds`).

Entry points with these two statements in place of `T2BelowAtV3U2`
(the types of the hypotheses of `translation_order_res30`):
- `hC2r_QPF_min`, `hC2r_QVF_min`: the fields `C2r` from `C2LastShape`, `C2SeedFact`, `HSibColV3` and the residual
  `C2QCutB`;
- `hVF21_min`: `hVF21` from its two other fields and the same four statements.
(`hC2R4_of_cutB`, `V3AC2QCutB.lean`: `hC2R4` from `C2QCutB` alone.)
-/
import Ytosk.V3AC2QCutB
import Ytosk.V3AQSC2Chain

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **The seed fact at the root `r`** (case C): `o_N(r) ◁ o_M(r)` for every `N = M[n]`, `n ≥ 2`. -/
def C2SeedFact (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ → Lhd z (σ.o r) (ρ.o r)

/-- **`C2SeedFact` from the open lemma `T2BelowAtV3U2`**: `r` is the seed column of the case `q ≠ r`. -/
theorem c2SeedFact_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) : C2SeedFact M ρ r L q := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hpq := par0_q_t2 C.std C.ne I hlen hr hq hqr
  intro n hn hlow σ hCN hGN
  have hseed : T2Seed M r L r := Or.inr ⟨q, hq, hqr, hpq⟩
  exact ((hB r L hlen hr n hn hlow σ hCN (fun b j _ hjN => by
    cases b
    · exact hGN.ot_v j hjN
    · exact hGN.ot_o j hjN)).2.1 r hseed).1

/-- **`C2QFrame` from `C2QFrameX`**, the root relation `T2C2RootRel4` and the seed fact `C2SeedFact`
(`c2QFrame_of_X` with the seed fact as a hypothesis in place of `T2BelowAtV3U2`). -/
theorem c2QFrame_of_X_seed {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hSF : C2SeedFact M ρ r L q)
    (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hR4 : T2C2RootRel4 M ρ r L q) (hX : C2QFrameX M ρ r L q) : C2QFrame M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn hlow σ hCN hGN
  obtain ⟨hK, hVS, hDom⟩ := hX n hn hlow σ hCN hGN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hrN : r < (G2 M r L n).length := by rw [hlN]; omega
  have hqN : q < (G2 M r L n).length := by rw [hlN]; omega
  have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  have hsub : ∀ s y, σ.o q = psi s y z → s = qnS M ρ r L q := by
    intro s y hsy
    obtain ⟨y0, hy0⟩ := o_form hCN hGN hqN
    rw [hsy] at hy0
    simp only [psi.injEq] at hy0
    rw [hy0.1, hvq]
  -- when the frame of `q` rewrites: `H(s, y) < X_M`
  have hHX : ∀ s y, σ.o q = psi s y z →
      (lt (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) →
      H s y < spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) := by
    intro s y hsy ht
    obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
    have hclN := hclN' hncl
    obtain ⟨hsN, hpN⟩ := cl_vals hCN hGN hrN
    rw [hclN, List.map_append, List.map_singleton, hsy] at hsN hpN
    have hor := o_cl_eq hCN hGN hrN
    rw [hvr, hclN, List.map_append, List.map_singleton, hsy, spArg_snoc hsN hpN] at hor
    have hstep : step (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) s y z = H s y := by
      unfold step; rw [if_pos ht]
    rw [hstep] at hor
    have hL := hSF n hn hlow σ hCN hGN
    rw [hor, o_cl_eq I.cons I.good hrM] at hL
    rcases psi_lt_psi_z_iff.mp hL.1 with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · -- `QPHs`
    intro s y c hc ht hBz
    obtain ⟨y0, hy0⟩ := o_form hCN hGN hqN
    rw [hc] at hy0
    simp only [psi.injEq] at hy0
    have hs : s = qnS M ρ r L q := by rw [hy0.1, hvq]
    have hcz : c = z := hy0.2.2
    have hsy : σ.o q = psi s y z := by rw [hc, hcz]
    have hcOT : isOT (psi s y z) = true := by rw [← hsy]; exact hGN.ot_o q hqN
    have hYX : y ≤ spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) :=
      le_trans (le_H hcOT) (le_of_lt (hHX s y hsy ht))
    rcases hK with he | hK
    · -- `X′ = X_M`: the frame cannot rewrite
      exfalso
      rw [he] at ht
      exact lt_irrefl' _ (lt_of_lt_of_le (show _ < _ from ht.1) hYX)
    · rw [hs] at ht ⊢
      exact ph3cKindG_squeeze hK ht.1 hYX
  · -- `QVSF`
    intro s y hsy g hg
    rw [hsub s y hsy] at hg ⊢
    exact hVS g hg
  · -- `QFC`
    intro s y hsy ht u hu Cc hBC hOC hWC hCX g hg
    have hHXs := hHX s y hsy ht
    -- the components of the state `X′` are dominated in `Cc`
    have hXh : ∀ g ∈ comps u (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))),
        ∃ d ∈ Cc :: (comps u Cc ++ comps u (ρ.v r)), g ≤ d := by
      intro g hg
      rcases hR4 n hn σ hCN hGN with he | hl
      · exfalso
        rw [he] at hBC
        exact lt_irrefl' _ (lt_trans hBC (lt_of_le_of_lt hCX hHXs))
      · obtain ⟨d, hd, hgd⟩ := hl.2 u Cc hBC (le_of_lt (lt_of_le_of_lt hCX hHXs)) g hg
        rcases List.mem_append.mp hd with hd | hd
        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_left _ hd), hgd⟩
        · simp [Gc, comps] at hd
          rw [hd] at hgd
          exact ⟨Cc, List.mem_cons_self .., le_trans hgd (z_le _)⟩
    rcases hg with hg | hg
    · exact hXh g hg
    · -- the components of `s′`
      rw [hsub s y hsy] at hg hOC
      rcases hDom u hu g hg with h | h | ⟨d, hd, hgd⟩ | ⟨d, hd, hgd⟩
      · exact ⟨Cc, List.mem_cons_self .., le_trans h (le_of_lt hOC)⟩
      · exact ⟨Cc, List.mem_cons_self .., le_trans h (le_of_lt hBC)⟩
      · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_right _ hd), hgd⟩
      · obtain ⟨d', hd', hdd'⟩ := hXh d hd
        exact ⟨d', hd', le_trans hgd hdd'⟩

#print axioms c2SeedFact_holds
#print axioms c2QFrame_of_X_seed

/-! ## Entry points -/

/-- **`C2SeedFact` at every C2 configuration** from the open lemma `T2BelowAtV3U2`. -/
theorem hSF_holds (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) :
    T2AtV3 (fun M ρ => C2At C2SeedFact M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2SeedFact_holds C (hBXU2 M ρ rk C hz h2) hlen hr hq hqr

/-- **`C2QFrame` at every C2 configuration** from `C2SeedFact`, `HSibColV3` and the residual `C2QCutB`. -/
theorem hQf_min (hSF : T2AtV3 (fun M ρ => C2At C2SeedFact M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) : T2AtV3 (fun M ρ => C2At C2QFrame M ρ) := by
  intro M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu
  have hA := c2QCutA_of_B C hSib3 hlen hr hq hqr hncl (hCb M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
  have hL := c2QCutL_of_A C hlen hr hq hqr hA
  have hR4 := t2C2RootRel4_of_cutL hL
  have hX := c2QFrameX_of_cut C hz h2 hlen hr hq hqr hncl hR4 (c2QCut_of_cutL hL)
  exact c2QFrame_of_X_seed C hz h2 (hSF M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu) hlen hr hq hqr hncl hR4 hX

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2LastShape`, `C2SeedFact`, `HSibColV3` and the residual
`C2QCutB`. -/
theorem hC2r_QPF_min (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ))
    (hSF : T2AtV3 (fun M ρ => C2At C2SeedFact M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of Ytosk.AQS.hK6_holds hSh (hQf_min hSF hSib3 hCb)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2LastShape`, `C2SeedFact`, `HSibColV3` and the residual
`C2QCutB`. -/
theorem hC2r_QVF_min (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ))
    (hSF : T2AtV3 (fun M ρ => C2At C2SeedFact M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of Ytosk.AQS.hK6_holds hSh (hQf_min hSF hSib3 hCb)

/-- **The hypothesis `hVF21`** from its two other fields, `C2LastShape`, `C2SeedFact`, `HSibColV3` and the residual
`C2QCutB`. -/
theorem hVF21_min (hSh : T2AtV3 (fun M ρ => C2At C2LastShape M ρ))
    (hSF : T2AtV3 (fun M ρ => C2At C2SeedFact M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of Ytosk.AQS.hK6_holds hSh (hQf_min hSF hSib3 hCb) hqr hqn

#print axioms hSF_holds
#print axioms hQf_min
#print axioms hC2r_QPF_min
#print axioms hC2r_QVF_min
#print axioms hVF21_min

end Ytosk.AC2
