/-
**V3AC2QCut (2026-11-16): case C2, the frame of `q` at `r` in `M[n]` from one statement about two states.**

`X′` is the state of `r` after the counted children `CL M r` with their values in `M[n]`, `X_M` the state with their
values in `M` (the argument of `o_M(r)`), `s′ = qnS = v_N(q)`.

Residual `C2QCut`: `X′` is a G3 cut of the high part of `X_M` at the level `s′`
(`X′ ∈ cutsNSG s′ hi`, where `hi` is the part of `X_M` that is `≥ Ω_{s′+1}`).

`c2QFrameX_of_cut` proves the three fields of `C2QFrameX` (`V3AC2QX.lean`) from `C2QCut` and the root relation
`T2C2RootRel4`:
- the kind: if `hi ≠ X′`, `cut` is one of the kinds of `PH3cKindG` (`s′ ≠ 0` because `v(r) < s′`); if `hi = X′`
  and the low part of `X_M` is not `0`, the kind is `eq`; if `hi = X′` and the low part is `0`, then `X′ = X_M`;
- a cut at the level `s′` contains `Ω_{s′}` at a position that the components see: for `u ≤ s′`, every component of
  `s′` at `u` is a component of the cut at `u` (`comps_cutsHG`, `comps_cutsNSG`; the top-level summands of `hi` have
  subscripts `> s′`, so the path to the position passes only subscripts `≥ s′` or `> s′`).  So the components of `s′`
  are components of `X′`: this is the fourth alternative of the third field;
- the second field (`QVSF`): `ψ_{v(r)}(X′)` is standard (`X′` is equal to, or `◁`, `X_M`, `qFO_of_state_lhd`), so
  the components of `X′` at the level `v(r)` are `< X′`.

Entry points (the types of the hypotheses of `translation_order_res30`):
- `hC2r_QPF_of_qCut`, `hC2r_QVF_of_qCut`, `hVF21_of_qCut` (`C2Kids6`, `T2BelowAtV3U2`, `hC2R4`, `C2QCut`);
- `hC2r_QPF_of_below_cut`, `hC2r_QVF_of_below_cut` (`T2BelowAtV3U2`, `hC2R4`, `C2QCut`);
- `hVF21_of_below_cut` (the two other fields, `T2BelowAtV3U2`, `C2LastRwHi`, `C2QCut`).
`V3AC2QCutL.lean`: with a condition on the replaced subscript the cut gives the root relation `hC2R4` as well, and
`C2LastRwHi` is not needed (`C2QCutL`, `hVF21_of_below_cutL`).
-/
import Ytosk.V3AC2QX

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-! ## A cut at the level `s` shows the components of `s` -/

/-- **The components of `s` are components of every G3 cut at the level `s`** (inner grammar), at every level
`u ≤ s`: the cut contains `Ω_s`, and the path to it passes only subscripts `≥ s`. -/
theorem comps_cutsHG {s u : T} (hu : ¬ lt s u = true) :
    ∀ {h t : T}, t ∈ cutsHG s h → ∀ g ∈ comps u s, g ∈ comps u t
  | z, _, ht => by simp [cutsHG] at ht
  | psi a x c, t, ht => by
    intro g hg
    rcases mem_cutsHG_psi.mp ht with ⟨_, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨hsa, w, hw, rfl⟩ | ⟨hsa, w, hw, rfl⟩
    · simp only [comps, List.mem_append]
      left; rw [if_neg hu]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hg)
    · have hwu : ¬ lt w u = true := not_lt_of_le_lev (le_of_lt (cutsHG_gt hw)) hu
      simp only [comps, List.mem_append]
      left; rw [if_neg hwu]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (comps_cutsHG hu hw g hg))
    · have hau : ¬ lt a u = true := not_lt_of_le_lev (le_of_le_bool hsa) hu
      simp only [comps, List.mem_append]
      left; rw [if_neg hau]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (comps_cutsHG hu hw g hg))
    · simp only [comps, List.mem_append]
      right
      exact comps_cutsHG hu hw g hg

/-- **The components of `s` are components of every G3 cut of a state `h`** (state grammar) at the level `s`, at
every level `u ≤ s`, when the top-level summands of `h` are `≥ Ω_{s+1}` (as in the high part of a split). -/
theorem comps_cutsNSG {s u : T} (hu : ¬ lt s u = true) :
    ∀ {h t : T}, t ∈ cutsNSG s h → (∀ q ∈ summands h, ¬ q < psi (succ s) z z) →
      ∀ g ∈ comps u s, g ∈ comps u t
  | z, _, ht, _ => by simp [cutsNSG] at ht
  | psi a x c, t, ht, hsum => by
    intro g hg
    rcases mem_cutsNSG_psi.mp ht with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hwu : ¬ lt w u = true := not_lt_of_le_lev (le_of_lt (cutsHG_gt hw)) hu
      simp only [comps, List.mem_append]
      left; rw [if_neg hwu]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (comps_cutsHG hu hw g hg))
    · have h1 : ¬ psi a x z < psi (succ s) z z := hsum _ (by simp [summands])
      have h2 : ¬ a < succ s := fun h => h1 (psi_lt_psi_z_iff.mpr (Or.inl h))
      have hsa : s ≤ a := le_of_lt (lt_of_lt_of_le (lt_succ_self s) (not_lt.mp h2))
      have hau : ¬ lt a u = true := not_lt_of_le_lev hsa hu
      simp only [comps, List.mem_append]
      left; rw [if_neg hau]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (comps_cutsHG hu hw g hg))
    · simp only [comps, List.mem_append]
      right
      exact comps_cutsNSG hu hw (fun q hq => hsum q (by simp [summands, hq])) g hg

#print axioms comps_cutsHG
#print axioms comps_cutsNSG

/-! ## The frame of `q` from the cut -/

/-- **Residual (C2): the state before `q` in `M[n]` is a G3 cut of the state of `r` in `M`.**  `X′` is the state
after the counted children `CL M r` with their values in `M[n]`, `X_M` the state with their values in `M`,
`s′ = qnS = v_N(q)`, `hi` the part of `X_M` that is `≥ Ω_{s′+1}`.  Then `X′ ∈ cutsNSG s′ hi`. -/
def C2QCut (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) ∈ cutsNSG (qnS M ρ r L q)
        (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).1

/-- **`C2QFrameX` from `C2QCut`** and the root relation `T2C2RootRel4`. -/
theorem c2QFrameX_of_cut {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hR4 : T2C2RootRel4 M ρ r L q) (hCut : C2QCut M ρ r L q) : C2QFrameX M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn hlow σ hCN hGN
  have hcut := hCut n hn hlow σ hCN hGN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hVs : ρ.v r < qnS M ρ r L q := qnS_gt M ρ r L q
  have hsz : qnS M ρ r L q ≠ z := by
    intro h
    rw [h] at hVs
    exact not_lt_z _ hVs
  -- the components of `s′` are components of `X′`
  have hcomp : ∀ u, ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (qnS M ρ r L q),
      g ∈ comps u (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) := fun u hu g hg =>
    comps_cutsNSG (not_lt_of_le_lev (le_of_lt hVs) hu) hcut (split_fst_ge _ _) g hg
  refine ⟨?_, ?_, ?_⟩
  · -- the kind, or `X′ = X_M`
    by_cases hne : (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).1 =
        spArg (ρ.v r) z (sumN ((CL M r).map σ.o))
    · by_cases hlo : (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).2 = z
      · left
        have hsp := split_app (psi (succ (qnS M ρ r L q)) z z) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)))
        rw [hlo, app_z_right, hne] at hsp
        exact hsp
      · exact Or.inr (Or.inl ⟨hne, hlo⟩)
    · exact Or.inr (Or.inr ⟨hne, Or.inr ⟨hsz, hcut⟩⟩)
  · -- the level `v(r)`: `ψ_{v(r)}(X′)` is standard
    intro g hg
    have hgX := hcomp (ρ.v r) (fun h => lt_irrefl' _ h) g hg
    obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
    have hclN := hclN' hncl
    have hAM : isOT (psi (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) z) = true := by
      rw [← o_cl_eq I.cons I.good hrM]
      exact I.good.ot_o r hrM
    have hAN : isOT (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) = true := by
      apply isOT_spArg _ _ z rfl
      apply isOT_sumN
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      have hdCL : d ∈ CL (G2 M r L n) r := by
        rw [hclN]
        exact List.mem_append_left _ hd
      exact hGN.ot_o d (mem_children (cl_mem_children hdCL)).2
    have hOT : isOT (psi (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) z) = true :=
      Ytosk.V3Main.SeedFO.qFO_of_state_lhd (I.good.ot_v r hrM) hAN (hR4 n hn σ hCN hGN) hAM
    exact Or.inr (le_of_lt ((isOT_psi_iff.mp hOT).2.2.2.2 g hgX))
  · intro u hu g hg
    exact Or.inr (Or.inr (Or.inr ⟨g, hcomp u hu g hg, le_refl g⟩))

#print axioms c2QFrameX_of_cut

/-! ## Entry points -/

/-- **`C2QFrameX` at every C2 configuration** from the hypothesis `hC2R4` and the residual `C2QCut`. -/
theorem hQX_of_cut
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ)) : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QFrameX_of_cut C hz h2 hlen hr hq hqr hncl
      (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
      (hCut M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QCut`. -/
theorem hC2r_QPF_of_qCut (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_qX hK6 hBXU2 hC2R4 (hQX_of_cut hC2R4 hCut)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QCut`. -/
theorem hC2r_QVF_of_qCut (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_qX hK6 hBXU2 hC2R4 (hQX_of_cut hC2R4 hCut)

/-- **The hypothesis `hVF21`** from its two other fields, `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual
`C2QCut`. -/
theorem hVF21_of_qCut (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_qX hK6 hBXU2 hC2R4 (hQX_of_cut hC2R4 hCut) hqr hqn

/-- **The field `C2r` of `SeedPFResV3R19`** from the open lemma `T2BelowAtV3U2`, `hC2R4` and the residual `C2QCut`. -/
theorem hC2r_QPF_of_below_cut (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_below_X hBXU2 hC2R4 (hQX_of_cut hC2R4 hCut)

/-- **The field `C2r` of `SeedVFResV3R21`** from the open lemma `T2BelowAtV3U2`, `hC2R4` and the residual `C2QCut`. -/
theorem hC2r_QVF_of_below_cut (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_below_X hBXU2 hC2R4 (hQX_of_cut hC2R4 hCut)

/-- **The hypothesis `hVF21`** from its two other fields, the open lemma `T2BelowAtV3U2` and the two residuals of
the case C2, `C2LastRwHi` and `C2QCut`. -/
theorem hVF21_of_below_cut (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ))
    (hCut : T2AtV3 (fun M ρ => C2At C2QCut M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below_X hBXU2 hHi (hQX_of_cut (hC2R4_of_below_hi hBXU2 hHi) hCut) hqr hqn

#print axioms hQX_of_cut
#print axioms hC2r_QPF_of_qCut
#print axioms hC2r_QVF_of_qCut
#print axioms hVF21_of_qCut
#print axioms hC2r_QPF_of_below_cut
#print axioms hC2r_QVF_of_below_cut
#print axioms hVF21_of_below_cut

end Ytosk.AC2
