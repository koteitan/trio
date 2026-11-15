/-
**V3AC2QCutL (2026-11-16): case C2, one residual for the root relation and for the frame of `q`.**

`X′` is the state of `r` after the counted children `CL M r` with their values in `M[n]`, `X_M` the state with their
values in `M` (the argument of `o_M(r)`), `s′ = qnS = v_N(q)`.

The cut with a condition on the replaced subscript (`CutL`, `CutLN`): `t` is `h` with one subterm `ψ_a(x) + c`
replaced by `Ω_s` (and nothing to the right of it), where `s = a` or `s ◁ a`; the path to the subterm is the G3 path
of `cutsHG`, `cutsNSG` (subscripts freely; arguments and tails only at summands with subscript `≥ s`; in the state
grammar a top-level summand itself is not the position).

Residual `C2QCutL`: the low part of `X_M` at `Ω_{s′+1}` is `0`, and `CutLN s′ X_M X′`.
(Measured: the replaced subscript is `v_M(q)`, and `v_N(q) ◁ v_M(q)`.)

What is proved:
- `cutL_dom`, `cutLN_dom`: for such a cut `t` of `Y` and every `C` with `t < C ≤ Y`, every component of `t` is `0`
  or below a component of `C` (the existing `cutsNS_dom` leaves the components of `s`; here they are bounded because
  the subscript of `C` at the position lies between `s` and `a`, and `s ◁ a`);
- `lhd_of_cutLN`: such a cut is `◁` the term (`t ≠ Y`);
- `t2C2RootRel4_of_cutL`: the root relation `T2C2RootRel4` from `C2QCutL` alone;
- `c2QCut_of_cutL`: the residual `C2QCut` of `V3AC2QCut.lean` from `C2QCutL`.

Entry points (the types of the hypotheses of `translation_order_res30`):
- `hC2R4_of_cutL`: the hypothesis `hC2R4` from `C2QCutL` (no other hypothesis);
- `hC2r_QPF_of_below_cutL`, `hC2r_QVF_of_below_cutL`: the fields `C2r` from `T2BelowAtV3U2` and `C2QCutL`;
- `hVF21_of_below_cutL`: `hVF21` from its two other fields, `T2BelowAtV3U2` and `C2QCutL`.
`V3AC2QCutA.lean` proves the condition on the subscript for `a = v_M(q)` (`qnS_lhdE`) and states the residual without
`◁` (`C2QCutA`).
-/
import Ytosk.V3AC2QCut

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-! ## The cut with a condition on the replaced subscript -/

/-- **The G3 cut whose replaced subscript is `◁`-above the level** (inner grammar): `t` is `h` with a subterm
`ψ_a(x) + c` replaced by `Ω_s`, where `s = a` or `s ◁ a`; the path enters subscripts freely, and arguments and tails
only at summands with subscript `≥ s`. -/
inductive CutL (s : T) : T → T → Prop
  | here {a x c : T} : (s = a ∨ Lhd z s a) → CutL s (psi a x c) (psi s z z)
  | sub {a x c t : T} : CutL s a t → CutL s (psi a x c) (psi t z z)
  | arg {a x c t : T} : le s a = true → CutL s x t → CutL s (psi a x c) (psi a t z)
  | rest {a x c t : T} : le s a = true → CutL s c t → CutL s (psi a x c) (psi a x t)

/-- The same cut in the state grammar: a top-level summand itself is not the position. -/
inductive CutLN (s : T) : T → T → Prop
  | sub {a x c t : T} : CutL s a t → CutLN s (psi a x c) (psi t z z)
  | arg {a x c t : T} : CutL s x t → CutLN s (psi a x c) (psi a t z)
  | rest {a x c t : T} : CutLN s c t → CutLN s (psi a x c) (psi a x t)

/-- A `CutL` is a G3 cut. -/
theorem cutL_mem {s h t : T} (hc : CutL s h t) : t ∈ cutsHG s h := by
  induction hc with
  | @here a x c hl =>
    have hle : le s a = true := by
      rcases hl with rfl | hl
      · exact (le_bool_iff _ _).mpr (le_refl _)
      · exact (le_bool_iff _ _).mpr (le_of_lt hl.1)
    exact mem_cutsHG_psi.mpr (Or.inl ⟨hle, rfl⟩)
  | @sub a x c t _ ih => exact mem_cutsHG_psi.mpr (Or.inr (Or.inl ⟨t, ih, rfl⟩))
  | @arg a x c t hsa _ ih => exact mem_cutsHG_psi.mpr (Or.inr (Or.inr (Or.inl ⟨hsa, t, ih, rfl⟩)))
  | @rest a x c t hsa _ ih => exact mem_cutsHG_psi.mpr (Or.inr (Or.inr (Or.inr ⟨hsa, t, ih, rfl⟩)))

/-- A `CutLN` is a G3 cut of the state grammar. -/
theorem cutLN_mem {s h t : T} (hc : CutLN s h t) : t ∈ cutsNSG s h := by
  induction hc with
  | @sub a x c t h => exact mem_cutsNSG_psi.mpr (Or.inl ⟨t, cutL_mem h, rfl⟩)
  | @arg a x c t h => exact mem_cutsNSG_psi.mpr (Or.inr (Or.inl ⟨t, cutL_mem h, rfl⟩))
  | @rest a x c t _ ih => exact mem_cutsNSG_psi.mpr (Or.inr (Or.inr ⟨t, ih, rfl⟩))

/-- **The components of a `CutL`** are `0` or below a component of every `C` between the cut and the term. -/
theorem cutL_dom {s u Y t : T} (hc : CutL s Y t) :
    ∀ C, t < C → C ≤ Y → ∀ g ∈ comps u t, CutDomP u C g := by
  induction hc with
  | @here a x c hl =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    have hwa : w ≤ a := psi_le_sub hCY
    rcases comps_psi_cases hg with ⟨hu, h | h | h⟩ | h
    · exact Or.inl h
    · simp [comps] at h
    · rcases lt_psi_sub_cases htC with hsw | hsw
      · -- `s < w ≤ a`: the components of `s` are bounded in `w` by `s ◁ a`
        have hwu : ¬ lt w u = true := fun h' => hu (T.lt_trans' hsw h')
        rcases hl with rfl | hl
        · exact absurd (lt_of_lt_of_le hsw hwa) (lt_irrefl' _)
        · obtain ⟨d, hd, hgd⟩ := hl.2 u w hsw hwa g h
          rcases List.mem_append.mp hd with hd | hd
          · exact Or.inr ⟨d, mem_comps_head hwu (Or.inr (Or.inr hd)), hgd⟩
          · simp [Gc, comps] at hd
            rw [hd] at hgd
            rcases (le_iff _ _).mp hgd with h1 | h1
            · exact absurd h1 (not_lt_z _)
            · exact Or.inl h1
      · subst hsw
        exact Or.inr ⟨g, mem_comps_head hu (Or.inr (Or.inr h)), le_refl _⟩
    · simp [comps] at h
  | @sub a x c t _ ih =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    exact cutDomP_sub (fun h1 h2 => ih w h1 h2) (lt_psi_sub_cases htC) (psi_le_sub hCY) hg
  | @arg a x c t hsa _ ih =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    obtain ⟨rfl, hex, hex'⟩ := arg_cases htC hCY
    exact cutDomP_arg (fun h1 h2 => ih e h1 h2) hex hex' hg
  | @rest a x c t hsa _ ih =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    obtain ⟨rfl, rfl, htf, hfc⟩ := rest_cases htC hCY
    exact cutDomP_rest (ih f htf hfc) hg

/-- **The components of a `CutLN`** are `0` or below a component of every `C` between the cut and the term. -/
theorem cutLN_dom {s u Y t : T} (hc : CutLN s Y t) :
    ∀ C, t < C → C ≤ Y → ∀ g ∈ comps u t, CutDomP u C g := by
  induction hc with
  | @sub a x c t h =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    exact cutDomP_sub (fun h1 h2 => cutL_dom h w h1 h2) (lt_psi_sub_cases htC) (psi_le_sub hCY) hg
  | @arg a x c t h =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    obtain ⟨rfl, hex, hex'⟩ := arg_cases htC hCY
    exact cutDomP_arg (fun h1 h2 => cutL_dom h e h1 h2) hex hex' hg
  | @rest a x c t _ ih =>
    intro C htC hCY g hg
    cases C with
    | z => exact absurd htC (not_lt_z _)
    | psi w e f =>
    obtain ⟨rfl, rfl, htf, hfc⟩ := rest_cases htC hCY
    exact cutDomP_rest (ih f htf hfc) hg

/-- **A `CutLN` is `◁` the term** (when it differs from it). -/
theorem lhd_of_cutLN {s Y t : T} (hc : CutLN s Y t) (hne : t ≠ Y) : Lhd z t Y := by
  refine ⟨lt_of_le_of_ne (cutsNSG_le (cutLN_mem hc)) hne, ?_⟩
  intro u C htC hCY g hg
  rcases cutLN_dom hc C htC hCY g hg with rfl | ⟨d, hd, hgd⟩
  · exact ⟨z, List.mem_append_right _ (by simp [Gc]), le_refl _⟩
  · exact ⟨d, List.mem_append_left _ hd, hgd⟩

#print axioms cutL_mem
#print axioms cutLN_mem
#print axioms cutL_dom
#print axioms cutLN_dom
#print axioms lhd_of_cutLN

/-! ## The residual and the two targets -/

/-- **Residual (C2): the state before `q` in `M[n]` is a cut of the state of `r` in `M` whose replaced subscript
is `◁`-above `s′`.**  `X′` is the state after the counted children `CL M r` with their values in `M[n]`, `X_M` the
state with their values in `M`, `s′ = qnS = v_N(q)`.  The low part of `X_M` at `Ω_{s′+1}` is `0`, and
`CutLN s′ X_M X′`. -/
def C2QCutL (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).2 = z ∧
      CutLN (qnS M ρ r L q) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)))
        (spArg (ρ.v r) z (sumN ((CL M r).map σ.o)))

/-- **The root relation `T2C2RootRel4` from `C2QCutL`.** -/
theorem t2C2RootRel4_of_cutL {M : Mat} {ρ : Valn} {r L q : Nat} (hL : C2QCutL M ρ r L q) :
    T2C2RootRel4 M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨_, hc⟩ := hL n hn σ hCN hGN
  by_cases hne : spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) = spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))
  · exact Or.inl hne
  · exact Or.inr (lhd_of_cutLN hc hne)

/-- **The residual `C2QCut` from `C2QCutL`.** -/
theorem c2QCut_of_cutL {M : Mat} {ρ : Valn} {r L q : Nat} (hL : C2QCutL M ρ r L q) : C2QCut M ρ r L q := by
  intro n hn _ σ hCN hGN
  obtain ⟨hlo, hc⟩ := hL n hn σ hCN hGN
  have hsp := split_app (psi (succ (qnS M ρ r L q)) z z) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)))
  rw [hlo, app_z_right] at hsp
  rw [hsp]
  exact cutLN_mem hc

#print axioms t2C2RootRel4_of_cutL
#print axioms c2QCut_of_cutL

/-! ## Entry points -/

/-- **The hypothesis `hC2R4`** of `translation_order_res30` from the residual `C2QCutL` alone. -/
theorem hC2R4_of_cutL (hL : T2AtV3 (fun M ρ => C2At C2QCutL M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel4_of_cutL (hL M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **`C2QCut` at every C2 configuration** from the residual `C2QCutL`. -/
theorem hQCut_of_cutL (hL : T2AtV3 (fun M ρ => C2At C2QCutL M ρ)) : T2AtV3 (fun M ρ => C2At C2QCut M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QCut_of_cutL (hL M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from the open lemma `T2BelowAtV3U2` and the residual `C2QCutL`. -/
theorem hC2r_QPF_of_below_cutL (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hL : T2AtV3 (fun M ρ => C2At C2QCutL M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_below_cut hBXU2 (hC2R4_of_cutL hL) (hQCut_of_cutL hL)

/-- **The field `C2r` of `SeedVFResV3R21`** from the open lemma `T2BelowAtV3U2` and the residual `C2QCutL`. -/
theorem hC2r_QVF_of_below_cutL (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hL : T2AtV3 (fun M ρ => C2At C2QCutL M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_below_cut hBXU2 (hC2R4_of_cutL hL) (hQCut_of_cutL hL)

/-- **The hypothesis `hVF21`** from its two other fields, the open lemma `T2BelowAtV3U2` and the residual
`C2QCutL`. -/
theorem hVF21_of_below_cutL (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hL : T2AtV3 (fun M ρ => C2At C2QCutL M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below hBXU2
    (hQf_of_X hBXU2 (hC2R4_of_cutL hL) (hQX_of_cut (hC2R4_of_cutL hL) (hQCut_of_cutL hL))) hqr hqn

#print axioms hC2R4_of_cutL
#print axioms hQCut_of_cutL
#print axioms hC2r_QPF_of_below_cutL
#print axioms hC2r_QVF_of_below_cutL
#print axioms hVF21_of_below_cutL

end Ytosk.AC2
