/-
**t = 2, class upg: the residual `UpgARes` holds (2026-11-15, agent LbU).**

`M` of class upg (`q = r`, `x − 1` upgrades to `x`), `T = M.take x`, `τ` its valuation, `V = v_M(r)`,
`σ = sh V (V + 1)`, `f = shf V (V + 1)`, `X₁` the argument of `o_T(r)`.

The virtual valuation `nuS C V ρ τ m` is `σ^m ∘ τ` (`f^m ∘ τ` for `v`) on the chain `C = CU M r L` strictly inside the
subtree of `r`, and `ρ` elsewhere.
- `virt_eqs` : it satisfies the equations of `M` at the calls of the chain other than the base `(o, x − 1)`, and
  the argument of `r` computed from it is `σ^m(X₁)`. Induction on `m` with the step lemmas of V3ALbUStep; the
  inputs off the chain are fixed by `σ` (V3ALbUFix); at a `v` call whose row-1 parent is `r` the `+ 1` is absorbed.
- `upg_virt` : `upg_sub_engine` with this valuation: from the sandwich at the base, the sandwich at `(o, r)`
  against `ψ_V(σ^m(X₁))`.
- `upgARes_of_ot` : `UpgARes M ρ`, given that `ψ_V(σ^m(X₁))` is in standard form for every `m`
  (these are the values of `r` in `M[m + 1]`).
-/
import Ytosk.V3ALbUStep

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The virtual valuation**: `σ^m ∘ τ` on the set `C`, `ρ` elsewhere. -/
noncomputable def nuS (C : Bool → Nat → Prop) (V : T) (ρ τ : Valn) : Nat → Valn
  | 0 => ⟨fun i => if C true i then τ.o i else ρ.o i, fun i => if C false i then τ.v i else ρ.v i⟩
  | m + 1 => ⟨fun i => if C true i then sh V (succ V) ((nuS C V ρ τ m).o i) else ρ.o i,
              fun i => if C false i then shf V (succ V) ((nuS C V ρ τ m).v i) else ρ.v i⟩

section
variable {C : Bool → Nat → Prop} {V : T} {ρ τ : Valn} {i : Nat}

theorem nuS_o_out (h : ¬ C true i) : ∀ m, (nuS C V ρ τ m).o i = ρ.o i
  | 0 => if_neg h
  | _ + 1 => if_neg h

theorem nuS_v_out (h : ¬ C false i) : ∀ m, (nuS C V ρ τ m).v i = ρ.v i
  | 0 => if_neg h
  | _ + 1 => if_neg h

theorem nuS_o_succ (h : C true i) (m : Nat) :
    (nuS C V ρ τ (m + 1)).o i = sh V (succ V) ((nuS C V ρ τ m).o i) := if_pos h

theorem nuS_v_succ (h : C false i) (m : Nat) :
    (nuS C V ρ τ (m + 1)).v i = shf V (succ V) ((nuS C V ρ τ m).v i) := if_pos h

theorem nuS_o_in (h : C true i) : ∀ m, (nuS C V ρ τ m).o i = shIt V (succ V) (τ.o i) m
  | 0 => if_pos h
  | m + 1 => by rw [nuS_o_succ h m, nuS_o_in h m]; rfl

theorem nuS_v_in (h : C false i) : ∀ m, (nuS C V ρ τ m).v i = shfIt V (succ V) (τ.v i) m
  | 0 => if_pos h
  | m + 1 => by rw [nuS_v_succ h m, nuS_v_in h m]; rfl

end

/-- A child with the row-1 entry of a high column is high. -/
theorem highD_child_e1 {M : Mat} {r i j : Nat} (hH : HighD M r i) (hj : par M 0 j = some i)
    (he : entry M 1 j = entry M 1 i) : HighD M r j := by
  have he1i := hH.2.2 i hH.1 (Anc0.refl i) (fun h => hH.2.1 h.symm)
  have hij := par_lt M 0 j i hj
  refine ⟨Anc0.step hj hH.1, by have := hH.1.le; omega, fun q hrq hqj hqr => ?_⟩
  by_cases hqj' : q = j
  · rw [hqj', he]; exact he1i
  · exact hH.2.2 q hrq (anc0_par hqj hqj' hj) hqr

theorem shIt_single {V V' t : T} (h : ∃ s y, t = psi s y z) : ∀ m, ∃ s y, shIt V V' t m = psi s y z
  | 0 => h
  | m + 1 => by
    obtain ⟨s, y, hs⟩ := shIt_single h m
    show ∃ s y, sh V V' (shIt V V' t m) = psi s y z
    rw [hs]; exact sh_single s y

/-- The chain strictly inside the subtree of `r`. -/
def CU (M : Mat) (r L : Nat) : Bool → Nat → Prop := fun b i =>
  DepX (M.take (r + L)) (r + L - 1) b i ∧ r < i

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
  (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
  (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
  {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
include hM hS I Ctx hz h2 hlen hr hq hux

local notation "τ₀" => drop1 M (r + L) rk
local notation "V₀" => ρ.v r
local notation "Cu" => CU M r L
local notation "νm" => nuS (CU M r L) (ρ.v r) ρ (drop1 M (r + L) rk)
local notation "Xo" => t2X1 M r L (drop1 M (r + L) rk)

/-- **The virtual valuation satisfies the equations of `M` on the chain**, and gives `σ^m(X₁)` at `r`. -/
theorem virt_eqs : ∀ m,
    (∀ i, Cu true i → i ≠ r + L - 1 → (νm m).o i = oRhs M (νm m) i) ∧
    (∀ i, Cu false i → (νm m).v i = vRhs M (νm m) i) ∧
    spArg V₀ z (sumN ((children M r).map (cnt M (νm m) r))) = shIt V₀ (succ V₀) Xo m ∧
    (∀ q ∈ summands (sumN ((children M r).map (cnt M (νm m) r))), ¬ q < Om (succ (succ V₀))) ∧
    isOT (sumN ((children M r).map (cnt M (νm m) r))) = true := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have htP := topP_sv hlen I.z2 I.z1 hr hq hux
  obtain ⟨-, hcntT⟩ := sv_cnt hM hS I hz h2 hlen hr hq hux htP (le_refl 2)
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < M.length by omega) hr
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hrT : r < (M.take (r + L)).length := by omega
  have hVo : isOT V₀ = true := I.good.ot_v r hrM
  have hV'o : isOT (succ V₀) = true := isOT_succ hVo
  have hVV : V₀ < succ V₀ := lt_succ_self _
  -- structure of the subtree
  have hkx : ∀ i, r < i → ∀ c ∈ children M i, c < r + L := by
    intro i hi c hc
    obtain ⟨hcl, hpc⟩ := mem_children_iff.mp hc
    by_contra hcx
    have hce : c = r + L := by omega
    rw [hce, hq] at hpc
    cases hpc; omega
  have hchT : ∀ i, r < i → children (M.take (r + L)) i = children M i := by
    intro i hi
    rw [children_take, List.filter_eq_self]
    intro c hc
    have := hkx i hi c hc
    simp only [decide_eq_true_eq]; exact this
  have hxc : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hq⟩
  have hchr : children M r = children (M.take (r + L)) r ++ [r + L] := by
    rw [children_take]; exact children_split_x hlen hxc
  have hxunc : isUpg M (r + L) = true ∧ topped M (r + L) = true := by
    refine ⟨?_, ?_⟩
    · unfold isUpg
      rw [List.any_eq_true]
      exact ⟨r + L - 1, List.mem_range.mpr (by omega), by simpa using hux⟩
    · unfold topped; rw [children_last hlen]; rfl
  -- the chain
  have hCx : ∀ b i, Cu b i → i < r + L := fun b i h => by
    have := (WfQnL4.depX_rk hR0 (show r + L - 1 < (M.take (r + L)).length by omega) h.1).1
    omega
  have hHigh : ∀ b i, Cu b i → HighD M r i := fun b i h => by
    have h' := chain_high hM hS I Ctx hz h2 hlen hr hq hux (r + L - i) i (le_refl _) h.2 (hCx b i h)
    cases b
    · exact h'.1 h.1
    · exact h'.2 h.1
  have hv_hi : ∀ i, i < r + L → HighD M r i →
      V₀ < (drop1 M (r + L) rk).v i ∧ ∃ m, par M 1 i = some m ∧ V₀ ≤ (drop1 M (r + L) rk).v m ∧ (m = r ∨ HighD M r m) :=
    fun i hi hH => high_v I.e00 I.r01 (show r + L ≤ M.length by omega) hC0 hG0 hR0 hvr i hi hH
  have hoff := off_chain hM hS I Ctx hz h2 hlen hr hq hux
  have hpar_hi : ∀ i, HighD M r i → ∀ p, par M 0 i = some p → p = r ∨ HighD M r p := by
    intro i hH p hp
    by_cases hpr : p = r
    · exact Or.inl hpr
    · exact Or.inr (highD_of_anc hH (anc0_par hH.1 hH.2.1 hp) (Anc0.step hp (Anc0.refl p)) hpr)
  have hfixo : ∀ d, r < d → d < r + L → (∀ p, par M 0 d = some p → p = r ∨ HighD M r p) →
      ¬ Cu true d → sh V₀ (succ V₀) (ρ.o d) = ρ.o d ∧ (drop1 M (r + L) rk).o d = ρ.o d := by
    intro d hrd hdx hp hnd
    have hnD : ¬ DepX (M.take (r + L)) (r + L - 1) true d := fun h => hnd ⟨h, hrd⟩
    have e := (hoff d hdx).1 hnD
    refine ⟨?_, e⟩
    rw [← e]
    exact fix_o hM hS I Ctx hz h2 hlen hr hq hux
      (tvis_of hM hS I Ctx hz h2 hlen hr hq hux hrd hdx hp) hnD
  have hfixv : ∀ d, HighD M r d → d < r + L → d ≠ r + L - 1 → ¬ Cu false d →
      shf V₀ (succ V₀) (ρ.v d) = ρ.v d ∧ (drop1 M (r + L) rk).v d = ρ.v d ∧ V₀ < ρ.v d := by
    intro d hH hdx hne hnd
    have hrd : r < d := by have := hH.1.le; have := hH.2.1; omega
    have hnD : ¬ DepX (M.take (r + L)) (r + L - 1) false d := fun h => hnd ⟨h, hrd⟩
    have e := (hoff d hdx).2 hnD hne
    have hVd := (hv_hi d hdx hH).1
    refine ⟨?_, e, by rw [← e]; exact hVd⟩
    rw [← e]
    exact fix_v hM hS I Ctx hz h2 hlen hr hq hux
      (tvis_of hM hS I Ctx hz h2 hlen hr hq hux hrd hdx (hpar_hi d hH)) hVd hnD hne
  have hnCr : ¬ Cu false r := fun h => by have := h.2; omega
  -- standard form and levels of the virtual values
  have hνo : ∀ m i, i < M.length → isOT ((νm m).o i) = true := by
    intro m i hi
    by_cases h : Cu true i
    · rw [nuS_o_in h]
      exact isOT_shIt hVo hV'o hVV (hG0.ot_o i (by rw [hlT]; exact hCx _ _ h)) m
    · rw [nuS_o_out h]; exact I.good.ot_o i hi
  have hνv : ∀ m i, i < M.length → isOT ((νm m).v i) = true := by
    intro m i hi
    by_cases h : Cu false i
    · rw [nuS_v_in h]
      exact isOT_shfIt hVo hV'o hVV (hG0.ot_v i (by rw [hlT]; exact hCx _ _ h)) m
    · rw [nuS_v_out h]; exact I.good.ot_v i hi
  have hνgt : ∀ m i, Cu false i → V₀ < (νm m).v i := by
    intro m i h
    rw [nuS_v_in h]
    exact lt_shfIt hVo hV'o hVV (hG0.ot_v i (by rw [hlT]; exact hCx _ _ h))
      (hv_hi i (hCx _ _ h) (hHigh _ _ h)).1 m
  have hcnt_ot : ∀ m i d, d < M.length → isOT (cnt M (νm m) i d) = true := by
    intro m i d hd
    rw [cnt_eq_ite]
    split
    · exact hνo m d hd
    · rfl
  -- the last summand of `v` at an upgrade target of the chain
  have hlastk : ∀ k, Cu false k → entry M 2 k ≠ 0 → ∀ m, last ((νm m).v k) ≠ one := by
    intro k hCk he2k m
    rw [nuS_v_in hCk]
    have hkL := hCx _ _ hCk
    have hkT : k < (M.take (r + L)).length := by rw [hlT]; exact hkL
    have hs := hG0.ot_v k hkT
    have hkH := hHigh _ _ hCk
    have hVs := (hv_hi k hkL hkH).1
    induction m with
    | zero =>
      show last ((drop1 M (r + L) rk).v k) ≠ one
      have h1 : entry (M.take (r + L)) 1 k ≠ 0 := by
        rw [entry_take M 1 hkL]
        have := hkH.2.2 k hkH.1 (Anc0.refl k) (fun h => hkH.2.1 h.symm)
        omega
      have h2' : entry (M.take (r + L)) 2 k ≠ 0 := by rw [entry_take M 2 hkL]; exact he2k
      have hl' : ∀ t ∈ (children (M.take (r + L)) k).map (bumpTerm (M.take (r + L)) τ₀ k),
          isOT t = true := fun t ht => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG0 k j
      have hW : isOT (sumN (one :: (children (M.take (r + L)) k).map
          (bumpTerm (M.take (r + L)) τ₀ k))) = true := isOT_sumN _ (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · exact hl' t ht)
      rw [(hC0 k hkT).2]
      unfold vRhs
      rw [if_neg h1, if_neg h2', sf_ot (isOT_add (vOpt_ot hG0 hkT) (isOT_omega hW)),
        last_add_W (omega_psi_form _)]
      exact omega_ne_one (sumN_one_cons_ne_z hl')
    | succ m ih =>
      show last (shf V₀ (succ V₀) (shfIt V₀ (succ V₀) ((drop1 M (r + L) rk).v k) m)) ≠ one
      rw [last_shf hVo hV'o hVV (isOT_shfIt hVo hV'o hVV hs m) (lt_shfIt hVo hV'o hVV hs hVs m)]
      intro h
      apply ih
      apply sh_inj hVo hV'o (le_of_lt hVV) (isOT_last (isOT_shfIt hVo hV'o hVV hs m)) isOT_one
      rw [h, sh_one]
  -- one step of `σ` on a counted child
  have hcnt_step : ∀ m i, (i = r ∨ HighD M r i) → ∀ d ∈ children M i,
      cnt M (νm (m + 1)) i d = sh V₀ (succ V₀) (cnt M (νm m) i d) := by
    intro m i hi d hd
    rw [cnt_eq_ite, cnt_eq_ite]
    by_cases hc : Counted M i d
    · rw [if_pos hc, if_pos hc]
      by_cases hCd : Cu true d
      · exact nuS_o_succ hCd m
      · rw [nuS_o_out hCd, nuS_o_out hCd]
        have hid := (mem_children hd).1
        have hri : r ≤ i := by
          rcases hi with h | h
          · omega
          · exact h.1.le
        have hdx : d < r + L := by
          by_contra h'
          have hde : d = r + L := by have := (mem_children hd).2; omega
          have hpd := (mem_children_iff.mp hd).2
          rw [hde, hq] at hpd; cases hpd
          rw [hde] at hc; exact hc.2 hxunc
        exact ((hfixo d (by omega) hdx (fun p hp => by
          rw [(mem_children_iff.mp hd).2] at hp; cases hp; exact hi) hCd).1).symm
    · rw [if_neg hc, if_neg hc, sh_z]
  -- the values of the level 0 are those of `τ` from `r` on
  have hν0o : ∀ d, r < d → d < r + L → (νm 0).o d = (drop1 M (r + L) rk).o d := by
    intro d hrd hdx
    by_cases h : Cu true d
    · exact nuS_o_in h 0
    · rw [nuS_o_out h]
      exact ((hoff d hdx).1 (fun h' => h ⟨h', hrd⟩)).symm
  have hν0v : ∀ d, r ≤ d → d < r + L → d ≠ r + L - 1 → (νm 0).v d = (drop1 M (r + L) rk).v d := by
    intro d hrd hdx hne
    by_cases h : Cu false d
    · exact nuS_v_in h 0
    · rw [nuS_v_out h]
      rcases Nat.lt_or_ge r d with hrd' | hrd'
      · exact ((hoff d hdx).2 (fun h' => h ⟨h', hrd'⟩) hne).symm
      · have hde : d = r := by omega
        rw [hde]; exact hvr.symm
  have hch := (sv_children_ctxV3 hM hS I Ctx hlen hr hq hux hC0).2.2
  intro m
  induction m with
  | zero =>
    refine ⟨fun i hCi hne => ?_, fun i hCi => ?_, ?_⟩
    · -- the `o` equation at the level 0
      have hiL := hCx _ _ hCi
      have hir := hCi.2
      have hiT : i < (M.take (r + L)).length := by rw [hlT]; exact hiL
      rw [nuS_o_in hCi 0]
      show (drop1 M (r + L) rk).o i = oRhs M (νm 0) i
      rw [(hC0 i hiT).1]
      unfold oRhs
      rw [hchT i hir, hν0v i (by omega) hiL hne]
      congr 3
      apply List.map_congr_left
      intro c hc
      have hcL := hkx i hir c hc
      have hic := (mem_children hc).1
      exact cnt_eq_of (hcntT i c hiL hcL) (hν0o c (by omega) hcL).symm
    · -- the `v` equation at the level 0
      have hiL := hCx _ _ hCi
      have hir := hCi.2
      have hiT : i < (M.take (r + L)).length := by rw [hlT]; exact hiL
      have hix : i < r + L - 1 := by
        rcases Nat.lt_or_ge i (r + L - 1) with h | h
        · exact h
        · exfalso
          have hie : i = r + L - 1 := by omega
          rw [hie] at hCi; exact hnvx hCi.1
      obtain ⟨h1T, hpd, hcase⟩ :=
        dv_shape hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT hix hCi.1
      rw [nuS_v_in hCi 0]
      show (drop1 M (r + L) rk).v i = vRhs M (νm 0) i
      rw [(hC0 i hiT).2]
      apply vRhs_eq_of (entry_take M 1 hiL) (entry_take M 2 hiL)
      · intro h1
        rw [par_take M 1 i hiL]
        obtain ⟨_, p, hp, _, hpr⟩ := hv_hi i hiL (hHigh _ _ hCi)
        have hpi := par_lt M 1 i p hp
        have hrp : r ≤ p := by
          rcases hpr with h | h
          · omega
          · exact h.1.le
        rw [hp]
        show (drop1 M (r + L) rk).v p = (νm 0).v p
        exact (hν0v p hrp (by omega) (by omega)).symm
      · intro h1 h2'
        rcases hcase with ⟨h2T, huT, hk, hkd⟩ | ⟨h2T, _⟩
        · rw [huT]
          rw [upg_take M (show i + 1 < r + L by omega)] at huT
          rw [huT]
          show some (last ((drop1 M (r + L) rk).v (i + 1))) = some (last ((νm 0).v (i + 1)))
          rw [hν0v (i + 1) (by omega) (by omega) (by omega)]
        · rw [entry_take M 2 hiL] at h2T; exact absurd h2' h2T
      · intro h1 h2'
        rw [hchT i hir]
        congr 2
        apply List.map_congr_left
        intro j hj
        have hjL := hkx i hir j hj
        have hij := (mem_children hj).1
        apply bumpTerm_eq_of
        · rw [col_take M hjL, bump_take M hiL]
        · intro _
          rw [hchT j (by omega)]
          apply List.map_congr_left
          intro k hk
          have hkL := hkx j (by omega) k hk
          have hjk := (mem_children hk).1
          exact (hν0o k (by omega) hkL).symm
    · -- the argument of `r` at the level 0
      have hl0 : (children M r).map (cnt M (νm 0) r) =
          (children (M.take (r + L)) r).map (cnt (M.take (r + L)) τ₀ r) ++ [z] := by
        rw [hchr, List.map_append, List.map_singleton, cnt_unc _ (Or.inr hxunc)]
        congr 1
        apply List.map_congr_left
        intro c hc
        have hcT := mem_children hc
        have hcL : c < r + L := by have := hcT.2; omega
        exact (cnt_eq_of (hcntT r c hrx hcL) (hν0o c hcT.1 hcL).symm).symm
      have hlT' : ∀ t ∈ (children (M.take (r + L)) r).map (cnt (M.take (r + L)) τ₀ r),
          isOT t = true := fun t ht => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
        rw [cnt_eq_ite]
        split
        · exact hG0.ot_o c (mem_children hc).2
        · rfl
      have hS0 : sumN ((children M r).map (cnt M (νm 0) r)) =
          sumN ((CL (M.take (r + L)) r).map (drop1 M (r + L) rk).o) := by
        rw [hl0, sumN_snoc_z hlT', sumN_nzs hlT']
        show sumN (cvals (M.take (r + L)) τ₀ r) = _
        rw [cvals_eq_map hC0 hG0 r]
      refine ⟨?_, ?_, ?_⟩
      · rw [hS0]
        show spArg V₀ z (sumN ((CL (M.take (r + L)) r).map (drop1 M (r + L) rk).o)) = Xo
        unfold t2X1
        rw [hvr]
      · rw [hS0]
        intro q hq hlt
        have hsing : ∀ t ∈ (CL (M.take (r + L)) r).map (drop1 M (r + L) rk).o, Single t := fun t ht => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
          exact single_o hC0 hG0 (mem_children (cl_mem_children hd)).2
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (summands_sumN_sub hsing q hq)
        have hdc := cl_mem_children hd
        have hdT := (mem_children hdc).2
        have hlt' := hch d hdc
        obtain ⟨y, hy⟩ := o_psi_sub hC0 hdT
        rw [sf_ot (hG0.ot_v d hdT)] at hy
        rw [hy, Om] at hlt
        rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
        · exact lt_irrefl' _ (lt_of_lt_of_le h (succ_le_of_lt hlt'))
        · exact not_lt_z _ h
      · rw [hS0]
        exact isOT_sumN _ (fun t ht => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
          exact hG0.ot_o d (mem_children (cl_mem_children hd)).2)
  | succ m ih =>
    obtain ⟨iho, ihv, hsp, hq0, hS0⟩ := ih
    refine ⟨fun i hCi hne => ?_, fun i hCi => ?_, ?_⟩
    · -- the `o` equation
      have hH := hHigh _ _ hCi
      have hiL := hCx _ _ hCi
      rw [nuS_o_succ hCi m, iho i hCi hne]
      symm
      apply oRhs_sh hVo hV'o hVV
      · by_cases hCv : Cu false i
        · exact nuS_v_succ hCv m
        · rw [nuS_v_out hCv, nuS_v_out hCv]; exact ((hfixv i hH hiL hne hCv).1).symm
      · by_cases hCv : Cu false i
        · exact hνgt m i hCv
        · rw [nuS_v_out hCv]; exact (hfixv i hH hiL hne hCv).2.2
      · exact hνv m i (by omega)
      · exact hcnt_step m i (Or.inr hH)
      · intro d hd; exact hcnt_ot m i d (mem_children hd).2
    · -- the `v` equation
      have hH := hHigh _ _ hCi
      have hiL := hCx _ _ hCi
      have hir := hCi.2
      have hix : i < r + L - 1 := by
        rcases Nat.lt_or_ge i (r + L - 1) with h | h
        · exact h
        · exfalso
          have hie : i = r + L - 1 := by omega
          rw [hie] at hCi; exact hnvx hCi.1
      obtain ⟨h1, hpd, hcase⟩ :=
        dv_shape hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT hix hCi.1
      rw [entry_take M 1 hiL] at h1
      obtain ⟨_, p, hp, hVp, hpr⟩ := hv_hi i hiL hH
      have hpi := par_lt M 1 i p hp
      have hpnD : ¬ Cu false p := fun h => hpd p (by rw [par_take M 1 i hiL]; exact hp) h.1
      have hpval : ∀ m', vOpt (νm m') (par M 1 i) = ρ.v p := fun m' => by
        rw [hp]; exact nuS_v_out hpnD m'
      have hpA : isOT (vOpt (νm m) (par M 1 i)) = true := by
        rw [hpval m]; exact I.good.ot_v p (by omega)
      have hVA : V₀ ≤ vOpt (νm m) (par M 1 i) := by
        rw [hpval m]
        rcases hpr with h | h
        · rw [h]
        · exact le_of_lt (hfixv p h (by omega) (by omega) hpnD).2.2
      have habs : ∀ W, (∃ a b, W = psi a b z ∧ W ≠ one) →
          add (vOpt (νm (m + 1)) (par M 1 i)) W =
            add (shf V₀ (succ V₀) (vOpt (νm m) (par M 1 i))) W := by
        intro W hW
        rw [hpval (m + 1), hpval m]
        rcases hpr with h | h
        · rw [h, shf_self]; exact (add_succ_absorb hVo hW).symm
        · rw [(hfixv p h (by omega) (by omega) hpnD).1]
      rw [nuS_v_succ hCi m, ihv i hCi]
      symm
      rcases hcase with ⟨h2', hu, hk, hkd⟩ | ⟨h2', Lc, K, j, k, hch', hjb, hchj, hkd, hKnd, hLnd⟩
      · rw [entry_take M 2 hiL] at h2'
        rw [upg_take M (show i + 1 < r + L by omega)] at hu
        have hCk : Cu false (i + 1) := ⟨hkd, by omega⟩
        have he2k : entry M 2 (i + 1) ≠ 0 := by
          obtain ⟨m', _, _, hcol, _⟩ := upg_spec hu
          have := e2_of_col hcol; omega
        apply vRhs_sh_upg hVo hV'o hVV h1 h2' hu hpA hVA (hνv m (i + 1) (by omega))
          (hνgt m (i + 1) hCk) (nuS_v_succ hCk m)
        apply habs
        have hne : (νm (m + 1)).v (i + 1) ≠ z := by
          intro h0
          have := hνgt (m + 1) (i + 1) hCk
          rw [h0] at this; exact not_lt_z _ this
        obtain ⟨st, u, hl⟩ := last_psi_form hne
        exact ⟨st, u, hl, hlastk (i + 1) hCk he2k (m + 1)⟩
      · rw [entry_take M 2 hiL] at h2'
        apply vRhs_sh_bump hVo hV'o hVV h1 h2' hpA hVA
        · intro j' hj'
          exact isOT_bumpTerm_of (fun c hc => hνo m c hc) i j'
        · intro j' hj'
          apply bumpTerm_sh hVo hV'o hVV
          · intro _ k' hk'; exact hνo m k' (mem_children hk').2
          · intro hjb' k' hk'
            by_cases hCk : Cu true k'
            · exact nuS_o_succ hCk m
            · rw [nuS_o_out hCk, nuS_o_out hCk]
              have hj'i := (mem_children hj').1
              have hk'j := (mem_children hk').1
              have hj'L : j' < r + L := hkx i hir j' hj'
              have hk'L : k' < r + L := hkx j' (by omega) k' hk'
              have hj'H : HighD M r j' := highD_child_e1 hH (mem_children_iff.mp hj').2
                (e1_of_col (show col M j' = (entry M 0 i + 1, entry M 1 i, 1) from hjb'))
              exact ((hfixo k' (by omega) hk'L (fun p hp => by
                rw [(mem_children_iff.mp hk').2] at hp; cases hp; exact Or.inr hj'H) hCk).1).symm
        · exact habs
    · -- the argument of `r`
      have hl : ∀ t ∈ (children M r).map (cnt M (νm m) r), isOT t = true := fun t ht => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hcnt_ot m r d (mem_children hd).2
      have hS' : sumN ((children M r).map (cnt M (νm (m + 1)) r)) =
          sh V₀ (succ V₀) (sumN ((children M r).map (cnt M (νm m) r))) := by
        rw [sh_sumN hVo hV'o hVV hl, List.map_map]
        congr 1
        apply List.map_congr_left
        intro d hd
        exact hcnt_step m r (Or.inl rfl) d hd
      have hVw : V₀ < succ (succ V₀) := lt_trans hVV (lt_succ_self _)
      have hq' := summands_sh_ge hVo hV'o hVV hVw _ hS0 hq0
      have hlev : ∀ q ∈ summands (sumN ((children M r).map (cnt M (νm m) r))), lev q ≠ V₀ := by
        intro q hq1 hl0
        obtain ⟨a, y, rfl⟩ := G.mem_summands_form hq1
        simp only [lev_psi] at hl0
        rw [hl0] at hq1
        exact hq0 _ hq1 (psi_lt_psi_z_iff.mpr (Or.inl hVw))
      refine ⟨?_, ?_, ?_⟩
      · rw [hS', spArg_lev hVV _ z hq']
        have h := sh_spArg hVo hV'o hVV hVo (le_refl V₀) (b := z) rfl hS0 (Or.inr hlev)
        rw [shf_self, sh_z] at h
        rw [h, hsp]; rfl
      · rw [hS']; exact hq'
      · rw [hS']; exact isOT_sh hVo hV'o hVV hS0

end

/-- A valuation with the `o` value at one column replaced. -/
def nuR (ν : Valn) (r : Nat) (t : T) : Valn := ⟨fun i => if i = r then t else ν.o i, ν.v⟩

theorem nuR_o_r (ν : Valn) (r : Nat) (t : T) : (nuR ν r t).o r = t := if_pos rfl

theorem nuR_o_ne (ν : Valn) {r i : Nat} (t : T) (h : i ≠ r) : (nuR ν r t).o i = ν.o i := if_neg h

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
  (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
  (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
  {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
include hM hS I Ctx hz h2 hlen hr hq hux

local notation "τ₀" => drop1 M (r + L) rk
local notation "V₀" => ρ.v r
local notation "Cu" => CU M r L
local notation "νm" => nuS (CU M r L) (ρ.v r) ρ (drop1 M (r + L) rk)
local notation "Xo" => t2X1 M r L (drop1 M (r + L) rk)

/-- **The engine with the virtual valuation**: from the sandwich at the base `(o, x − 1)` against
`Ω_{V + m + 1}`, the sandwich at `(o, r)` against `ψ_V(σ^m(X₁))`. -/
theorem upg_virt (hOTr : ∀ m, isOT (psi V₀ (shIt V₀ (succ V₀) Xo m) z) = true) (m : Nat) {η : T}
    (hBase : RO η (ρ.o (r + L - 1)) (psi (addN V₀ (m + 1)) z z)) :
    RO η (ρ.o r) (psi V₀ (shIt V₀ (succ V₀) Xo m) z) := by
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  obtain ⟨heo, hev, hsp, hq0, hS0⟩ := virt_eqs hM hS I Ctx hz h2 hlen hr hq hux m
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hVo : isOT V₀ = true := I.good.ot_v r hrM
  have hV'o : isOT (succ V₀) = true := isOT_succ hVo
  have hVV : V₀ < succ V₀ := lt_succ_self _
  have hAx1 : Anc0 M r (r + L - 1) := anc_between hA (r + L - 1) (by omega) (by omega)
  have hDr : DepX (M.take (r + L)) (r + L - 1) true r :=
    dep_anc_x ST.uat ST.z2 ST.r12 ST.bumpE2 hxT he2T (WfTerm.anc0_take hAx1 (by omega))
  have hnCr : ¬ Cu false r := fun h => by have := h.2; omega
  -- the value at `r`
  have hor : oRhs M (νm m) r = psi V₀ (shIt V₀ (succ V₀) Xo m) z := by
    unfold oRhs
    rw [nuS_v_out hnCr m, sf_psi_spArg hVo hS0, hsp]
  -- the base value
  have hx1C : Cu true (r + L - 1) := ⟨DepX.leaf, by omega⟩
  have hτx : (drop1 M (r + L) rk).o (r + L - 1) = psi (succ V₀) z z := by
    have hxT' : r + L - 1 < (M.take (r + L)).length := by omega
    rw [(hC0 _ hxT').1, WfQrL10.oRhs_sub (fun d hd => by rw [children_last hxT] at hd; simp at hd),
      sv_last_v hM hS I Ctx hlen hr hq hux hC0, sf_ot (WfQrL10.isOT_om hV'o)]
  have hbv : ∀ j, shIt V₀ (succ V₀) (psi (succ V₀) z z) j = psi (addN V₀ (j + 1)) z z := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show sh V₀ (succ V₀) (shIt V₀ (succ V₀) (psi (succ V₀) z z) j) = _
      rw [ih, sh_psi_gt (lt_addN (by omega)), sh_z, shf_addN hVo (by omega)]
  have hνx : (nuR (νm m) r (oRhs M (νm m) r)).o (r + L - 1) = psi (addN V₀ (m + 1)) z z := by
    rw [nuR_o_ne _ _ (Ne.symm hrx1), nuS_o_in hx1C, hτx, hbv]
  have key := upg_sub_engine hM hS I Ctx hz h2 hlen hr hq hux
    (ν := nuR (νm m) r (oRhs M (νm m) r)) (η := η)
    (by
      intro i hi hnD
      have hir : i ≠ r := fun h => hnD (Or.inl ⟨h ▸ hDr, by omega, by omega⟩)
      rw [nuR_o_ne _ _ hir]
      exact nuS_o_out (fun h => hnD (Or.inl ⟨h.1, by have := h.2; omega, hi⟩)) m)
    (by
      intro i hi hnD
      exact nuS_v_out (fun h => hnD (Or.inl ⟨h.1, by have := h.2; omega, hi⟩)) m)
    (by rw [hνx]; exact hBase)
    (by intro s _; exact ⟨_, hνx⟩)
    (by
      intro i hE hne
      by_cases hir : i = r
      · rw [hir, nuR_o_r]
        apply oRhs_congr (by rfl)
        intro c hc _ _
        exact (nuR_o_ne _ _ (by have := (mem_children hc).1; omega)).symm
      · have hCi : Cu true i := ⟨hE.1, by have := hE.2.1; omega⟩
        rw [nuR_o_ne _ _ hir, heo i hCi hne]
        apply oRhs_congr (by rfl)
        intro c hc _ _
        exact (nuR_o_ne _ _ (by have := (mem_children hc).1; have := hE.2.1; omega)).symm)
    (by
      intro i hE
      have hir : i ≠ r := fun h => by rw [h] at hE; exact hnvr hE.1
      have hCi : Cu false i := ⟨hE.1, by have := hE.2.1; omega⟩
      show (νm m).v i = vRhs M (nuR (νm m) r (oRhs M (νm m) r)) i
      rw [hev i hCi]
      apply vRhs_congr
      · intro _ _ _; rfl
      · intro _ _ _ _; rfl
      · intro j hj _ _ _ k hk
        exact (nuR_o_ne _ _ (by
          have := (mem_children hj).1; have := (mem_children hk).1; have := hE.2.1; omega)).symm)
    (by
      intro i hE
      by_cases hir : i = r
      · rw [hir, nuR_o_r, hor]; exact ⟨hOTr m, _, _, rfl⟩
      · have hCi : Cu true i := ⟨hE.1, by have := hE.2.1; omega⟩
        rw [nuR_o_ne _ _ hir, nuS_o_in hCi]
        have hiT : i < (M.take (r + L)).length := by rw [hlT]; exact hE.2.2
        obtain ⟨hot, hform⟩ := single_o hC0 hG0 hiT
        exact ⟨isOT_shIt hVo hV'o hVV hot m, shIt_single hform m⟩)
    (by
      intro i hE
      have hir : i ≠ r := fun h => by rw [h] at hE; exact hnvr hE.1
      have hCi : Cu false i := ⟨hE.1, by have := hE.2.1; omega⟩
      show isOT ((νm m).v i) = true
      rw [nuS_v_in hCi]
      exact isOT_shfIt hVo hV'o hVV (hG0.ot_v i (by rw [hlT]; exact hE.2.2)) m)
  rwa [nuR_o_r, hor] at key

/-- **The residual of the class upg at one frame**, given the standard form of the values `ψ_V(σ^m(X₁))`. -/
theorem upgARes_of_ot (hOTr : ∀ m, isOT (psi V₀ (shIt V₀ (succ V₀) Xo m) z) = true)
    {X : T} (hoX : ρ.o r = psi V₀ X z) :
    X ≠ z ∧ isSucc X = false ∧ ∀ k, fsD X (natT k) ≤ shIt V₀ (succ V₀) Xo k := by
  obtain ⟨hX', hJ⟩ := sInvXJ_std hM hS
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hrT : r < (M.take (r + L)).length := by omega
  have hVo : isOT V₀ = true := I.good.ot_v r hrM
  have hV'o : isOT (succ V₀) = true := isOT_succ hVo
  have hVV : V₀ < succ V₀ := lt_succ_self _
  obtain ⟨he2r, h1lt⟩ := par2_facts hX'.z2 (show r + L < M.length by omega) hr
  obtain ⟨hp1x, he1l, he2l⟩ := sv_last_facts I hlen hr hux
  have hxl : r + L - 1 < M.length := by omega
  -- the old values at `x − 1`
  have hvx : ρ.v (r + L - 1) = add V₀ (psi z one z) := by
    rw [(I.cons _ hxl).2]
    unfold vRhs
    rw [if_neg he1l, if_pos he2l, hux, hp1x]
    show sf (add (ρ.v r) (last (ρ.v (r + L)))) = _
    have hvxx := v_x_qr I hlen hr
    rw [hvxx, last_add_single, sf_ot]
    rw [← hvxx]; exact I.good.ot_v (r + L) (by omega)
  have hox : ρ.o (r + L - 1) = psi (ρ.v (r + L - 1)) z z := by
    rw [(I.cons _ hxl).1, WfQrL10.oRhs_sub (fun d hd => by
      exfalso
      have hd1 := (mem_children hd).1
      have hd2 := (mem_children hd).2
      have hde : d = r + L := by omega
      have hpd := (mem_children_iff.mp hd).2
      rw [hde, hq] at hpd
      have := Option.some.inj hpd
      omega), sf_ot (WfQrL10.isOT_om (I.good.ot_v _ hxl))]
  have hvxne : ρ.v (r + L - 1) ≠ z := by
    rw [hvx]; intro h0
    have := last_add_single (s := z) (y := one) V₀
    rw [h0] at this; simp [last] at this
  have hvxs : isSucc (ρ.v (r + L - 1)) = false := by
    rw [hvx]; unfold isSucc; rw [last_add_single]; rfl
  have hOTaddN : ∀ j, isOT (addN V₀ (j + 1)) = true := by
    intro j
    induction j with
    | zero => exact hV'o
    | succ j ih =>
      rw [← shf_addN hVo (show 1 ≤ j + 1 by omega)]
      exact isOT_shf hVo hV'o hVV ih
  -- the sandwich at the base
  have hbase : ∀ k m, k ≤ m + 1 →
      RO (natT k) (ρ.o (r + L - 1)) (psi (addN V₀ (m + 1)) z z) := by
    intro k m hkm
    have hfs : fsD (ρ.o (r + L - 1)) (natT k) = psi (fsD (ρ.v (r + L - 1)) (natT k)) z z := by
      rw [hox]; exact fsD_sub hvxne hvxs
    have hle : fsD (ρ.v (r + L - 1)) (natT k) ≤ addN V₀ k := by
      rw [hvx]; exact fsD_add_w_le V₀ k
    refine ⟨ρ.v (r + L - 1), z, addN V₀ (m + 1), z, hox, rfl, I.good.ot_o _ hxl,
      WfQrL10.isOT_om (hOTaddN m), rfl, ?_, ?_, ?_, ?_⟩
    · rw [hox]; intro h1; unfold one at h1; exact hvxne (T.psi.inj h1).1
    · rw [hfs]; exact le_psi_sub (le_trans hle (addN_le hkm))
    · rw [hox, hvx]; exact le_psi_sub (le_of_lt (app_natT_lt_add_w V₀ (m + 1)))
    · rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · right
        rw [hfs, psi_lt_psi_z_iff]
        left
        rw [hk0] at hle ⊢
        have h0 : addN V₀ 0 = V₀ := by unfold addN; exact app_z_right V₀
        rw [h0] at hle
        exact lt_of_le_of_lt hle (lt_addN (by omega))
      · left
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact natT_succ_ne_z j
  have hXz : X ≠ z := by
    have h1 := o_cl_eq I.cons I.good hrM
    rw [hoX] at h1
    have hXe := (T.psi.inj h1).2.1
    have hne := rcl_sv hlen hq hr hux I.z2 I.z1 I.r0p I.uat I.be he2r
    have := arg_lt_of_cl I.cons I.good hrM hne
    rw [← hXe] at this
    intro h0; rw [h0] at this; exact lt_irrefl' _ this
  have hro0 := upg_virt hM hS I Ctx hz h2 hlen hr hq hux hOTr 0 (hbase 0 0 (by omega))
  have hXs : isSucc X = false := by
    obtain ⟨s, y, s', y', hs, _, _, _, hys, _⟩ := hro0
    rw [hoX] at hs
    rw [(T.psi.inj hs).2.1]; exact hys
  refine ⟨hXz, hXs, fun k => ?_⟩
  have hX1 : isOT Xo = true := by
    have := hG0.ot_o r hrT
    rw [o_cl_eq hC0 hG0 hrT] at this
    exact isOT_arg this
  have hfin : ∀ k m, k ≤ m + 1 → fsD X (natT k) ≤ shIt V₀ (succ V₀) Xo m := by
    intro k m hkm
    have h := ALbE.ro_lb (upg_virt hM hS I Ctx hz h2 hlen hr hq hux hOTr m (hbase k m hkm))
    rw [hoX, fsD_psi hXz hXs] at h
    rcases psi_z_le_iff.mp h with h' | ⟨_, h'⟩
    · exact absurd h' (lt_irrefl' _)
    · exact h'
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0]; exact hfin 0 0 (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine le_trans (hfin (j + 1) j (le_refl _)) ?_
    show shIt V₀ (succ V₀) Xo j ≤ sh V₀ (succ V₀) (shIt V₀ (succ V₀) Xo j)
    exact le_sh hVo hV'o (le_of_lt hVV) (isOT_shIt hVo hV'o hVV hX1 j)

end

end Ytosk.ALbU

#print axioms Ytosk.ALbU.virt_eqs
#print axioms Ytosk.ALbU.upg_virt
#print axioms Ytosk.ALbU.upgARes_of_ot
