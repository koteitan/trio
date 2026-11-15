/-
**V3ADrDrop: the inputs of the drop lemma (`HDropInputsV3`) from four narrower residuals (agent Dr, 2026-11-16).**

`HDropInputsV3` (V3DropV3.lean) has five inputs: `hard`, `vst`, `ws`, `ab`, `ua`.
- `vst` (`VSmallNew`) is proved here: it follows from the drop conclusion `PV2` at the child and `VSmallF` of `M`
  (`comps_small_of_lhd`, `vsmallNew_at`). Inside the induction of the drop lemma `PV2` at the child is available, so the
  induction (`po_of_hardI`, `pv_of_hardWI`, `drop_all_hardWI`: copies of `po_of_hard2`, `pv_of_hardW2`, `drop_all_hardW2` of
  WfDrE1.lean) no longer takes `VSmallNew`.
- `hard` (`HardArg`) is needed only in its inductive form `HardArgI`: with `v′(i) = v(i)` and the drop conclusion
  `PO`, `PV2` at the child `cs` and at every column whose `o` call has a smaller rank than the `o` call of `i`.
- `ws`: its first part is needed only for a weak source `k` with `k + 1 < x` and without a counted child (`BumpWeakShapeD`,
  `shape_at`, `shapeI_of_D`; the case `k = x − 1` is proved by `upgBad_of_weak_last`); its second
  part `WeakCS2` follows from the drop conclusion (`weakCS2_of_drop`); the induction needs it only at a
  bump-type column (`WeakCSBump`) and at an upgrade source whose target changes weakly without `CS` (`WeakCSUpg`). The bump
  frame `g_levelBI`, `bump_relBI`, `bump_dropBI` is a copy of `g_levelB2`, `bump_relB2`, `bump_dropB2` of WfSdP2.lean.
- `hDropInputsV3_of_I : HDropInputsI → HDropInputsV3`, where `HDropInputsI` has the inputs `HardArgI`, the shape of `ws`,
  `WeakCSBump`, `WeakCSUpg`, `ab`, `ua`.
- `ua` is needed only for the canonical last term `W = bumpW M ρ k` (`UpgAbsC`, `ua_of_upgAbsC`), and only when neither `W` nor
  `v(P_1(x − 1))` is below `ε_0` and `v(P_1(x − 1))` is not a prefix of `v(P_0(x − 1))` (`UpgAbsE`, `upgAbsC_of_E`). Below `ε_0` a standard term has `CS` (`cs_of_lt_E0`), which removes these
  instances from `WeakCSBump`.
- `ab` is proved at a column that has `x` as a bump child and whose earlier bump terms do not change (`bumpAbs_lost`),
  and when the bump term is below `ε_0`; the residual is `BumpAbsR`.
- `hard_descent`, `hard_descent2`: `HardArgI` follows from its gap form `HardGapI` (only the components that are not components
  at the level `s`, lie above the old child `ψ_s(y)` and above the state `B` before `cs`, have a head subscript above `s`
  and are at most `H s y`; `hard_main` removes the components of a top-level subscript of `y′` that is `⊴` the subscript at the same place of `y`,
  `hard_prefix` those of a common prefix, `hard_arg` those in the argument of a summand with the same subscript in `y′` and
  `y`, unless a component of the new argument lies above it and at most at the old argument, `hard_first` those of a
  top-level summand of `y′` that is `⊴` the summand at the same place of `y`).
- `hDropInputsV3_of_parts : HHardGap → HBumpWeakSrc → HBumpAbs → HUpgAbsC → HDropInputsV3`: the four residuals, one per input.
  `parts_of_hDropInputsV3` is the converse: the residuals are not stronger than the original inputs.
-/
import Ytosk.V3DropV3
import Ytosk.V3OmegaComps
import Ytosk.V3T2UpgAbs
import Ytosk.V3T2Q

namespace Ytosk.ADr
open T Ytosk Ytosk.V3Main Ytosk.WfExQ1

set_option linter.unusedSectionVars false

/-- **Components of a `◁`-smaller subscript.** If `v′ ◁ v`, `v′` is standard, and every component of `v` at the level
`a` is at most `Ω_v` or at most `B`, then every component of `v′` at the level `a` is at most `Ω_{v′}` or at most `B`.
(Descent on the size: a bad component `g = ψ_e(b) + c` has `v′ < e`; if `e ≤ v`, `◁` at `c = e` gives a component of
`e`, hence a smaller bad component of `v′`; if `v < e`, `◁` at `c = v` contradicts the bound of `v`.) -/
theorem comps_small_of_lhd {a v' v B : T} (hot : isOT v' = true) (hl : Lhd z v' v)
    (hfr : ∀ g ∈ comps a v, g ≤ psi v z z ∨ g ≤ B) :
    ∀ g ∈ comps a v', g ≤ psi v' z z ∨ g ≤ B := by
  have key : ∀ n, ∀ g ∈ comps a v', size g ≤ n → g ≤ psi v' z z ∨ g ≤ B := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro g hg hn
      by_contra hbad
      rw [not_or] at hbad
      obtain ⟨hb1, hb2⟩ := hbad
      have hb1' : psi v' z z < g := not_le.mp hb1
      have hb2' : B < g := not_le.mp hb2
      cases g with
      | z => exact hb1 (z_le _)
      | psi e b c =>
        have hsz : size (psi e b c) < size v' := size_comps hg
        have hev : v' < e := by
          rcases psi_lt_psi.mp hb1' with h | ⟨h, _⟩ | ⟨h, _, _⟩
          · exact h
          · exfalso; subst h; simp only [size] at hsz; omega
          · exfalso; subst h; simp only [size] at hsz; omega
        by_cases hle : e ≤ v
        · obtain ⟨d, hd, hgd⟩ := hl.2 a e hev hle (psi e b c) hg
          simp only [Gc, comps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with hd | hd
          · have hea : ¬ lt e a = true := by
              intro hea
              have hnil : comps a v' = [] := by
                by_cases hz : v' = z
                · subst hz; rfl
                · exact OmegaComps.comps_nil_above_head hot
                    (lt_trans (lev_lt_of_ne_z hz) (lt_trans hev hea))
              rw [hnil] at hg; simp at hg
            have hdg : d ∈ comps a (psi e b c) := by
              simp only [comps, if_neg hea, List.mem_append, List.mem_cons]
              exact Or.inl (Or.inr (Or.inr hd))
            have hdv : d ∈ comps a v' := comps_trans hg d hdg
            have hsd : size d < size (psi e b c) := size_comps hdg
            rcases ih (size d) (by omega) d hdv (le_refl _) with h | h
            · exact hb1 (le_trans hgd h)
            · exact hb2 (le_trans hgd h)
          · subst hd
            exact absurd (lt_of_lt_of_le (T.z_lt_psi e b c) hgd) (lt_irrefl _)
        · have hve : v < e := not_le.mp hle
          obtain ⟨d, hd, hgd⟩ := hl.2 a v hl.1 (le_refl _) (psi e b c) hg
          simp only [Gc, comps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with hd | hd
          · rcases hfr d hd with h | h
            · have : psi v z z < psi e b c := psi_lt_psi.mpr (Or.inl hve)
              exact absurd (lt_of_lt_of_le this (le_trans hgd h)) (lt_irrefl _)
            · exact hb2 (le_trans hgd h)
          · subst hd
            exact absurd (lt_of_lt_of_le (T.z_lt_psi e b c) hgd) (lt_irrefl _)
  exact fun g hg => key (size g) g hg (le_refl _)

/-- **A component of a subscript that changed by `⊴` or did not change.** If `v′ = v` or `v′ ◁ v`, every component of
the old subscript `v` at the level `a` is at most `Ω_v` or at most `B`, and `Ω_{v′}` and `B` are at most `X`, then every
component of `v′` at the level `a` is at most `X`. (Measured: most of the open components of `hard-gap` are components of
such a subscript, with `X = H s y′`.) -/
theorem comps_le_of_lhdE {a v' v B X : T} (hot : isOT v' = true) (hl : LhdE v' v)
    (hfr : ∀ g ∈ comps a v, g ≤ psi v z z ∨ g ≤ B) (hΩ : psi v' z z ≤ X) (hB : B ≤ X) :
    ∀ g ∈ comps a v', g ≤ X := by
  intro g hg
  have h : g ≤ psi v' z z ∨ g ≤ B := by
    rcases hl with rfl | hl
    · exact hfr g hg
    · exact comps_small_of_lhd hot hl hfr g hg
  exact h.elim (fun h => le_trans h hΩ) (fun h => le_trans h hB)

/-- **`VSmallNew` at one frame, from the drop conclusion at the child.** -/
theorem vsmallNew_at {M : Mat} {ρ ρ' : Valn} {i cs : Nat} {B : T}
    (hvi : isOT (ρ.v i) = true) (hpar : par M 0 cs = some i)
    (hPV : PV2 M ρ ρ' cs) (hne : ρ'.v cs ≠ ρ.v cs)
    (hfr : ∀ g ∈ comps (ρ.v i) (ρ.v cs), g ≤ psi (ρ.v cs) z z ∨ g ≤ B) :
    ∀ g ∈ comps (ρ.v i) (ρ'.v cs), g ≤ psi (ρ'.v cs) z z ∨ g ≤ B := by
  rcases hPV.1 with h | ⟨hW, hWC, _⟩
  · rcases h with h | h
    · exact absurd h hne
    · exact comps_small_of_lhd hPV.2 h hfr
  · have h2 := hWC.wcs2 hW.2.1 hpar
    intro g hg
    rcases h2 (ρ.v i) (T.lt_irrefl' _) g hg with h | ⟨d, hd, _⟩
    · exact Or.inl h
    · rw [Ytosk.comps_self_nil hvi] at hd; simp at hd


/-- **The inductive form of `HardArg`**: the same statement with `v′(i) = v(i)`, the drop conclusion at the child
`cs` (`PO`, `PV2`), and the drop conclusion at every column whose `o` call has a smaller rank than the `o` call of `i`
(every call that `o(i)` depends on) as premises. This is what the induction of the drop lemma can supply. -/
def HardArgI (M : Mat) (x : Nat) (ρ ρ' : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ i, i < x → ∀ (Lc : List Nat) (cs : Nat), CL (M.take x) i = Lc ++ [cs] →
    ρ'.v i = ρ.v i → PO ρ ρ' cs → PV2 M ρ ρ' cs →
    (∀ c, c < x → rk true c < rk true i → PO ρ ρ' c ∧ PV2 M ρ ρ' c) → ∀ s y' y,
    ρ'.o cs = psi s y' z → ρ.o cs = psi s y z → lt (ρ.v i) s = true →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧ lt (psi (ρ.v i) z z) (psi s y' z) = true) →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true) →
    (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1 →
    ∀ g ∈ comps (ρ.v i) y', g ≤ H s y'

theorem HardArg.toI {M : Mat} {x : Nat} {ρ ρ' : Valn} (h : HardArg M x ρ ρ') (rk : Bool → Nat → Nat) :
    HardArgI M x ρ ρ' rk :=
  fun i hi Lc cs hcl _ _ _ _ => h i hi Lc cs hcl

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
  (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ)
  (hHard : HardArgI M x ρ ρ' rk)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard

/-- **One `o` step of the drop.** -/
theorem po_of_hardI {i : Nat} (hi : i < x) (hv : PV2 M ρ ρ' i)
    (hch : ∀ c ∈ children (M.take x) i, Counted (M.take x) i c → PO ρ ρ' c ∧ PV2 M ρ ρ' c)
    (hlow : ∀ c, c < x → rk true c < rk true i → PO ρ ρ' c ∧ PV2 M ρ ρ' c) :
    PO ρ ρ' i := by
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hiT : i < (M.take x).length := by omega
  have hiM : i < M.length := by omega
  have hoff := chg_off hx hC hG hC' hRk'
  unfold PO
  by_cases hCo : ChgX M x true i
  swap
  · rw [(hoff i hi).1 hCo]
    exact ⟨Or.inl (Or.inl rfl), single_o hC hG hiM⟩
  by_cases hCv : ChgX M x false i
  · -- `v(i)` changes: no counted child in `M.take x`
    have hT := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl hi
    have ho' := o_of_no_counted hC' hiT hv.2 hT.2.1
    refine ⟨?_, by rw [ho']; exact ⟨by rw [isOT_psi_iff]; exact ⟨hv.2, rfl, rfl, z_le _,
      fun g hg => by simp [comps] at hg⟩, _, _, rfl⟩⟩
    by_cases hl : LhdE (ρ'.v i) (ρ.v i)
    · rw [ho', o_spArg hC hG hiM]; exact Or.inl (lhdE_oq_v hl)
    rcases hv.1 with h | ⟨hW, -, -⟩
    · exact absurd h hl
    · right
      refine ⟨?_, Or.inr hl⟩
      rw [ho', o_spArg hC hG hiM]
      exact ⟨_, _, _, rfl, rfl, hW⟩
  · -- `v(i)` does not change
    have hv' : ρ'.v i = ρ.v i := (hoff i hi).2 hCv
    obtain ⟨Tl, hTl⟩ := cl_prefix hx hR0 hZ2 hSD hZ1 hUAT hi
    have hvot : isOT (ρ.v i) = true := hG.ot_v i hiM
    rcases List.eq_nil_or_concat (CL (M.take x) i) with hnil | ⟨Lc, cs, hcl⟩
    · have hn : ∀ c ∈ children (M.take x) i, ¬ Counted (M.take x) i c := by
        intro c hc hcnt
        have : c ∈ CL (M.take x) i := by unfold CL; exact List.mem_filter.mpr ⟨hc, by simpa using hcnt⟩
        rw [hnil] at this; simp at this
      refine ⟨Or.inl (o_frame_empty hC hG hF hC' hiT hiM hv' hnil), ?_⟩
      rw [o_of_no_counted hC' hiT (by rw [hv']; exact hvot) hn]
      exact ⟨by rw [isOT_psi_iff]; exact ⟨by rw [hv']; exact hvot, rfl, rfl, z_le _,
        fun g hg => by simp [comps] at hg⟩, _, _, rfl⟩
    · rw [List.concat_eq_append] at hcl
      have hcsT : cs ∈ children (M.take x) i ∧ Counted (M.take x) i cs := by
        have : cs ∈ CL (M.take x) i := by rw [hcl]; simp
        unfold CL at this; rw [List.mem_filter] at this; exact ⟨this.1, by simpa using this.2⟩
      obtain ⟨hPOc, hPVc⟩ := hch cs hcsT.1 hcsT.2
      -- the earlier counted children do not change
      have hsame : ∀ d ∈ Lc, ρ'.o d = ρ.o d := by
        intro d hd
        have hdT : d ∈ CL (M.take x) i := by rw [hcl]; simp [hd]
        have hdc : d ∈ children (M.take x) i := by unfold CL at hdT; exact (List.mem_filter.mp hdT).1
        have hdcs : d < cs := by
          have hs := (children_sorted (M.take x) i).filter (fun c => decide (Counted (M.take x) i c))
          change (CL (M.take x) i).Pairwise _ at hs
          rw [hcl] at hs
          exact (List.pairwise_append.mp hs).2.2 d hd cs (by simp)
        have hdx : d < x := by
          rw [children_take, List.mem_filter] at hdc; simpa using hdc.2
        by_contra hne
        have hCd : ChgX M x true d := by
          by_contra hn; exact hne ((hoff d hdx).1 hn)
        exact chg_last hx hR0 hZ2 hSD hZ1 hUAT hUAB hdc hCd cs hcsT.1 hdcs hcsT.2
      have hclM : CL M i = Lc ++ [cs] ++ Tl := by rw [hTl, hcl]
      have hcsM0 : cs < M.length := by
        have := (mem_children (cl_mem_children (show cs ∈ CL M i by rw [hclM]; simp))).2; omega
      have hcsx0 : cs < (M.take x).length := (mem_children hcsT.1).2
      have hvM : ∀ s y, ρ.o cs = psi s y z → s = ρ.v cs := by
        intro s y h
        obtain ⟨y0, hy0⟩ := o_psi_sub hC hcsM0
        rw [h] at hy0; simp only [psi.injEq] at hy0
        rw [hy0.1, sf_ot (hG.ot_v cs hcsM0)]
      have hvT : ∀ s y, ρ'.o cs = psi s y z → s = ρ'.v cs := by
        intro s y h
        obtain ⟨y0, hy0⟩ := o_psi_sub hC' hcsx0
        rw [h] at hy0; simp only [psi.injEq] at hy0
        rw [hy0.1, sf_ot hPVc.2]
      have hfr := hVS i hiM Lc cs Tl (by rw [hclM]; simp)
      have hchgv : ρ'.v cs ≠ ρ.v cs → ρ'.o cs = psi (ρ'.v cs) z z := by
        intro hvs
        have hCv : ChgX M x false cs := by
          by_contra hn; exact hvs ((hoff cs (by rw [hlenT] at hcsx0; exact hcsx0)).2 hn)
        have hT := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl (by rw [hlenT] at hcsx0; exact hcsx0)
        exact o_of_no_counted hC' hcsx0 hPVc.2 hT.2.1
      have hssT : ∀ s y s' y', ρ.o cs = psi s y z → ρ'.o cs = psi s' y' z → y' ≠ z → s' = s := by
        intro s y s' y' h h' hy'
        rw [hvT s' y' h', hvM s y h]
        by_contra hvs
        rw [hchgv hvs] at h'; simp only [psi.injEq] at h'; exact hy' h'.2.1.symm
      have hsubA : ∀ s' y', ρ'.o cs = psi s' y' z → ∀ g ∈ comps (ρ.v i) s',
          g ≤ psi s' z z ∨ g ≤ spArg (ρ.v i) z (sumN (Lc.map ρ.o)) := by
        intro s' y' h'
        rw [hvT s' y' h']
        by_cases hvs : ρ'.v cs = ρ.v cs
        · rw [hvs]; exact hfr
        · exact vsmallNew_at hvot
            (by
              have := (mem_children_iff.mp hcsT.1).2
              rwa [par_take M 0 cs (by have := (mem_children hcsT.1).2; rw [List.length_take] at this; omega)] at this)
            hPVc hvs hfr
      have hpar : par M 0 cs = some i := by
        have := (mem_children_iff.mp hcsT.1).2
        rwa [par_take M 0 cs (by have := (mem_children hcsT.1).2; rw [List.length_take] at this; omega)] at this
      refine ⟨Or.inl (o_frame_eval2 hC hG hF hC' hiT hiM hv' hcl hclM hsame hPOc.2
        (rel_of_po_pv2 hPOc hPVc hpar hvT hvM) hssT), ?_⟩
      -- `o′(i)` is standard
      have hcsM : cs < M.length := by
        have := (mem_children (cl_mem_children (show cs ∈ CL M i by rw [hclM]; simp))).2; omega
      obtain ⟨hsM, hpM⟩ := cl_vals hC hG hiM
      rw [hclM] at hsM hpM
      simp only [List.map_append, List.map_cons, List.map_nil] at hsM hpM
      have hle' : ρ'.o cs ≤ ρ.o cs := by
        rcases hPOc.1 with h | ⟨h, -⟩
        · exact h.le
        · exact DRelOA.le (Or.inr h)
      have hp1 := List.pairwise_append.mp hpM
      have hLc : ∀ t ∈ Lc.map ρ.o, ρ.o cs ≤ t := fun t ht =>
        (List.pairwise_append.mp hp1.1).2.2 t ht _ (by simp)
      have hmapT : (CL (M.take x) i).map ρ'.o = Lc.map ρ.o ++ [ρ'.o cs] := by
        rw [hcl, List.map_append, List.map_singleton]
        congr 1; exact List.map_congr_left hsame
      have hsT : ∀ c ∈ CL (M.take x) i, Single (ρ'.o c) := by
        intro c hc
        rw [hcl] at hc
        rcases List.mem_append.mp hc with hc | hc
        · rw [hsame c hc]; exact hsM _ (by simp only [List.mem_append, List.mem_map, List.mem_cons]; exact Or.inl (Or.inl ⟨c, hc, rfl⟩))
        · simp at hc; rw [hc]; exact hPOc.2
      have hpT : ((CL (M.take x) i).map ρ'.o).Pairwise (fun a b => b ≤ a) := by
        rw [hmapT]
        exact List.pairwise_append.mpr ⟨(List.pairwise_append.mp hp1.1).1, by simp,
          fun t ht b hb => by simp at hb; rw [hb]; exact le_trans hle' (hLc t ht)⟩
      obtain ⟨s', y', hs'y'⟩ := hPOc.2.2
      have hform := o_last_form hC' hiT (by rw [hv']; exact hvot) hcl hsT hpT hs'y'
      have hLm : Lc.map ρ'.o = Lc.map ρ.o := List.map_congr_left hsame
      rw [hform, hLm, hv']
      refine ⟨?_, _, _, rfl⟩
      have hBot := hFO i hiM Lc cs Tl (by rw [hclM]; simp)
      have hLs := sumN_dec (Lc.map ρ.o) (fun t ht => hsM t (by simp [ht])) (List.pairwise_append.mp hp1.1).1
      have hBge : ∀ t, Single t → t ≤ ρ.o cs →
          ∀ q ∈ summands (spArg (ρ.v i) z (sumN (Lc.map ρ.o))), t ≤ q := by
        intro t ht htc
        obtain ⟨s0, y0, rfl⟩ := ht.2
        apply spArg_summands_ge ⟨s0, y0, rfl⟩ _ z hLs.1
        · rw [hLs.2]; intro q hq; exact le_trans htc (hLc q hq)
        · simp [summands]
      rcases hPOc.1 with hrelL | ⟨⟨w1, w2, X, e1, _, _⟩, _⟩
      · -- a `⊴` child: one frame by `node_ot_hard`
        obtain ⟨s, y, hsy⟩ := (single_o hC hG hcsM).2
        have hcsS := single_o hC hG hcsM
        rw [hsy] at hcsS
        rw [hs'y', hsy] at hrelL
        have hCL : CL M i = Lc ++ cs :: Tl := by rw [hclM]; simp
        have hsLc : ∀ t ∈ Lc.map ρ.o ++ [ρ.o cs], Single t := fun t ht => hsM t (by
          rcases List.mem_append.mp ht with h | h
          · simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inl h)
          · simp at h; rw [h]; simp)
        have hpLc : (Lc.map ρ.o ++ [ρ.o cs]).Pairwise (fun a b => b ≤ a) := hp1.1
        have hstate : spArg (ρ.v i) z (sumN ((Lc ++ [cs]).map ρ.o)) =
            step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z := by
          rw [List.map_append, List.map_singleton, sumN_append_dec hsLc hpLc,
            sumN_singleton (single_o hC hG hcsM), spArg_app, hsy, spArg_single]
        have hot : isOT (psi (ρ.v i) (step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z) z) = true := by
          rw [← hstate]
          cases Tl with
          | nil =>
            have ho := o_spArg hC hG hiM
            rw [cvals_eq_map hC hG i, hclM] at ho
            simp only [List.append_nil] at ho
            rw [← ho]; exact hG.ot_o i hiM
          | cons c0 Tl' => exact hFO i hiM (Lc ++ [cs]) c0 Tl' (by rw [hclM])
        exact node_ot_hard hcsS.1 (by rw [← hs'y']; exact hPOc.2.1) hrelL
          (hBge _ (single_o hC hG hcsM) (le_refl _) |> fun h => by rw [hsy] at h; exact h)
          (hssT s y s' y' hsy hs'y') (by rw [hvM s y hsy]; exact hfr) (hsubA s' y' hs'y')
          (fun hss has ht' ht hhi => by
            subst hss
            exact hHard i hi Lc cs hcl hv' hPOc hPVc hlow s' y' y hs'y' hsy has ht' ht hhi)
          hot hBot
      · -- a weak child `ψ_{w′}(0)`: the argument is `0`
        rw [hs'y'] at e1; simp only [psi.injEq] at e1
        apply step_ot_of_leB hBot (by rw [← hs'y']; exact hPOc.2.1)
        · exact hBge _ hPOc.2 hle' |> fun h => by rw [hs'y'] at h; exact h
        · exact hsubA s' y' hs'y'
        · intro _ g hg; rw [e1.2.1] at hg; simp [comps] at hg

end

/-! ## Below `ε_0` -/

/-- **A standard term below `ε_0` has `CS`**: its components at the level `0` are below `Ω_1`. -/
theorem cs_of_lt_E0 : ∀ {t : T}, isOT t = true → t < E0 → CS t
  | z, _, _ => fun g hg => by simp [comps] at hg
  | psi a b c, hot, hlt => by
    obtain ⟨rfl, hb⟩ := lt_E0_iff.mp hlt
    obtain ⟨_, _, hc, hhead, hcomps⟩ := isOT_psi_iff.mp hot
    have hcE : c < E0 := by
      cases c with
      | z => exact T.z_lt_psi _ _ _
      | psi a' b' c' =>
        have hle : psi a' b' z ≤ psi z b z := hhead
        have ha' : a' = z := by
          rcases (le_iff _ _).mp hle with h | h
          · rcases psi_lt_psi.mp h with h | ⟨h, _⟩ | ⟨h, _, _⟩
            · exact absurd h (T.not_lt_z _)
            · exact h
            · exact h
          · simp only [psi.injEq] at h; exact h.1
        subst ha'
        have hb' : b' ≤ b := by
          rcases (le_iff _ _).mp hle with h | h
          · rcases psi_lt_psi.mp h with h | ⟨_, h⟩ | ⟨_, h, _⟩
            · exact absurd h (T.not_lt_z _)
            · exact le_of_lt h
            · exact le_of_eq h
          · simp only [psi.injEq] at h; exact le_of_eq h.2.1
        exact lt_E0_iff.mpr ⟨rfl, lt_of_le_of_lt hb' hb⟩
    have ih := cs_of_lt_E0 hc hcE
    intro g hg
    simp only [comps, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [if_neg (show ¬ lt z z = true from T.lt_irrefl' z)] at hg
      simp only [List.mem_cons, List.append_nil] at hg
      rcases hg with rfl | hg
      · exact hb
      · exact lt_trans (hcomps g hg) hb
    · exact ih g hg

/-- `V + 1` is below `ε_0` when `V` is. -/
theorem add_one_lt_E0 {V : T} (h : V < E0) : add V one < E0 := by
  cases V with
  | z => exact lt_E0_iff.mpr ⟨rfl, T.z_lt_psi _ _ _⟩
  | psi a b c =>
    obtain ⟨rfl, hb⟩ := lt_E0_iff.mp h
    have e : add (psi z b c) one =
        if lt (psi z b z) (psi z z z) = true then one else psi z b (add c one) := rfl
    rw [e]
    split
    · exact lt_E0_iff.mpr ⟨rfl, T.z_lt_psi _ _ _⟩
    · exact lt_E0_iff.mpr ⟨rfl, hb⟩

/-! ## The bump frame with the inductive forms of the component condition -/

/-- **The component condition at a bump-type column** (the part of `WeakCS2` used in the bump frame), for a standard
`v′(i)` that is not below `ε_0` (below `ε_0` it has `CS`, `cs_of_lt_E0`). -/
def WeakCSBump (M : Mat) (x : Nat) (ρ ρ' : Valn) : Prop :=
  ∀ i, i < x → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → ChgX M x false i →
    ¬ LhdE (ρ'.v i) (ρ.v i) → isOT (ρ'.v i) = true → ¬ ρ'.v i < E0 → WCSP2 M ρ i (ρ'.v i)

/-- **The component condition at an upgrade source** (the part of `WeakCS2` used in the `v` step at a column `i` with
`i + 1 < x` and row 2 zero that upgrades to `k`): when `v(k)` changes weakly (`PV2` at `k` is known) and `v′(k)` does
not satisfy `CS`, the component condition of `v′(k)` relative to the parent of `i`. -/
def WeakCSUpg (M : Mat) (x : Nat) (ρ ρ' : Valn) : Prop :=
  ∀ i k, i + 1 < x → entry M 2 i = 0 → upg M i = some k → ρ'.v i = ρ'.v k → ρ.v i = ρ.v k →
    PV2 M ρ ρ' k → ¬ LhdE (ρ'.v k) (ρ.v k) → ¬ CS (ρ'.v k) → WCSP2 M ρ i (ρ'.v k)

/-- **The shape of the weak sources, inductive form**: `BumpWeakShapeSrcB` only for a weak source `k < x` that has no
counted child, with the drop conclusion `PV2` at `k` as a premise. (With `PV2` at `k`, a weak source has `CntX M ρ k`;
its second alternative contradicts `col M j = bump M i`, its third alternative is the conclusion.) -/
def BumpWeakShapeI (M : Mat) (x : Nat) (ρ ρ' : Valn) : Prop :=
  ∀ i, entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → ∀ j ∈ children M i, col M j = bump M i →
    ∀ k ∈ children M j, (∃ w y, w ≠ z ∧ ρ.o k = psi w y z) →
      k < x → ρ'.o k ≠ ρ.o k → ¬ LhdE (ρ'.v k) (ρ.v k) → PV2 M ρ ρ' k →
      (∀ c ∈ children M k, ¬ Counted M k c) →
      x ∈ children M i → Counted M i x → UpgBad M ρ (M.length - 2) ∧ BadPos M

theorem BumpWeakShapeSrcB.toI {M : Mat} {x : Nat} {ρ ρ' : Valn} (h : BumpWeakShapeSrcB M x ρ ρ') :
    BumpWeakShapeI M x ρ ρ' :=
  fun i h1 h2 j hj hjb k hk hok hkx hne hlv _ _ hxi hxc =>
    h i h1 h2 j hj hjb k hk hok (Or.inr ⟨hkx, hne, hlv⟩) hxi hxc

/-- One instance of `BumpWeakShapeSrcB` from the inductive form and `PV2` at the weak source. -/
theorem shape_at {M : Mat} {x : Nat} {ρ ρ' : Valn} (hI : BumpWeakShapeI M x ρ ρ') {i j k : Nat}
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) (hj : j ∈ children M i) (hjb : col M j = bump M i)
    (hk : k ∈ children M j) (hok : ∃ w y, w ≠ z ∧ ρ.o k = psi w y z)
    (hkx : (k = x ∧ children M j = [x] ∧ ¬ LhdE (ρ'.v i) (ρ.v i)) ∨
      (k < x ∧ ρ'.o k ≠ ρ.o k ∧ ¬ LhdE (ρ'.v k) (ρ.v k)))
    (hPV : k < x → PV2 M ρ ρ' k) (hxi : x ∈ children M i) (hxc : Counted M i x) :
    UpgBad M ρ (M.length - 2) ∧ BadPos M := by
  rcases hkx with ⟨hkx, _, _⟩ | ⟨hkx, hne, hlv⟩
  · exfalso
    have e1 := (mem_children_iff.mp hk).2
    have e2 := (mem_children_iff.mp hxi).2
    rw [hkx, e2] at e1
    have : i = j := by simpa using e1
    have := (mem_children hj).1
    omega
  · rcases (hPV hkx).1 with h | ⟨_, _, hc⟩
    · exact absurd h hlv
    · rcases hc with h | ⟨_, hnb, _⟩ | ⟨_, hub, hbp⟩
      · exact hI i h1 h2 j hj hjb k hk hok hkx hne hlv (hPV hkx) h hxi hxc
      · exact absurd hjb (hnb j i (mem_children_iff.mp hk).2 (mem_children_iff.mp hj).2)
      · exact ⟨hub, hbp⟩

/-- **`BumpWeakShapeSrcB` from its inductive form and the drop conclusion.** -/
theorem shapeSrcB_of_I {M : Mat} {x : Nat} {ρ ρ' : Valn} (hI : BumpWeakShapeI M x ρ ρ')
    (hD : ∀ i, i < x → PV2 M ρ ρ' i) : BumpWeakShapeSrcB M x ρ ρ' :=
  fun _ h1 h2 _ hj hjb k hk hok hkx hxi hxc =>
    shape_at hI h1 h2 hj hjb hk hok hkx (fun h => hD k h) hxi hxc

theorem WeakCS2.toBump {M : Mat} {x : Nat} {ρ ρ' : Valn} (h : WeakCS2 M x ρ ρ') : WeakCSBump M x ρ ρ' :=
  fun i hi _ _ _ hl _ _ => h i hi hl

/-- The component condition at a bump-type column, from `WeakCSBump`. -/
theorem WeakCSBump.at {M : Mat} {x : Nat} {ρ ρ' : Valn} (h : WeakCSBump M x ρ ρ') {i : Nat} (hi : i < x)
    (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) (hCv : ChgX M x false i)
    (hl : ¬ LhdE (ρ'.v i) (ρ.v i)) (hot : isOT (ρ'.v i) = true) : WCSP2 M ρ i (ρ'.v i) := by
  by_cases hE : ρ'.v i < E0
  · exact Or.inl (cs_of_lt_E0 hot hE)
  · exact h i hi h1 h2 hCv hl hot hE

theorem WeakCS2.toUpg {M : Mat} {x : Nat} {ρ ρ' : Valn} (h : WeakCS2 M x ρ ρ') : WeakCSUpg M x ρ ρ' :=
  fun i k hi _ _ e' e _ hl _ => by
    have := h i (by omega) (by rw [e', e]; exact hl)
    rwa [e'] at this

/-- **`WeakCS2` from the drop conclusion**: the weak alternative of `PV2` contains the component condition. -/
theorem weakCS2_of_drop {M : Mat} {x : Nat} {ρ ρ' : Valn} (hD : ∀ i, i < x → PV2 M ρ ρ' i) :
    WeakCS2 M x ρ ρ' := fun i hi hl => by
  rcases (hD i hi).1 with h | ⟨_, h, _⟩
  · exact absurd h hl
  · exact h

theorem g_levelBI {M : Mat} {x : Nat} (hx : x + 1 = M.length)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
    (hKD : BumpKidsDec M ρ)
    {i jl : Nat} (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0)
    (hjlM : jl ∈ children M i) (hjlb : col M jl = bump M i)
    (hIH : ∀ k ∈ children M jl, k < x → PO ρ ρ' k ∧ PV2 M ρ ρ' k) :
    (∀ t ∈ (children (M.take x) jl).map ρ'.o, Single t) ∧
    (BRelS (sumN ((children (M.take x) jl).map ρ'.o)) (sumN ((children M jl).map ρ.o)) ∨
      (sumN ((children (M.take x) jl).map ρ'.o) ≤ sumN ((children M jl).map ρ.o) ∧
        ∃ k ∈ children M jl, ∃ w y, w ≠ z ∧ ρ.o k = psi w y z ∧
          ((k = x ∧ children M jl = [x]) ∨ (k < x ∧ ρ'.o k ≠ ρ.o k ∧ ¬ LhdE (ρ'.v k) (ρ.v k))))) := by
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have he2jl : entry M 2 jl ≠ 0 := by rw [e2_of_bump hjlb]; simp
  have hoff := chg_off hx hC hG hC' hRk'
  obtain ⟨XJ, hXJ, hXJc⟩ := children_M_eq hx jl
  have hdec := hKD i h1 h2 jl hjlM hjlb
  rcases List.eq_nil_or_concat (children (M.take x) jl) with hnil | ⟨K0, kl, hKT⟩
  · -- no child in `M.take x`
    rw [hnil] at hXJ ⊢
    simp only [List.map_nil, List.nil_append] at hXJ ⊢
    refine ⟨by simp, ?_⟩
    rcases hXJc with rfl | ⟨rfl, hxjl⟩
    · rw [hXJ]; left; exact brelS_refl
    · rw [hXJ]
      have hox : ρ.o x = psi (ρ.v x) z z := o_of_no_counted hC (by omega) (hG.ot_v x (by omega))
        (fun c hc => by have := mem_children hc; omega)
      have hsx : Single (ρ.o x) := single_o hC hG (by omega)
      simp only [List.map_cons, List.map_nil]
      rw [sumN_singleton hsx, hox]
      by_cases hvx : ρ.v x = z
      · left; rw [hvx]
        exact Or.inl ⟨Or.inr (lhd_zero (by simp)), one_lt_E0⟩
      · right; exact ⟨z_le _, x, by simp, _, z, hvx, hox, Or.inl ⟨rfl, by simp⟩⟩
  · rw [List.concat_eq_append] at hKT
    have hklT : kl ∈ children (M.take x) jl := by rw [hKT]; simp
    obtain ⟨hklx, hklM⟩ := mem_children_take hklT
    have hklL : kl < M.length := by omega
    have hklLT : kl < (M.take x).length := by omega
    obtain ⟨hPO, hPV⟩ := hIH kl hklM hklx
    have hK0lt : ∀ k ∈ K0, k < kl := by
      have hs := children_sorted (M.take x) jl
      rw [hKT] at hs
      exact fun k hk => (List.pairwise_append.mp hs).2.2 k hk kl (by simp)
    have hK0T : ∀ k ∈ K0, k ∈ children (M.take x) jl := fun k hk => by rw [hKT]; simp [hk]
    have hsame : ∀ k ∈ K0, ρ'.o k = ρ.o k := by
      intro k hk
      obtain ⟨hkx', hkM⟩ := mem_children_take (hK0T k hk)
      apply (hoff k hkx').1
      intro hCk
      exact chg_only_last hx hR0 hZ2 hSD hZ1 hUAT hUAB he2jl hkM hklT (hK0lt k hk) hCk (Anc0.refl k)
    have hchM : children M jl = K0 ++ [kl] ++ XJ := by rw [hXJ, hKT]
    rw [hchM] at hdec
    simp only [List.map_append, List.map_cons, List.map_nil] at hdec
    have hmapT : (children (M.take x) jl).map ρ'.o = K0.map ρ.o ++ [ρ'.o kl] := by
      rw [hKT, List.map_append, List.map_singleton]
      congr 1; exact List.map_congr_left hsame
    have hlekl : ρ'.o kl ≤ ρ.o kl := hPO.1.elim (fun h => h.le) (fun h => DRelOA.le (Or.inr h.1))
    have hsM : ∀ k ∈ children M jl, Single (ρ.o k) := fun k hk => single_o hC hG (mem_children hk).2
    have hsAll : ∀ t ∈ K0.map ρ.o ++ [ρ.o kl] ++ XJ.map ρ.o, Single t := by
      intro t ht
      have : t ∈ (children M jl).map ρ.o := by rw [hchM]; simpa using ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp this
      exact hsM k hk
    have hp1 := List.pairwise_append.mp hdec
    have hp0 := List.pairwise_append.mp hp1.1
    have hsK0 : ∀ t ∈ K0.map ρ.o, Single t := fun t ht => hsAll t (by simp [ht])
    have hsT : ∀ t ∈ K0.map ρ.o ++ [ρ'.o kl], Single t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hsK0 t ht
      · simp at ht; rw [ht]; exact hPO.2
    have eG' : sumN (K0.map ρ.o ++ [ρ'.o kl]) = app (sumN (K0.map ρ.o)) (ρ'.o kl) :=
      sumN_snoc_dec hsT (List.pairwise_append.mpr ⟨hp0.1, by simp, fun a ha b hb => by
        simp at hb; rw [hb]; exact le_trans hlekl (hp0.2.2 a ha _ (by simp))⟩)
    have eG : sumN (K0.map ρ.o ++ [ρ.o kl] ++ XJ.map ρ.o) =
        app (app (sumN (K0.map ρ.o)) (ρ.o kl)) (sumN (XJ.map ρ.o)) := by
      rw [sumN_append_dec hsAll hdec, sumN_snoc_dec (fun t ht => hsAll t (List.mem_append_left _ ht)) hp1.1]
    refine ⟨by rw [hmapT]; exact hsT, ?_⟩
    rw [hmapT, hchM]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [eG', eG]
    by_cases hK0 : K0 = []
    · subst hK0
      simp only [List.map_nil, sumN_nil, app_z]
      obtain ⟨y0, hy0⟩ := o_psi_sub hC hklL
      rw [sf_ot (hG.ot_v kl hklL)] at hy0
      rw [hy0]
      simp only [app_psi, app_z]
      by_cases hv : ρ'.v kl = ρ.v kl
      · obtain ⟨y1, hy1⟩ := o_psi_sub hC' hklLT
        rw [sf_ot hPV.2, hv] at hy1
        rcases hPO.1 with hl | ⟨⟨w1, w2, X, e1, e2, hWk⟩, _⟩
        · left
          rw [hy1, hy0] at hl
          rw [hy1]
          exact brelS_single_same _ hl (hy1 ▸ hPO.2.1)
        · exfalso
          rw [hy1] at e1; rw [hy0] at e2
          simp only [psi.injEq] at e1 e2
          rw [← e1.1, ← e2.1] at hWk
          exact lt_irrefl' _ hWk.1
      · have hCk : ChgX M x false kl := by
          by_contra hn; exact hv ((hoff kl hklx).2 hn)
        have hT := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCk).1 rfl hklx
        have ho' : ρ'.o kl = psi (ρ'.v kl) z z := o_of_no_counted hC' hklLT hPV.2 hT.2.1
        have he1 : entry M 1 kl ≠ 0 := by
          intro he; apply hv
          rw [v_z_of_e1 hC hklL he, v_z_of_e1 hC' hklLT (by rw [entry_take M 1 hklx]; exact he)]
        have hv'z : ρ'.v kl ≠ z := v_ne_z_of_e1 hC' hklLT (by rw [entry_take M 1 hklx]; exact he1)
        rw [ho']
        rcases hPV.1 with hl | ⟨hWk, hwc, hnc⟩
        · left; exact brelS_fix hl (one_le_of_ne_z hv'z)
        · by_cases hlv : LhdE (ρ'.v kl) (ρ.v kl)
          · left; exact brelS_fix hlv (one_le_of_ne_z hv'z)
          right
          refine ⟨(bwk_fix (le_trans (psi_le_psi_z (le_of_lt hWk.1)) (psi_le_psi_rest (z_le _)))
            hWk.2.1).1, kl, by simp, ρ.v kl, y0, ?_, hy0,
            Or.inr ⟨hklx, by
              rw [ho', hy0]
              intro h; simp only [psi.injEq] at h; exact hv h.1, hlv⟩⟩
          intro hz; rw [hz] at hWk; exact T.not_lt_z _ hWk.1
    · have hS0 : sumN (K0.map ρ.o) ≠ z := sumN_ne_z hsK0 hp0.1 (by simpa using hK0)
      rcases hPO.1 with hl | ⟨⟨w1, w2, X, e1', e2, hWk⟩, _⟩
      · left; exact brelS_app_same hS0 hl _
      · by_cases hlv : LhdE (ρ'.v kl) (ρ.v kl)
        · -- `v′ ⊴ v` gives `o′ = ψ_{v′}(0) ⊴ ψ_v(0) = o`: the strong route
          left
          have hlo : LhdE (ρ'.o kl) (ρ.o kl) := by
            obtain ⟨y1, hy1⟩ := o_psi_sub hC' hklLT
            rw [sf_ot hPV.2] at hy1
            obtain ⟨y0, hy0⟩ := o_psi_sub hC hklL
            rw [sf_ot (hG.ot_v kl hklL)] at hy0
            have ey1 : y1 = z := by
              rw [hy1] at e1'; simp only [psi.injEq] at e1'; exact e1'.2.1
            rw [hy1, hy0, ey1]
            exact lhdE_oq_v hlv
          exact brelS_app_same hS0 hlo _
        -- a weak last source after earlier siblings: only `≤` (2026-10-25, b2grow1)
        have hne : ρ'.o kl ≠ ρ.o kl := fun h => by
          rw [e1', e2] at h; simp only [psi.injEq] at h; rw [h.1] at hWk; exact lt_irrefl' _ hWk.1
        have hw2 : w2 ≠ z := by
          intro hz; rw [hz] at hWk; exact T.not_lt_z _ hWk.1
        right
        refine ⟨le_trans (app_le_app_left _ hlekl) (lhdE_prefix _ _).le, kl, by simp, w2, X, hw2, e2,
          Or.inr ⟨hklx, hne, hlv⟩⟩

/-- Lists with the same prefix and a smaller last element. -/

theorem bump_relBI {M : Mat} {x : Nat} (hx : x + 1 = M.length)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hAbs : BumpAbsCB2 M x ρ)
    (hShape : BumpWeakShapeI M x ρ ρ') (hWCb : WeakCSBump M x ρ ρ')
    {i : Nat} (hi : i < x)
    (hIH : ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, k < x →
      PO ρ ρ' k ∧ PV2 M ρ ρ' k)
    (hCv : ChgX M x false i) (h1 : entry M 1 i ≠ 0) (h2 : entry M 2 i ≠ 0) :
    isOT (ρ'.v i) = true ∧
      (LhdE (ρ'.v i) (ρ.v i) ∨ (WkVA (ρ'.v i) (ρ.v i) ∧ WCSP2 M ρ i (ρ'.v i) ∧ CntX M ρ i)) := by
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hiT : i < (M.take x).length := by omega
  have hiM : i < M.length := by omega
  have he2 : entry M 2 i = 1 := by have := hZ2 i; omega
  have hoff := chg_off hx hC hG hC' hRk'
  have hT := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl hi
  have hV : vOpt ρ' (par (M.take x) 1 i) = vOpt ρ (par M 1 i) := by
    rw [par_take M 1 i hi]
    cases hp : par M 1 i with
    | none => rfl
    | some m =>
      show ρ'.v m = ρ.v m
      have hm := par_lt M 1 i m hp
      apply (hoff m (by omega)).2
      intro hCm
      exact (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCm).1 rfl (by omega) |>.2.2 i hi hp
  have hVot : isOT (vOpt ρ (par M 1 i)) = true := by
    cases hp : par M 1 i with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
  set V := vOpt ρ (par M 1 i) with hVdef
  have hAb := bump_children_take hR0 hZ2 hSD hZ1 hi he2 hT
  obtain ⟨XI, hXI, hXIc⟩ := children_M_eq hx i
  have hpot := isOT_bumpP hG i
  have ev : ρ.v i = add V (omega (sumN (one :: (children M i).map (bumpTerm M ρ i)))) := by
    rw [(hC i hiM).2]; unfold vRhs
    rw [if_neg h1, if_neg h2, sf_ot (isOT_add hVot (isOT_omega hpot))]
  have ev'0 : ρ'.v i = sf (add V (omega (sumN (one :: (children (M.take x) i).map
      (bumpTerm (M.take x) ρ' i))))) := by
    rw [(hC' i hiT).2]; unfold vRhs
    rw [entry_take M 1 hi, entry_take M 2 hi, if_neg h1, if_neg h2, hV]
  rcases List.eq_nil_or_concat (children (M.take x) i) with hA | ⟨A0, jl, hA⟩
  · -- no child in `M.take x`
    rw [hA] at ev'0 hXI
    simp only [List.map_nil, List.nil_append] at ev'0 hXI
    have hone : sumN [one] = one := sumN_singleton ⟨rfl, z, z, rfl⟩
    rw [hone] at ev'0
    have hot1 : isOT (add V (omega one)) = true := isOT_add hVot (isOT_omega rfl)
    rw [sf_ot hot1] at ev'0
    rcases hXIc with rfl | ⟨rfl, hxi⟩
    · have he : ρ'.v i = ρ.v i := by rw [ev'0, ev, hXI]; simp [hone]
      exact ⟨he ▸ hG.ot_v i hiM, Or.inl (Or.inl he)⟩
    · have hxc : children M x = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro c hc; have := mem_children hc; omega
      by_cases hxb : col M x = bump M i
      · have hbx : bumpTerm M ρ i x = one := by
          unfold bumpTerm; rw [if_pos hxb, hxc]
          simp only [List.map_nil, sumN_nil]
          rw [omega_small (T.z_lt_psi _ _ _)]; rfl
        have htwo : sumN [one, one] = two := by
          rw [sumN_pair_one (t := one) ⟨rfl, z, z, rfl⟩, if_neg (lt_irrefl' _)]; rfl
        rw [hXI] at ev
        simp only [List.map_cons, List.map_nil, hbx, htwo] at ev
        rw [omega_small two_lt_E0] at ev
        rw [omega_small one_lt_E0] at ev'0
        refine ⟨by rw [ev'0]; exact isOT_add hVot (isOT_omega (show isOT one = true from rfl)), Or.inl ?_⟩
        rw [ev'0, ev]
        have hWE : psi z two z < E0 := psi_z_lt_E0 two_lt_E0
        have hWot : isOT (psi z two z) = true := by
          have := isOT_omega isOT_two; rwa [omega_small two_lt_E0] at this
        have hW'ot : isOT (psi z one z) = true := by
          have := isOT_omega (show isOT one = true from rfl); rwa [omega_small one_lt_E0] at this
        have hlt : psi z one z < psi z two z := by
          rw [psi_lt_psi_z_iff]; exact Or.inr ⟨rfl, one_lt_two⟩
        exact v_strong hVot ⟨hW'ot, _, _, rfl⟩ ⟨hWot, _, _, rfl⟩
          (Or.inr (lhd_lt_small hW'ot hWE hlt))
          (fun r hr _ hlt' => lhd_lt_small (isOT_mem_summands hVot hr) hWE hlt')
      · have hbx : bumpTerm M ρ i x = z := by unfold bumpTerm; rw [if_neg hxb]
        have he : ρ'.v i = ρ.v i := by
          rw [ev'0, ev, hXI]
          simp only [List.map_cons, List.map_nil, hbx]
          rw [show [one, z] = [one] ++ [z] from rfl, sumN_snoc_z (by simp; rfl), hone]
        exact ⟨he ▸ hG.ot_v i hiM, Or.inl (Or.inl he)⟩
  · rw [List.concat_eq_append] at hA
    have hjlT : jl ∈ children (M.take x) i := by rw [hA]; simp
    obtain ⟨hjlx, hjlM⟩ := mem_children_take hjlT
    have hjlb : col M jl = bump M i := hAb jl hjlT
    have hA0T : ∀ j ∈ A0, j ∈ children (M.take x) i := fun j hj => by rw [hA]; simp [hj]
    have hA0lt : ∀ j ∈ A0, j < jl := by
      have hs := children_sorted (M.take x) i
      rw [hA] at hs
      exact fun j hj => (List.pairwise_append.mp hs).2.2 j hj jl (by simp)
    have hearly : ∀ j ∈ A0, bumpTerm (M.take x) ρ' i j = bumpTerm M ρ i j := fun j hj =>
      (early_sib hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hi h2 (mem_children_take (hA0T j hj)).2
        hjlT (hA0lt j hj)).2.2
    obtain ⟨hsG', hGrel⟩ := g_levelBI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hKD h1 h2 hjlM
      hjlb (hIH jl hjlM hjlb)
    set G' := sumN ((children (M.take x) jl).map ρ'.o) with hG'def
    set G := sumN ((children M jl).map ρ.o) with hGdef
    have hG'ot : isOT G' = true := isOT_sumN _ (fun t ht => (hsG' t ht).1)
    have hGot : isOT G = true := isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht; exact hG.ot_o k (mem_children hk).2)
    have hbjl' : bumpTerm (M.take x) ρ' i jl = omega G' := by
      unfold bumpTerm; rw [col_take M hjlx, bump_take M hi, if_pos hjlb]
    have hbjl : bumpTerm M ρ i jl = omega G := by unfold bumpTerm; rw [if_pos hjlb]
    set Pl := A0.map (bumpTerm M ρ i) with hPldef
    have hmapT : (children (M.take x) i).map (bumpTerm (M.take x) ρ' i) = Pl ++ [omega G'] := by
      rw [hA, List.map_append, List.map_singleton, hbjl']
      congr 1; exact List.map_congr_left hearly
    have hmapM : (children M i).map (bumpTerm M ρ i) = Pl ++ [omega G] ++ XI.map (bumpTerm M ρ i) := by
      rw [hXI, hA]; simp [hbjl, hPldef]
    have hsP : ∀ q ∈ Pl, Single q := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hjb : col M j = bump M i := hAb j (hA0T j hj)
      have := isOT_bumpTerm hG i j
      unfold bumpTerm at this ⊢; rw [if_pos hjb] at this ⊢
      exact single_omega (by
        apply isOT_sumN; intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht; exact hG.ot_o k (mem_children hk).2)
    have hdecP := hTD i h1 h2
    rw [hmapM, nzs_append, nzs_append, nzs_eq_self (fun t ht => single_ne_z (hsP t ht)),
      nzs_single (omega_ne_z G)] at hdecP
    have hpre := (List.pairwise_append.mp (List.pairwise_append.mp hdecP).1)
    have hpP : Pl.Pairwise (fun a b => b ≤ a) := hpre.1
    have hPt : ∀ q ∈ Pl, omega G ≤ q := fun q hq => hpre.2.2 q hq _ (by simp)
    have hsL : ∀ t ∈ Pl ++ [omega G'], Single t := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hsP t ht
      · simp at ht; rw [ht]; exact single_omega hG'ot
    have hp'ot : isOT (sumN (one :: Pl ++ [omega G'])) = true := by
      apply isOT_sumN; intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact (hsL t ht).1
    have ev' : ρ'.v i = add V (omega (sumN (one :: Pl ++ [omega G']))) := by
      rw [ev'0, hmapT, ← List.cons_append, sf_ot (isOT_add hVot (isOT_omega hp'ot))]
    have hv'ot : isOT (ρ'.v i) = true := by rw [ev']; exact isOT_add hVot (isOT_omega hp'ot)
    refine ⟨hv'ot, ?_⟩
    rcases hGrel with hS | ⟨hWk, k, hk, w, y, hw, hok, hkx⟩
    · -- the strong case
      -- no collapse: a bump child with the only child `x` has `v(x) = 0`
      have hexcl : ∀ j ∈ children M i, col M j = bump M i → children M j = [x] → ρ.v x = z := by
        intro j hj _ hjx
        by_contra hvx
        have hxj : x ∈ children M j := by rw [hjx]; simp
        have hjxlt : j < x := (mem_children hxj).1
        have hjT : j ∈ children (M.take x) i := by
          rw [children_take, List.mem_filter]; exact ⟨hj, by simpa using hjxlt⟩
        have hjjl : j = jl := by
          rcases Nat.lt_trichotomy j jl with h | h | h
          · exfalso
            have hAx : Anc0 M j x := Anc0.step (mem_children_iff.mp hxj).2 (Anc0.refl j)
            have h1' := anc_between hAx jl (by omega) (by omega)
            have hpjl : par M 0 jl = some i := (mem_children_iff.mp hjlM).2
            have := (anc0_par h1' (by omega) hpjl).le
            have := (mem_children hj).1; omega
          · exact h
          · exfalso
            rw [hA] at hjT
            rcases List.mem_append.mp hjT with h' | h'
            · have := hA0lt j h'; omega
            · simp at h'; omega
        subst hjjl
        have hT' : children (M.take x) j = [] := by rw [children_take, hjx]; simp
        have hG'z : G' = z := by rw [hG'def, hT']; rfl
        have hox : ρ.o x = psi (ρ.v x) z z := o_of_no_counted hC (by omega) (hG.ot_v x (by omega))
          (fun c hc => by have := mem_children hc; omega)
        have hGx : G = psi (ρ.v x) z z := by
          rw [hGdef, hjx, List.map_singleton, sumN_singleton (single_o hC hG (by omega)), hox]
        rw [hG'z, hGx] at hS
        exact hvx (brelS_z_psi hS)
      have ht := brelS_omega hG'ot hGot hS
      have hp := brelS_p hsP hpP hPt (single_omega hG'ot) (single_omega hGot) ht
      have hsLM : ∀ t ∈ one :: (Pl ++ [omega G]), Single t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨rfl, z, z, rfl⟩
        · rcases List.mem_append.mp ht with ht | ht
          · exact hsP t ht
          · simp at ht; rw [ht]; exact single_omega hGot
      have hpM : BRelS (sumN (one :: Pl ++ [omega G'])) (sumN (one :: (children M i).map (bumpTerm M ρ i))) := by
        rw [hmapM]
        rcases hXIc with rfl | ⟨rfl, hxi⟩
        · simpa using hp
        · have hxc : children M x = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro c hc; have := mem_children hc; omega
          by_cases hxb : col M x = bump M i
          · have hbx : bumpTerm M ρ i x = one := by
              unfold bumpTerm; rw [if_pos hxb, hxc]
              simp only [List.map_nil, sumN_nil]
              rw [omega_small (T.z_lt_psi _ _ _)]; rfl
            simp only [List.map_cons, List.map_nil, hbx]
            rw [show one :: (Pl ++ [omega G] ++ [one]) = (one :: (Pl ++ [omega G])) ++ [one] from rfl,
              sumN_snoc_ot (t := one) hsLM ⟨rfl, z, z, rfl⟩, add_one_eq_app]
            apply brelS_tail hp
            intro hz
            have := two_le_sumN_one_cons (l := Pl ++ [omega G]) (by simp)
              (fun t ht => hsLM t (List.mem_cons_of_mem _ ht))
            have hz' : sumN (one :: (Pl ++ [omega G])) = z := hz
            rw [hz'] at this
            exact absurd this (not_le_of_gt (T.z_lt_psi _ _ _))
          · have hbx : bumpTerm M ρ i x = z := by unfold bumpTerm; rw [if_neg hxb]
            simp only [List.map_cons, List.map_nil, hbx]
            rw [show one :: (Pl ++ [omega G] ++ [z]) = (one :: (Pl ++ [omega G])) ++ [z] from rfl,
              sumN_snoc_z (fun t ht => (hsLM t ht).1)]
            exact hp
      have hW := brelS_lhdE (brelS_omega hp'ot hpot hpM)
      by_cases hWE : omega (sumN (one :: (children M i).map (bumpTerm M ρ i))) < E0
      · left
        rw [ev', ev]
        apply v_strong hVot (single_omega hp'ot) (single_omega hpot) hW
        intro r hr _ hlt
        exact lhd_lt_small (isOT_mem_summands hVot hr) hWE hlt
      · have hSG : StrongG M x ρ i := by
          refine ⟨ρ', hC', fun j hjT hjb => ?_⟩
          rw [hA] at hjT
          rcases List.mem_append.mp hjT with hj0 | hj0
          · obtain ⟨hch, ho, -⟩ := early_sib hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hi h2
              (mem_children_take (hA0T j hj0)).2 hjlT (hA0lt j hj0)
            rw [hch, List.map_congr_left ho]
            exact brelS_refl
          · simp at hj0; subst hj0; exact hS
        rcases hAbs ρ' hC' i h1 h2 hexcl (Or.inl hSG) with habs | hwk
        · left
          rw [ev', ev]
          apply v_strong hVot (single_omega hp'ot) (single_omega hpot) hW
          intro r hr hn hlt
          apply habs r hr _ hlt
          unfold bumpW
          rw [hmapT]
          simpa using hn
        · exact Or.inr hwk
    · -- the weak case (2026-10-25): `v′ ≤ v` from the sums, and `CntX` from the children (all bump children but `x`)
      by_cases hli : LhdE (ρ'.v i) (ρ.v i)
      · exact Or.inl hli
      have hkx' : (k = x ∧ children M jl = [x] ∧ ¬ LhdE (ρ'.v i) (ρ.v i)) ∨
          (k < x ∧ ρ'.o k ≠ ρ.o k ∧ ¬ LhdE (ρ'.v k) (ρ.v k)) := by
        rcases hkx with ⟨hk1, hk2⟩ | hk'
        · exact Or.inl ⟨hk1, hk2, hli⟩
        · exact Or.inr hk'
      have hwc := hWCb.at hi h1 h2 hCv hli hv'ot
      have hωle : omega G' ≤ omega G := omega_le_omega hG'ot hGot hWk
      have hotL : ∀ t ∈ one :: (Pl ++ [omega G']), isOT t = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · exact (hsL t ht).1
      have hotR : ∀ t ∈ one :: (Pl ++ [omega G]), isOT t = true := fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · rcases List.mem_append.mp ht with ht | ht
          · exact (hsP t ht).1
          · simp at ht; rw [ht]; exact isOT_omega hGot
      have hsum1 : sumN (one :: (Pl ++ [omega G'])) ≤ sumN (one :: (Pl ++ [omega G])) :=
        sumN_le2 (.cons (le_refl _) (forall2_le_snoc Pl hωle)) hotL hotR
      have hXIot : ∀ t ∈ XI.map (bumpTerm M ρ i), isOT t = true := fun t ht => by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG i d
      have hsum2 : sumN (one :: (Pl ++ [omega G])) ≤ sumN (one :: (children M i).map (bumpTerm M ρ i)) := by
        rw [hmapM, show one :: (Pl ++ [omega G] ++ XI.map (bumpTerm M ρ i)) =
          (one :: (Pl ++ [omega G])) ++ XI.map (bumpTerm M ρ i) from rfl]
        exact le_sumN_append _ _ hotR hXIot
      have hvle : ρ'.v i ≤ ρ.v i := by
        rw [ev', ev]
        exact add_le_add_single V (single_omega hp'ot).2 (single_omega hpot).2
          (omega_le_omega hp'ot hpot (le_trans hsum1 hsum2))
      have hvlt : ρ'.v i < ρ.v i := by
        rcases (le_iff _ _).mp hvle with h | h
        · exact h
        · exact absurd (Or.inl h) hli
      have h1v : one ≤ ρ'.v i := by
        rw [ev']
        exact le_trans (one_le_of_ne_z (single_ne_z (single_omega hp'ot))) (le_add_single V (single_omega hp'ot).2)
      have hwk : WkVA (ρ'.v i) (ρ.v i) := ⟨hvlt, h1v, hv'ot⟩
      have hTnc : ∀ c ∈ children (M.take x) i, ¬ Counted M i c := fun c hc hcnt => hcnt.1 (hAb c hc)
      refine Or.inr ⟨hwk, hwc, ?_⟩
      rcases hXIc with rfl | ⟨rfl, hxi⟩
      · refine Or.inl fun c hc => ?_
        rw [hXI, List.append_nil] at hc
        exact hTnc c hc
      · by_cases hxc : Counted M i x
        · obtain ⟨hub, hbp⟩ := shape_at hShape h1 h2 hjlM hjlb hk ⟨w, y, hw, hok⟩ hkx'
            (fun hkx => (hIH jl hjlM hjlb k hk hkx).2) hxi hxc
          refine Or.inr (Or.inr ⟨fun c hc hcnt => ?_, hub, hbp⟩)
          rw [hXI] at hc
          rcases List.mem_append.mp hc with hc | hc
          · exact absurd hcnt (hTnc c hc)
          · simp at hc; omega
        · refine Or.inl fun c hc => ?_
          rw [hXI] at hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hTnc c hc
          · simp at hc; rw [hc]; exact hxc

/-- **The bump-type `v` step of the drop** with the inductive forms (`bump_dropB2` of WfSdP2.lean). -/
theorem bump_dropBI {M : Mat} {x : Nat} (hx : x + 1 = M.length)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hAbs : BumpAbsCB2 M x ρ)
    (hShape : BumpWeakShapeI M x ρ ρ') (hWCb : WeakCSBump M x ρ ρ') :
    ∀ i, i < x → (∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, k < x →
        PO ρ ρ' k ∧ PV2 M ρ ρ' k) → ChgX M x false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      PV2 M ρ ρ' i := by
  intro i hi hIH hCv h1 h2
  obtain ⟨hot, hrel⟩ := bump_relBI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hKD hTD hAbs hShape hWCb hi hIH
    hCv h1 h2
  exact ⟨hrel, hot⟩

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
  (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ)
  (hHard : HardArgI M x ρ ρ' rk)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard

/-- `pv_of_hardW` with `PV2` / `WeakCS2` / `WCSP2`. -/
theorem pv_of_hardWI {i : Nat} (hi : i < x) (hWC : WeakCSUpg M x ρ ρ')
    (hBump : ChgX M x false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → PV2 M ρ ρ' i)
    (hX1 : ∀ k W, i + 1 = x → upg M i = some k → ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
      (∀ r ∈ summands (vOpt ρ (par M 1 i)), r < W → Lhd z r W) ∨
        WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one))
    (hup : ∀ k, upg (M.take x) i = some k → PV2 M ρ ρ' k ∧
      ∀ j ∈ children (M.take x) k, col (M.take x) j = bump (M.take x) k →
        ∀ k' ∈ children (M.take x) j, Single (ρ'.o k')) :
    PV2 M ρ ρ' i := by
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hiT : i < (M.take x).length := by omega
  have hiM : i < M.length := by omega
  have hoff := chg_off hx hC hG hC' hRk'
  by_cases hCv : ChgX M x false i
  swap
  · rw [PV2, (hoff i hi).2 hCv]
    exact ⟨Or.inl (Or.inl rfl), hG.ot_v i hiM⟩
  have h1 := chgx_e1 hCv
  by_cases h2 : entry M 2 i = 0
  swap
  · exact hBump hCv h1 h2
  -- the row-1 parent does not change
  have hV : vOpt ρ' (par (M.take x) 1 i) = vOpt ρ (par M 1 i) := by
    rw [par_take M 1 i hi]
    cases hp : par M 1 i with
    | none => rfl
    | some m =>
      show ρ'.v m = ρ.v m
      have hm := par_lt M 1 i m hp
      apply (hoff m (by omega)).2
      intro hCm
      exact (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCm).1 rfl (by omega) |>.2.2 i hi hp
  have hVot : isOT (vOpt ρ (par M 1 i)) = true := by
    cases hp : par M 1 i with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
  have hoot : ∀ k, ∀ j ∈ children M k, col M j = bump M k → ∀ k' ∈ children M j, isOT (ρ.o k') = true :=
    fun k j _ _ k' hk' => hG.ot_o k' (mem_children hk').2
  -- `v′(i)` when the upgrade is gone or absent
  have hv1 : upg (M.take x) i = none → ρ'.v i = sf (add (vOpt ρ (par M 1 i)) one) := by
    intro hu
    rw [(hC' i hiT).2]; unfold vRhs
    rw [entry_take M 1 hi, entry_take M 2 hi, if_neg h1, if_pos h2, hu, hV]
  by_cases hix : i + 1 < x
  · have hupT : upg (M.take x) i = upg M i := upg_take M hix
    cases hu : upg M i with
    | none =>
      have e1 := hv1 (by rw [hupT, hu])
      have e2 : ρ.v i = sf (add (vOpt ρ (par M 1 i)) one) := by
        rw [(hC i hiM).2]; unfold vRhs; rw [if_neg h1, if_pos h2, hu]
      rw [PV2, e1, ← e2]
      exact ⟨Or.inl (Or.inl rfl), hG.ot_v i hiM⟩
    | some k =>
      have huT : upg (M.take x) i = some k := by rw [hupT, hu]
      obtain ⟨hPVk, hook⟩ := hup k huT
      have ek : ρ.v i = ρ.v k := v_upg_eq hC hiM h1 h2 hu hVot (hoot k)
      have ek' : ρ'.v i = ρ'.v k := v_upg_eq hC' hiT (by rw [entry_take M 1 hi]; exact h1)
        (by rw [entry_take M 2 hi]; exact h2) huT (by rw [hV]; exact hVot)
        (fun j hj hjb k' hk' => (hook j hj hjb k' hk').1)
      unfold PV2
      rw [ek, ek']
      refine ⟨?_, hPVk.2⟩
      rcases hPVk.1 with h | ⟨hW, -, _⟩
      · exact Or.inl h
      · by_cases hlv : LhdE (ρ'.v k) (ρ.v k)
        · exact Or.inl hlv
        right
        refine ⟨hW, ?_, ?_⟩
        · by_cases hcs : CS (ρ'.v k)
          · exact Or.inl hcs
          · exact hWC i k hix h2 hu ek' ek hPVk hlv hcs
        obtain ⟨m, _, _, _, hcase⟩ := upg_spec hu
        rcases hcase with rfl | ⟨hA, hki⟩
        · left
          intro c hc _
          have := leaf_of_upg_next hR0 hu c (Anc0.step (mem_children_iff.mp hc).2 (Anc0.refl i))
          have := (mem_children hc).1; omega
        · exfalso
          have hk : k < x := by omega
          have hCk : ChgX M x false k := by
            by_contra hn
            have := (hoff k hk).2 hn
            rw [this] at hW; exact lt_irrefl' _ hW.1
          exact no_anc_upg hx hR0 hZ2 hSD hZ1 hUAT hUAB
            ((chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCk).1 rfl hk) hk hu hA hki
  · -- `i = x − 1`
    have hixe : i + 1 = x := by omega
    have huT : upg (M.take x) i = none := by
      have : i = x - 1 := by omega
      rw [this]; exact upg_take_last M (by omega) (by omega)
    have e1 := hv1 huT
    have hot1 : isOT (add (vOpt ρ (par M 1 i)) one) = true := isOT_add hVot rfl
    unfold PV2
    rw [e1, sf_ot hot1]
    refine ⟨?_, hot1⟩
    cases hu : upg M i with
    | none =>
      have e2 : ρ.v i = sf (add (vOpt ρ (par M 1 i)) one) := by
        rw [(hC i hiM).2]; unfold vRhs; rw [if_neg h1, if_pos h2, hu]
      rw [e2, sf_ot hot1]; exact Or.inl (Or.inl rfl)
    | some k =>
      have ek : ρ.v i = ρ.v k := v_upg_eq hC hiM h1 h2 hu hVot (hoot k)
      have hk := upg_lt hiM hu
      obtain ⟨m, hm1, hm2, hcol, _⟩ := upg_spec hu
      have hk1 : entry M 1 k ≠ 0 := by
        have : entry M 1 k = (col M k).2.1 := rfl
        rw [this, hcol]; exact h1
      have hk2 : entry M 2 k ≠ 0 := by
        have : entry M 2 k = (col M k).2.2 := rfl
        rw [this, hcol]; simp
      have hVk : vOpt ρ (par M 1 k) = vOpt ρ (par M 1 i) := by rw [hm1, hm2]
      obtain ⟨sW, yW, hvk, hWot, hW1⟩ := v_bump_form hC hk hk1 hk2 (by rw [hVk]; exact hVot) (hoot k)
      rw [hVk] at hvk
      rw [ek, hvk]
      by_cases hR : ∀ r ∈ summands (vOpt ρ (par M 1 i)), r < psi sW yW z → Lhd z r (psi sW yW z)
      · have := v_frame_xm1 hVot hWot hW1 (fun r hr _ hlt => hR r hr hlt)
        rw [sf_ot hot1] at this
        exact Or.inl this
      · -- the weak alternative: `v′ = V + 1 < V + W`, `x` is the only possible counted child
        have hwc := (hX1 k _ hixe hu hvk (by simp)).resolve_left hR
        rcases (le_iff _ _).mp (add_le_add_single (vOpt ρ (par M 1 i)) ⟨z, z, rfl⟩ ⟨sW, yW, rfl⟩ hW1)
          with hlt | heq
        · refine Or.inr ⟨⟨hlt, le_add_single _ ⟨z, z, rfl⟩, hot1⟩, hwc, ?_⟩
          by_cases hxc : par M 0 x = some i
          · by_cases hnbi : NBPar M i
            · exact Or.inr (Or.inl ⟨fun c hc _ => by have := mem_children hc; omega, hnbi,
                k, _, by omega, hu, hvk, by simp, hR⟩)
            · unfold NBPar at hnbi
              push Not at hnbi
              obtain ⟨p, g, hp, hg, hb⟩ := hnbi
              have hi2 : M.length - 2 = i := by omega
              refine Or.inr (Or.inr ⟨fun c hc _ => by have := mem_children hc; omega, ?_, ?_⟩)
              · rw [hi2]; exact ⟨k, _, by omega, hu, hvk, by simp, hR⟩
              · rw [BadPos, hi2]
                exact ⟨p, g, hp, hg, hb, by
                  rw [show M.length - 1 = x by omega]
                  exact Anc0.step hxc (Anc0.step hp (Anc0.step hg (Anc0.refl g)))⟩
          · refine Or.inl fun c hc _ => hxc ?_
            have := mem_children hc
            obtain rfl : c = x := by omega
            exact (mem_children_iff.mp hc).2
        · exact Or.inl (Or.inl heq)

/-- **The drop lemma with `PV2`** (`drop_all_hardW` with `WCS2` in the weak alternative) (modulo the bump-type frames and the absorption at `x − 1`): at every column of
`M.take x`, `o` and `v` are `⊴` the values in `M` or weakly below them, and standard. -/
theorem drop_all_hardWI
    (hBump : ∀ i, i < x → (∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, k < x →
        PO ρ ρ' k ∧ PV2 M ρ ρ' k) → ChgX M x false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → PV2 M ρ ρ' i)
    (hWCu : WeakCSUpg M x ρ ρ')
    (hX1 : ∀ i k W, i + 1 = x → upg M i = some k → ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
      (∀ r ∈ summands (vOpt ρ (par M 1 i)), r < W → Lhd z r W) ∨
        WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)) :
    ∀ i, i < x → PO ρ ρ' i ∧ PV2 M ρ ρ' i := by
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have key : ∀ N, ∀ i, i < x → (rk true i ≤ N → PO ρ ρ' i) ∧ (rk false i ≤ N → PV2 M ρ ρ' i) := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      have hPV : ∀ i, i < x → rk false i ≤ N → PV2 M ρ ρ' i := by
        intro i hi hN
        obtain ⟨_, _, hR⟩ := hRk' i (by omega)
        apply pv_of_hardWI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard hi hWCu
        · intro hCv h1 h2
          apply hBump i hi _ hCv h1 h2
          intro j hj hjb k hk hkx
          have hjx : j < x := by have := (mem_children hk).1; omega
          have hjT : j ∈ children (M.take x) i := by
            rw [children_take, List.mem_filter]; exact ⟨hj, by simpa using hjx⟩
          have hkT : k ∈ children (M.take x) j := by
            rw [children_take, List.mem_filter]; exact ⟨hk, by simpa using hkx⟩
          have hlt := (hR (by rw [entry_take M 1 hi]; exact h1)).2.2 (by rw [entry_take M 2 hi]; exact h2)
            j hjT (by rw [col_take M hjx, bump_take M hi]; exact hjb) k hkT
          have hlt2 := (hRk' k (by omega)).1
          exact ⟨(ih _ (by omega) k hkx).1 (Nat.le_refl _), (ih _ (by omega) k hkx).2 (Nat.le_refl _)⟩
        · exact fun k W => hX1 i k W
        · intro k hk
          have h1 : entry (M.take x) 1 i ≠ 0 := by
            intro he; unfold upg at hk; rw [if_pos (Or.inl he)] at hk; cases hk
          have h2 : entry (M.take x) 2 i = 0 := by
            by_contra he
            have := upg_target_e2 hk
            unfold upg at hk
            split at hk
            · cases hk
            · rename_i hc
              have hz := hZ2 i
              rw [entry_take M 2 hi] at he hc
              exact hc (Or.inr (Or.inl (by omega)))
          have hlt := (hR h1).2.1 h2 k hk
          have hkx : k < x := by have := upg_lt (show i < (M.take x).length by omega) hk; omega
          refine ⟨(ih _ (by omega) k hkx).2 (Nat.le_refl _), fun j hj hjb k' hk' => ?_⟩
          have hk'x : k' < x := by have := (mem_children hk').2; omega
          have hk1 : entry (M.take x) 1 k ≠ 0 := by
            obtain ⟨m, _, _, hcol, _⟩ := upg_spec hk
            have : entry (M.take x) 1 k = (col (M.take x) k).2.1 := rfl
            rw [this, hcol]; exact h1
          have hk2 : entry (M.take x) 2 k ≠ 0 := by
            obtain ⟨m, _, _, hcol, _⟩ := upg_spec hk
            have : entry (M.take x) 2 k = (col (M.take x) k).2.2 := rfl
            rw [this, hcol]; simp
          have hlt2 := (hRk' k (by omega)).2.2 hk1 |>.2.2 hk2 j hj hjb k' hk'
          exact ((ih _ (by omega) k' hk'x).1 (Nat.le_refl _)).2
      refine fun i hi => ⟨fun hN => ?_, hPV i hi⟩
      obtain ⟨hvo, hc, _⟩ := hRk' i (by omega)
      apply po_of_hardI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard hi
      · exact hPV i hi (by omega)
      · intro c hcT hcnt
        have hlt := hc c hcT hcnt.1 hcnt.2
        have hcx : c < x := by have := (mem_children hcT).2; omega
        have hlt2 := (hRk' c (by omega)).1
        exact ⟨(ih _ (by omega) c hcx).1 (Nat.le_refl _), (ih _ (by omega) c hcx).2 (Nat.le_refl _)⟩
      · intro c hcx hlt
        have hlt2 := (hRk' c (by omega)).1
        exact ⟨(ih _ (by omega) c hcx).1 (Nat.le_refl _), (ih (rk true c) (by omega) c hcx).2 (by omega)⟩
  intro i hi
  exact ⟨(key _ i hi).1 (Nat.le_refl _), (key _ i hi).2 (Nat.le_refl _)⟩

end

/-- **The drop conclusion `PO ∧ PV2`** from `HardArgI`, the bump inputs and the absorption at `x − 1`, without
`VSmallNew` (`drop_all_hardW2B` of WfSdP2.lean). -/
theorem drop_all_hardWIB {M : Mat} {x : Nat} (hx : x + 1 = M.length)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
    (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ)
    (hHard : HardArgI M x ρ ρ' rk)
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hAbs : BumpAbsCB2 M x ρ)
    (hShape : BumpWeakShapeI M x ρ ρ') (hWCb : WeakCSBump M x ρ ρ') (hWCu : WeakCSUpg M x ρ ρ')
    (hX1 : ∀ i k W, i + 1 = x → upg M i = some k → ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
      (∀ r ∈ summands (vOpt ρ (par M 1 i)), r < W → Lhd z r W) ∨
        WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)) :
    ∀ i, i < x → PO ρ ρ' i ∧ PV2 M ρ ρ' i :=
  drop_all_hardWI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard
    (bump_dropBI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hKD hTD hAbs hShape hWCb) hWCu hX1

/-- **`VSmallNew` from the drop conclusion** (`PV2` at every column before `x`) and `VSmallF` of `M`. -/
theorem vsmallNew_of_drop {M : Mat} {x : Nat} (hx : x + 1 = M.length)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M)
    {ρ ρ' : Valn} (hG : Good3 M ρ) (hVS : VSmallF M ρ)
    (hD : ∀ i, i < x → PV2 M ρ ρ' i) : VSmallNew M x ρ ρ' := by
  intro i hi Lc cs hcl hne
  have hiM : i < M.length := by omega
  have hcsT : cs ∈ children (M.take x) i := by
    have : cs ∈ CL (M.take x) i := by rw [hcl]; simp
    exact cl_mem_children this
  have hcsx : cs < x := by have := (mem_children hcsT).2; rw [List.length_take] at this; omega
  have hpar : par M 0 cs = some i := by
    have := (mem_children_iff.mp hcsT).2
    rwa [par_take M 0 cs hcsx] at this
  obtain ⟨Tl, hTl⟩ := cl_prefix hx hR0 hZ2 hSD hZ1 hUAT hi
  have hfr := hVS i hiM Lc cs Tl (by rw [hTl, hcl]; simp)
  exact vsmallNew_at (hG.ot_v i hiM) hpar (hD cs hcsx) hne hfr

/-- **`HardArg` from its inductive form and the drop conclusion.** -/
theorem hardArg_of_I {M : Mat} {x : Nat} (hx : x + 1 = M.length)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
    (hD : ∀ i, i < x → PO ρ ρ' i ∧ PV2 M ρ ρ' i) (hI : HardArgI M x ρ ρ' rk) : HardArg M x ρ ρ' := by
  intro i hi Lc cs hcl s y' y hs' hs has ht' ht hhi
  have hcsT : cs ∈ children (M.take x) i ∧ Counted (M.take x) i cs := by
    have : cs ∈ CL (M.take x) i := by rw [hcl]; simp
    unfold CL at this; rw [List.mem_filter] at this; exact ⟨this.1, by simpa using this.2⟩
  have hcsx : cs < x := by have := (mem_children hcsT.1).2; rw [List.length_take] at this; omega
  have hv' : ρ'.v i = ρ.v i := by
    apply (chg_off hx hC hG hC' hRk' i hi).2
    intro hCv
    have hT := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl hi
    exact hT.2.1 cs hcsT.1 hcsT.2
  exact hI i hi Lc cs hcl hv' (hD cs hcsx).1 (hD cs hcsx).2 (fun c hc _ => hD c hc) s y' y hs' hs has ht' ht hhi

/-- The four remaining inputs of the drop lemma at the canonical last drop: `HardArgI` in place of `hard`, no `vst`. -/
structure DropInputsI (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop where
  hard : HardArgI M (M.length - 1) ρ (drop1 M (M.length - 1) rk) rk
  shape : BumpWeakShapeI M (M.length - 1) ρ (drop1 M (M.length - 1) rk)
  wcb : WeakCSBump M (M.length - 1) ρ (drop1 M (M.length - 1) rk)
  wcu : WeakCSUpg M (M.length - 1) ρ (drop1 M (M.length - 1) rk)
  ab : BumpAbsCB2 M (M.length - 1) ρ
  ua : ∀ i k W, i + 1 = M.length - 1 → upg M i = some k →
    ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
      (∀ q ∈ summands (vOpt ρ (par M 1 i)), q < W → Lhd z q W) ∨
        WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)

/-- The residual: the four inputs at every standard matrix. -/
def HDropInputsI : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk → DropInputsI M ρ rk

theorem DropInputsV3.toI {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (R : DropInputsV3 M ρ rk) :
    DropInputsI M ρ rk := ⟨HardArg.toI R.hard rk, BumpWeakShapeSrcB.toI R.ws.1, WeakCS2.toBump R.ws.2, WeakCS2.toUpg R.ws.2, R.ab, R.ua⟩

/-- The five inputs of `DropInputsV3` from the four of `DropInputsI`. -/
theorem dropInputsV3_of_I {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (S : SInv M) (I : Inv3V3 M ρ rk) (hl : 2 ≤ M.length) (R : DropInputsI M ρ rk) :
    DropInputsV3 M ρ rk := by
  have hx : M.length - 1 + 1 = M.length := by omega
  have hcnt := counted_take_last (M := M) (by omega) S.r0p S.z2 S.sibDec S.z1c S.uat
  have hR : Rk (M.take (M.length - 1)) rk := rk_take (by omega) I.rank hcnt
  have hD := drop_all_hardWIB hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good
    (cons_of_rk hR) hR I.vs I.fc I.fo R.hard I.kd I.td R.ab R.shape R.wcb R.wcu R.ua
  exact ⟨hardArg_of_I hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good (cons_of_rk hR) hR hD R.hard,
    vsmallNew_of_drop hx S.r0p S.z2 S.sibDec S.z1c S.uat I.good I.vs (fun i hi => (hD i hi).2),
    ⟨shapeSrcB_of_I R.shape (fun i hi => (hD i hi).2), weakCS2_of_drop (fun i hi => (hD i hi).2)⟩, R.ab, R.ua⟩

/-- **`HDropInputsV3` from the four inputs** (`vst` is proved; `hard` in its inductive form). -/
theorem hDropInputsV3_of_I (h : HDropInputsI) : HDropInputsV3 :=
  fun M ρ rk hM hS hl I => dropInputsV3_of_I (sInv_std hM hS) I hl (h M ρ rk hM hS hl I)

/-! ## The shape of the weak sources at `k = x − 1` -/

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk'

/-- **A weak change at `x − 1`**: if `v′(x − 1)` is not `⊴ v(x − 1)` and `x` is not a child of `x − 1`, then `x − 1`
upgrades and its upgrade fails the absorption (`UpgBad`). (A strong absorption gives `⊴`, `v_frame_xm1`.) -/
theorem upgBad_of_weak_last {i : Nat} (hixe : i + 1 = x) (hlv : ¬ LhdE (ρ'.v i) (ρ.v i))
    (hnx : x ∉ children M i) : UpgBad M ρ i := by
  have hi : i < x := by omega
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hiT : i < (M.take x).length := by omega
  have hiM : i < M.length := by omega
  have hoff := chg_off hx hC hG hC' hRk'
  have hCv : ChgX M x false i := by
    by_contra hn; exact hlv (Or.inl ((hoff i hi).2 hn))
  have h1 := chgx_e1 hCv
  have hu' : ∃ k, upg M i = some k := by
    rcases chgX_false_cases hCv rfl with ⟨_, hu⟩ | ⟨_, hxk, _⟩ | ⟨m, hm, hCm⟩ | ⟨k2, hu, _⟩ |
      ⟨j', _, _, hj', _⟩
    · have hxi : x - 1 = i := by omega
      rw [hxi] at hu
      cases hu0 : upg M i with
      | none => exact absurd hu0 hu
      | some k => exact ⟨k, rfl⟩
    · exact absurd hxk hnx
    · exfalso
      have hm' := par_lt M 1 i m hm
      exact (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCm).1 rfl (by omega) |>.2.2 i hi hm
    · exact ⟨k2, hu⟩
    · exfalso
      have := mem_children hj'
      have hjx : j' = x := by omega
      rw [hjx] at hj'; exact hnx hj'
  obtain ⟨k, hu⟩ := hu'
  have h2 : entry M 2 i = 0 := by
    have := (upg_e12 hu).2
    have := hZ2 i
    omega
  have hV : vOpt ρ' (par (M.take x) 1 i) = vOpt ρ (par M 1 i) := by
    rw [par_take M 1 i hi]
    cases hp : par M 1 i with
    | none => rfl
    | some m =>
      show ρ'.v m = ρ.v m
      have hm := par_lt M 1 i m hp
      apply (hoff m (by omega)).2
      intro hCm
      exact (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCm).1 rfl (by omega) |>.2.2 i hi hp
  have hVot : isOT (vOpt ρ (par M 1 i)) = true := by
    cases hp : par M 1 i with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
  have hoot : ∀ k, ∀ j ∈ children M k, col M j = bump M k → ∀ k' ∈ children M j, isOT (ρ.o k') = true :=
    fun k j _ _ k' hk' => hG.ot_o k' (mem_children hk').2
  have huT : upg (M.take x) i = none := by
    have : i = x - 1 := by omega
    rw [this]; exact upg_take_last M (by omega) (by omega)
  have e1 : ρ'.v i = sf (add (vOpt ρ (par M 1 i)) one) := by
    rw [(hC' i hiT).2]; unfold vRhs
    rw [entry_take M 1 hi, entry_take M 2 hi, if_neg h1, if_pos h2, huT, hV]
  have ek : ρ.v i = ρ.v k := v_upg_eq hC hiM h1 h2 hu hVot (hoot k)
  have hk := upg_lt hiM hu
  obtain ⟨m, hm1, hm2, hcol, _⟩ := upg_spec hu
  have hk1 : entry M 1 k ≠ 0 := by
    have : entry M 1 k = (col M k).2.1 := rfl
    rw [this, hcol]; exact h1
  have hk2 : entry M 2 k ≠ 0 := by
    have : entry M 2 k = (col M k).2.2 := rfl
    rw [this, hcol]; simp
  have hVk : vOpt ρ (par M 1 k) = vOpt ρ (par M 1 i) := by rw [hm1, hm2]
  obtain ⟨sW, yW, hvk, hWot, hW1⟩ := v_bump_form hC hk hk1 hk2 (by rw [hVk]; exact hVot) (hoot k)
  rw [hVk] at hvk
  refine ⟨k, psi sW yW z, by omega, hu, hvk, by simp, fun hR => hlv ?_⟩
  rw [e1, ek, hvk]
  exact v_frame_xm1 hVot hWot hW1 (fun r hr _ hlt => hR r hr hlt)

/-- **The shape of the weak sources, deep form**: `BumpWeakShapeI` only for a weak source `k` with `k + 1 < x`. -/
def BumpWeakShapeD (M : Mat) (x : Nat) (ρ ρ' : Valn) : Prop :=
  ∀ i, entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → ∀ j ∈ children M i, col M j = bump M i →
    ∀ k ∈ children M j, (∃ w y, w ≠ z ∧ ρ.o k = psi w y z) →
      k + 1 < x → ρ'.o k ≠ ρ.o k → ¬ LhdE (ρ'.v k) (ρ.v k) → PV2 M ρ ρ' k →
      (∀ c ∈ children M k, ¬ Counted M k c) →
      x ∈ children M i → Counted M i x → UpgBad M ρ (M.length - 2) ∧ BadPos M

omit hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' in
theorem BumpWeakShapeI.toD (h : BumpWeakShapeI M x ρ ρ') : BumpWeakShapeD M x ρ ρ' :=
  fun i h1 h2 j hj hjb k hk hok hkx hne hlv hPV hnc hxi hxc =>
    h i h1 h2 j hj hjb k hk hok (by omega) hne hlv hPV hnc hxi hxc

/-- **The shape at `k = x − 1` is proved**: `BumpWeakShapeI` from its deep form. At `k = x − 1` the weak change gives
`UpgBad` (`upgBad_of_weak_last`), and `x − 1` is a child of the bump child `j` of `i`, which is `BadPos`. -/
theorem shapeI_of_D (h : BumpWeakShapeD M x ρ ρ') : BumpWeakShapeI M x ρ ρ' := by
  intro i h1 h2 j hj hjb k hk hok hkx hne hlv hPV hnc hxi hxc
  by_cases hk1 : k + 1 < x
  · exact h i h1 h2 j hj hjb k hk hok hk1 hne hlv hPV hnc hxi hxc
  · have hke : k + 1 = x := by omega
    have hpk : par M 0 k = some j := (mem_children_iff.mp hk).2
    have hpj : par M 0 j = some i := (mem_children_iff.mp hj).2
    have hpx : par M 0 x = some i := (mem_children_iff.mp hxi).2
    have hnx : x ∉ children M k := by
      intro hxk
      have e := (mem_children_iff.mp hxk).2
      rw [hpx] at e
      have hik : i = k := by simpa using e
      have := (mem_children hj).1
      have := (mem_children hk).1
      omega
    have hub := upgBad_of_weak_last hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hke hlv hnx
    have e2 : M.length - 2 = k := by omega
    refine ⟨by rw [e2]; exact hub, ?_⟩
    rw [BadPos, e2]
    exact ⟨j, i, hpk, hpj, hjb, by
      rw [show M.length - 1 = x by omega]
      exact Anc0.step hpx (Anc0.refl i)⟩

end

/-! ## `hard`: descent to the components above the old child -/

/-- **Descent for `HardArg`.** Let `ψ_s(y′) ◁ ψ_s(y)` with the high part of `y′` below that of `y`, and `a ≤ s`. If
every component `g` of `y′` at the level `a` that lies above the old child `ψ_s(y)` and has a head subscript above `s`
is at most `H s y′`, then every component of `y′` at the level `a` is at most `H s y′`.
(A bad component `g ≤ ψ_s(y)` gives, by `◁` at `c = g`, a smaller bad component; a bad `g = ψ_s(β) + γ > ψ_s(y)` gives
the bad component `β ≥ y > H s y′`.) -/
theorem hard_descent {a s y' y : T} (hc' : isOT (psi s y' z) = true) (has : ¬ lt s a = true)
    (hl : Lhd z (psi s y' z) (psi s y z)) (hy0 : y' ≠ z)
    (hhi : (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1)
    (hgap : ∀ g ∈ comps a y', psi s y z < g → lt s (lev g) = true → g ≤ H s y') :
    ∀ g ∈ comps a y', g ≤ H s y' := by
  have hcθ : head (psi s y' z) < psi (succ s) z z := psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_self s))
  -- `H s y′ < y`
  have hHy : H s y' < y := by
    have h1 : H s y' < (split y (psi (succ s) z z)).1 := by
      rw [H_eq hc']
      apply app_lt_of_lt_hi hhi (split_fst_ge _ y)
      split
      · exact Or.inl rfl
      · exact Or.inr hcθ
    have h2 : (split y (psi (succ s) z z)).1 ≤ y := by
      have := le_app_self (split y (psi (succ s) z z)).1 (split y (psi (succ s) z z)).2
      rwa [split_app] at this
    exact lt_of_lt_of_le h1 h2
  -- `ψ_s(y′) ≤ H s y′`
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have key : ∀ n, ∀ g ∈ comps a y', size g ≤ n → g ≤ H s y' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro g hg hn
      by_contra hbad
      have hbad' : H s y' < g := not_le.mp hbad
      have hgc : g ∈ comps a (psi s y' z) := by
        simp only [comps, if_neg has, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inr (Or.inl hg))
      by_cases h1 : g ≤ psi s y z
      · obtain ⟨d, hd, hgd⟩ := hl.2 a g (lt_of_le_of_lt hpH hbad') h1 g hgc
        simp only [Gc, comps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with hd | hd
        · have hdv : d ∈ comps a y' := comps_trans hg d hd
          have hsd : size d < size g := size_comps hd
          exact hbad (le_trans hgd (ih (size d) (by omega) d hdv (le_refl _)))
        · subst hd
          exact absurd (lt_of_le_of_lt (z_le _) hbad') (not_lt.mpr hgd)
      · have h1' : psi s y z < g := not_le.mp h1
        cases g with
        | z => exact absurd h1' (T.not_lt_z _)
        | psi e β γ =>
          rcases psi_lt_psi.mp h1' with h | ⟨h, hyβ⟩ | ⟨h, hyβ, _⟩
          · exact hbad (hgap _ hg h1' h)
          · subst h
            have hβg : β ∈ comps a (psi s β γ) := by
              simp only [comps, if_neg has, List.mem_append, List.mem_cons]
              exact Or.inl (Or.inl trivial)
            have hβ : β ∈ comps a y' := comps_trans hg β hβg
            have hsβ : size β < size (psi s β γ) := size_comps hβg
            have := ih (size β) (by omega) β hβ (le_refl _)
            exact absurd (lt_trans hHy hyβ) (not_lt.mpr this)
          · subst h; subst hyβ
            have hβg : y ∈ comps a (psi s y γ) := by
              simp only [comps, if_neg has, List.mem_append, List.mem_cons]
              exact Or.inl (Or.inl trivial)
            have hβ : y ∈ comps a y' := comps_trans hg y hβg
            have hsβ : size y < size (psi s y γ) := size_comps hβg
            have := ih (size y) (by omega) y hβ (le_refl _)
            exact absurd hHy (not_lt.mpr this)
  exact fun g hg => key (size g) g hg (le_refl _)

/-- **The old side of the gap.** In `hard_descent`, a component of `y′` at the level `s` is below `y′ ≤ H s y′`
(`ψ_s(y′)` is standard); and by `◁` at `c = ψ_s(y)`, a component above `ψ_s(y)` is at most `B`, or at most `y`, or at
most a component of `y`, hence at most `H s y` (the old value `ψ_a(H s y)` is standard). A component at most `B` is
below `y′`. So only the components that are not components at the level `s`, lie above `ψ_s(y)` and above `B`, have a
head subscript above `s` and are at most `H s y` remain. -/
theorem hard_descent2 {a s y' y B : T} (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hhi : (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1)
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hgap : ∀ g ∈ comps a y', g ∉ comps s y' → psi s y z < g → lt s (lev g) = true → g ≤ H s y → B < g →
      g ≤ H s y') :
    ∀ g ∈ comps a y', g ≤ H s y' := by
  have hy0 : y' ≠ z := by
    rintro rfl; exact T.not_lt_z _ hBy
  apply hard_descent hc' has hl hy0 hhi
  intro g hg h1 h2
  by_cases hgs : g ∈ comps s y'
  · exact le_trans (le_of_lt (comps_lt hc' g hgs)) (le_H hc')
  by_cases hgB : g ≤ B
  · exact le_trans hgB (le_trans (le_of_lt hBy) (le_H hc'))
  have hBg : B < g := not_le.mp hgB
  have hgc : g ∈ comps a (psi s y' z) := by
    simp only [comps, if_neg has, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inl hg))
  obtain ⟨d, hd, hgd⟩ := hl.2 a (psi s y z) hl.1 (le_refl _) g hgc
  simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (hd | hd | hd) | hd
  · subst hd; exact hgap g hg hgs h1 h2 (le_trans hgd (le_H hc)) hBg
  · have hdH : d ∈ comps a (H s y) := by
      rw [H_eq hc, comps_app]
      by_cases hlo : (split y (psi (succ s) z z)).2 = z
      · have e := split_app (psi (succ s) z z) y
        rw [hlo, app_z_right] at e
        rw [e]
        exact List.mem_append_left _ hd
      · rw [if_neg hlo]
        apply List.mem_append_right
        simp only [comps, if_neg has, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inr (Or.inl hd))
    exact hgap g hg hgs h1 h2 (le_trans hgd (le_of_lt (comps_lt hold d hdH))) hBg
  · rcases hfr d hd with h | h
    · exfalso
      have h0 : psi s z z ≤ psi s y z := by
        rcases (le_iff _ _).mp (z_le y) with h0 | h0
        · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
        · rw [← h0]
      exact lt_irrefl _ (lt_of_lt_of_le h1 (le_trans hgd (le_trans h h0)))
    · exact le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc'))
  · subst hd; exact absurd (lt_of_le_of_lt (z_le _) h1) (not_lt.mpr hgd)

/-- **The components of a subscript at the top level.** Let the two states be `y′ = P + ψ_{e′}(b′) + R′` and
`y = P + ψ_e(b) + R` with `s < e′` and `e′ ⊴ e` (`e′ = e` or `e′ ◁ e`), let `ψ_s(y′) ◁ ψ_s(y)`, let the old value `ψ_a(H s y)` be standard and
the components of `s` at the level `a` be at most `Ω_s` or `B < y′`. Then every component of `e′` at the level `a` is
at most `H s y′`. (A bad component `g` is at most `H s y` by `◁` at `c = ψ_s(y)`, so `g = P + g₂` with the head
subscript `ε` of `g₂` in `(e′, e]` (`ε = e′` is excluded by the sizes); this is impossible if `e′ = e`, and if
`e′ ◁ e`, the definition of `◁` at `c = ε` gives a component of `ε`, a smaller bad component.) -/
theorem hard_main {a s y' y B P R' b' b R e' e : T}
    (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hse : s < e')
    (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hy' : y' = app P (psi e' b' R')) (hy : y = app P (psi e b R))
    (hee : LhdE e' e) :
    ∀ g ∈ comps a e', g ≤ H s y' := by
  have hy0 : y' ≠ z := by rintro rfl; exact T.not_lt_z _ hBy
  have hae : ¬ lt e' a = true := fun h =>
    lt_irrefl _ (lt_trans (lt_of_le_of_lt (not_lt.mp has) hse) (show e' < a from h))
  have hee' : e' ≤ e := hee.elim (fun h => le_of_eq h) (fun h => le_of_lt h.1)
  have hse2 : s < e := lt_of_lt_of_le hse hee'
  -- `ψ_s(y′) ≤ H s y′`
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have hΩs : psi s z z ≤ psi s y' z := by
    rcases (le_iff _ _).mp (z_le y') with h0 | h0
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
    · rw [← h0]
  -- the components of `e′` are components of `y′`
  have hsub : ∀ g ∈ comps a e', g ∈ comps a y' := by
    intro g hg
    rw [hy', comps_app]
    apply List.mem_append_right
    simp only [comps, if_neg hae, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inr hg))
  -- the structure of `H s y`: `P` followed by a term with head subscript `e`
  have hyot : isOT y = true := isOT_arg hc
  have hebθ : ¬ psi e b z < psi (succ s) z z := by
    rw [psi_lt_psi_z_iff]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl _ (lt_of_lt_of_le hse2 (lt_succ_iff.mp h))
    · exact T.not_lt_z _ h
  have hθ : ∀ q ∈ summands (app P (psi e b z)), ¬ q < psi (succ s) z z := by
    intro q hq
    rw [summands_app, List.mem_append] at hq
    rcases hq with hq | hq
    · have hge : head (psi e b R) ≤ q := summand_ge_of_app (by rw [← hy]; exact hyot) hq
      exact fun h => hebθ (lt_of_le_of_lt hge h)
    · simp only [summands, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; exact hebθ
  have hH : ∃ Y, H s y = app P (psi e b Y) := by
    refine ⟨app (split R (psi (succ s) z z)).1
      (if (split y (psi (succ s) z z)).2 = z then z else psi s y z), ?_⟩
    rw [H_eq hc]
    have e1 : y = app (app P (psi e b z)) R := by
      rw [hy, app_assoc]; rfl
    have e2 : (split y (psi (succ s) z z)).1 =
        app (app P (psi e b z)) (split R (psi (succ s) z z)).1 := by
      conv => lhs; rw [e1, split_app_hi R hθ]
    rw [e2, app_assoc, app_assoc]; rfl
  obtain ⟨Y, hHY⟩ := hH
  have key : ∀ n, ∀ g ∈ comps a e', size g ≤ n → g ≤ H s y' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro g hg hn
      by_contra hbad
      have hbad' : H s y' < g := not_le.mp hbad
      have hgy : g ∈ comps a y' := hsub g hg
      have hgc : g ∈ comps a (psi s y' z) := by
        simp only [comps, if_neg has, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inr (Or.inl hgy))
      -- (1) `g ≤ H s y`
      have h1 : g ≤ H s y := by
        obtain ⟨d, hd, hgd⟩ := hl.2 a (psi s y z) hl.1 (le_refl _) g hgc
        simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with (hd | hd | hd) | hd
        · subst hd; exact le_trans hgd (le_H hc)
        · have hdH : d ∈ comps a (H s y) := by
            rw [H_eq hc, comps_app]
            by_cases hlo : (split y (psi (succ s) z z)).2 = z
            · have e := split_app (psi (succ s) z z) y
              rw [hlo, app_z_right] at e
              rw [e]
              exact List.mem_append_left _ hd
            · rw [if_neg hlo]
              apply List.mem_append_right
              simp only [comps, if_neg has, List.mem_append, List.mem_cons]
              exact Or.inl (Or.inr (Or.inl hd))
          exact le_trans hgd (le_of_lt (comps_lt hold d hdH))
        · exfalso
          rcases hfr d hd with h | h
          · exact hbad (le_trans hgd (le_trans h (le_trans hΩs hpH)))
          · exact hbad (le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc')))
        · subst hd; exact absurd (lt_of_le_of_lt (z_le _) hbad') (not_lt.mpr hgd)
      -- (2) `g = P + g2`
      have hPg : app P (psi e' b' R') < g := lt_of_le_of_lt (by rw [← hy']; exact le_H hc') hbad'
      have hPlt : P < g := lt_of_le_of_lt (le_app_self _ _) hPg
      rcases lt_cases hPlt with hSB | ⟨g2, hg2, rfl⟩
      · exact absurd (hSB (psi e b Y)) (not_lt.mpr (by rw [← hHY]; exact h1))
      have h2lo : psi e' b' R' < g2 := (app_lt_app_left_iff P).mp hPg
      have h2hi : g2 ≤ psi e b Y := by
        rw [hHY] at h1
        by_contra hn
        exact absurd h1 (not_le.mpr ((app_lt_app_left_iff P).mpr (not_le.mp hn)))
      cases g2 with
      | z => exact absurd h2lo (T.not_lt_z _)
      | psi ε β γ =>
        have hsz : size (app P (psi ε β γ)) < size e' := size_comps hg
        have hεlo : e' < ε := by
          rcases psi_lt_psi.mp h2lo with h | ⟨h, _⟩ | ⟨h, _, _⟩
          · exact h
          · exfalso; subst h; rw [size_app] at hsz; simp only [size] at hsz; omega
          · exfalso; subst h; rw [size_app] at hsz; simp only [size] at hsz; omega
        have hεhi : ε ≤ e := by
          rcases (le_iff _ _).mp h2hi with h | h
          · rcases psi_lt_psi.mp h with h | ⟨h, _⟩ | ⟨h, _, _⟩
            · exact le_of_lt h
            · exact le_of_eq h
            · exact le_of_eq h
          · simp only [psi.injEq] at h; exact le_of_eq h.1
        have hεa : ¬ lt ε a = true := fun h => hae (lt_trans hεlo h)
        have hεg : ∀ d ∈ comps a ε, d ∈ comps a (app P (psi ε β γ)) := by
          intro d hd
          rw [comps_app]
          apply List.mem_append_right
          simp only [comps, if_neg hεa, List.mem_append, List.mem_cons]
          exact Or.inl (Or.inr (Or.inr hd))
        have hdesc : ∀ d ∈ comps a ε, app P (psi ε β γ) ≤ d → False := by
          intro d hd hgd
          have hdg := hεg d hd
          have hde : d ∈ comps a e' := comps_trans hg d hdg
          have hsd : size d < size (app P (psi ε β γ)) := size_comps hdg
          exact hbad (le_trans hgd (ih (size d) (by omega) d hde (le_refl _)))
        -- `e′ = e` is impossible; `e′ ◁ e` at `c = ε` gives a component of `ε` above `g`: a smaller bad component
        rcases hee with hee | hee
        · rw [hee] at hεlo
          exact lt_irrefl _ (lt_of_lt_of_le hεlo hεhi)
        obtain ⟨d', hd', hgd'⟩ := hee.2 a ε hεlo hεhi (app P (psi ε β γ)) hg
        simp only [Gc, comps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with hd' | hd'
        · exact hdesc d' hd' hgd'
        · subst hd'; exact hbad (le_trans hgd' (z_le _))
  exact fun g hg => key (size g) g hg (le_refl _)


/-- **The components of a common prefix.** Let the two states be `y′ = P + X′` and `y = P + ψ_e(b) + R` with `s < e`,
under the hypotheses of `hard_main`. Then every component of `P` at the level `a` is at most `H s y′`. (A bad component
is at most `H s y = P + …` by `◁` at `c = ψ_s(y)`, so it is below `P`, `comps_lt_prefix`.) -/
theorem hard_prefix {a s y' y B P X' b R e : T}
    (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hse2 : s < e)
    (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hy' : y' = app P X') (hy : y = app P (psi e b R)) :
    ∀ g ∈ comps a P, g ≤ H s y' := by
  have hy0 : y' ≠ z := by rintro rfl; exact T.not_lt_z _ hBy
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have hΩs : psi s z z ≤ psi s y' z := by
    rcases (le_iff _ _).mp (z_le y') with h0 | h0
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
    · rw [← h0]
  have hyot : isOT y = true := isOT_arg hc
  have hebθ : ¬ psi e b z < psi (succ s) z z := by
    rw [psi_lt_psi_z_iff]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl _ (lt_of_lt_of_le hse2 (lt_succ_iff.mp h))
    · exact T.not_lt_z _ h
  have hθ : ∀ q ∈ summands (app P (psi e b z)), ¬ q < psi (succ s) z z := by
    intro q hq
    rw [summands_app, List.mem_append] at hq
    rcases hq with hq | hq
    · have hge : head (psi e b R) ≤ q := summand_ge_of_app (by rw [← hy]; exact hyot) hq
      exact fun h => hebθ (lt_of_le_of_lt hge h)
    · simp only [summands, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; exact hebθ
  have hH : ∃ Y, H s y = app P (psi e b Y) := by
    refine ⟨app (split R (psi (succ s) z z)).1
      (if (split y (psi (succ s) z z)).2 = z then z else psi s y z), ?_⟩
    rw [H_eq hc]
    have e1 : y = app (app P (psi e b z)) R := by
      rw [hy, app_assoc]; rfl
    have e2 : (split y (psi (succ s) z z)).1 =
        app (app P (psi e b z)) (split R (psi (succ s) z z)).1 := by
      conv => lhs; rw [e1, split_app_hi R hθ]
    rw [e2, app_assoc, app_assoc]; rfl
  obtain ⟨Y, hHY⟩ := hH
  intro g hg
  by_contra hbad
  have hbad' : H s y' < g := not_le.mp hbad
  have hgy : g ∈ comps a y' := by rw [hy', comps_app]; exact List.mem_append_left _ hg
  have hgc : g ∈ comps a (psi s y' z) := by
    simp only [comps, if_neg has, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inl hgy))
  have h1 : g ≤ H s y := by
    obtain ⟨d, hd, hgd⟩ := hl.2 a (psi s y z) hl.1 (le_refl _) g hgc
    simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hd | hd | hd) | hd
    · subst hd; exact le_trans hgd (le_H hc)
    · have hdH : d ∈ comps a (H s y) := by
        rw [H_eq hc, comps_app]
        by_cases hlo : (split y (psi (succ s) z z)).2 = z
        · have e := split_app (psi (succ s) z z) y
          rw [hlo, app_z_right] at e
          rw [e]
          exact List.mem_append_left _ hd
        · rw [if_neg hlo]
          apply List.mem_append_right
          simp only [comps, if_neg has, List.mem_append, List.mem_cons]
          exact Or.inl (Or.inr (Or.inl hd))
      exact le_trans hgd (le_of_lt (comps_lt hold d hdH))
    · exfalso
      rcases hfr d hd with h | h
      · exact hbad (le_trans hgd (le_trans h (le_trans hΩs hpH)))
      · exact hbad (le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc')))
    · subst hd; exact absurd (lt_of_le_of_lt (z_le _) hbad') (not_lt.mpr hgd)
  have hlt : g < app P (psi e b Y) := by
    rw [hHY] at h1
    rcases (le_iff _ _).mp h1 with h | h
    · exact h
    · exfalso
      have hsz := size_comps hg
      rw [h, size_app] at hsz
      omega
  have hgP : g < P := comps_lt_prefix hg hlt
  have hPy : P ≤ y' := by rw [hy']; exact le_app_self _ _
  exact hbad (le_trans (le_of_lt hgP) (le_trans hPy (le_H hc')))

/-- **The components of the argument of the first differing summand.** Let the two states be `y′ = P + ψ_e(b′) + R′`
and `y = P + ψ_e(b) + R` with the same subscript `e > s`, under the hypotheses of `hard_main`. If no component `β` of `b′`
at the level `a` lies above `b′` and at most at `b`, then `b′` and every component of `b′` at the level `a` are at most
`H s y′`. (A bad `g` is `P + ψ_e(β) + γ` with `b′ < β ≤ b`, and `β` is a component of `g`, hence of `b′`.) -/
theorem hard_arg {a s y' y B P R' b' b R e : T}
    (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hse2 : s < e)
    (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hy' : y' = app P (psi e b' R')) (hy : y = app P (psi e b R))
    (hNB : ∀ β ∈ comps a b', b' < β → β ≤ b → False) :
    ∀ g, (g = b' ∨ g ∈ comps a b') → g ≤ H s y' := by
  have hy0 : y' ≠ z := by rintro rfl; exact T.not_lt_z _ hBy
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have hΩs : psi s z z ≤ psi s y' z := by
    rcases (le_iff _ _).mp (z_le y') with h0 | h0
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
    · rw [← h0]
  have hyot : isOT y = true := isOT_arg hc
  have hebθ : ¬ psi e b z < psi (succ s) z z := by
    rw [psi_lt_psi_z_iff]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl _ (lt_of_lt_of_le hse2 (lt_succ_iff.mp h))
    · exact T.not_lt_z _ h
  have hθ : ∀ q ∈ summands (app P (psi e b z)), ¬ q < psi (succ s) z z := by
    intro q hq
    rw [summands_app, List.mem_append] at hq
    rcases hq with hq | hq
    · have hge : head (psi e b R) ≤ q := summand_ge_of_app (by rw [← hy]; exact hyot) hq
      exact fun h => hebθ (lt_of_le_of_lt hge h)
    · simp only [summands, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; exact hebθ
  have hH : ∃ Y, H s y = app P (psi e b Y) := by
    refine ⟨app (split R (psi (succ s) z z)).1
      (if (split y (psi (succ s) z z)).2 = z then z else psi s y z), ?_⟩
    rw [H_eq hc]
    have e1 : y = app (app P (psi e b z)) R := by
      rw [hy, app_assoc]; rfl
    have e2 : (split y (psi (succ s) z z)).1 =
        app (app P (psi e b z)) (split R (psi (succ s) z z)).1 := by
      conv => lhs; rw [e1, split_app_hi R hθ]
    rw [e2, app_assoc, app_assoc]; rfl
  obtain ⟨Y, hHY⟩ := hH
  have hae : ¬ lt e a = true := fun h =>
    lt_irrefl _ (lt_trans (lt_of_le_of_lt (not_lt.mp has) hse2) (show e < a from h))
  intro g hgb
  by_contra hbad
  have hbad' : H s y' < g := not_le.mp hbad
  have hgy : g ∈ comps a y' := by
    rw [hy', comps_app]
    apply List.mem_append_right
    simp only [comps, if_neg hae, List.mem_append, List.mem_cons]
    rcases hgb with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
  have hgc : g ∈ comps a (psi s y' z) := by
    simp only [comps, if_neg has, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inl hgy))
  have h1 : g ≤ H s y := by
    obtain ⟨d, hd, hgd⟩ := hl.2 a (psi s y z) hl.1 (le_refl _) g hgc
    simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hd | hd | hd) | hd
    · subst hd; exact le_trans hgd (le_H hc)
    · have hdH : d ∈ comps a (H s y) := by
        rw [H_eq hc, comps_app]
        by_cases hlo : (split y (psi (succ s) z z)).2 = z
        · have e := split_app (psi (succ s) z z) y
          rw [hlo, app_z_right] at e
          rw [e]
          exact List.mem_append_left _ hd
        · rw [if_neg hlo]
          apply List.mem_append_right
          simp only [comps, if_neg has, List.mem_append, List.mem_cons]
          exact Or.inl (Or.inr (Or.inl hd))
      exact le_trans hgd (le_of_lt (comps_lt hold d hdH))
    · exfalso
      rcases hfr d hd with h | h
      · exact hbad (le_trans hgd (le_trans h (le_trans hΩs hpH)))
      · exact hbad (le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc')))
    · subst hd; exact absurd (lt_of_le_of_lt (z_le _) hbad') (not_lt.mpr hgd)
  have hPg : app P (psi e b' R') < g := lt_of_le_of_lt (by rw [← hy']; exact le_H hc') hbad'
  have hPlt : P < g := lt_of_le_of_lt (le_app_self _ _) hPg
  rcases lt_cases hPlt with hSB | ⟨g2, hg2, rfl⟩
  · exact absurd (hSB (psi e b Y)) (not_lt.mpr (by rw [← hHY]; exact h1))
  have h2lo : psi e b' R' < g2 := (app_lt_app_left_iff P).mp hPg
  have h2hi : g2 ≤ psi e b Y := by
    rw [hHY] at h1
    by_contra hn
    exact absurd h1 (not_le.mpr ((app_lt_app_left_iff P).mpr (not_le.mp hn)))
  cases g2 with
  | z => exact absurd h2lo (T.not_lt_z _)
  | psi ε β γ =>
    have hεhi : ε ≤ e ∧ (ε = e → β ≤ b) := by
      rcases (le_iff _ _).mp h2hi with h | h
      · rcases psi_lt_psi.mp h with h | ⟨h, hb⟩ | ⟨h, hb, _⟩
        · exact ⟨le_of_lt h, fun h' => absurd h (by rw [h']; exact lt_irrefl _)⟩
        · exact ⟨le_of_eq h, fun _ => le_of_lt hb⟩
        · exact ⟨le_of_eq h, fun _ => le_of_eq hb⟩
      · simp only [psi.injEq] at h; exact ⟨le_of_eq h.1, fun _ => le_of_eq h.2.1⟩
    rcases psi_lt_psi.mp h2lo with h | ⟨h, hb⟩ | ⟨h, hb, _⟩
    · exact lt_irrefl _ (lt_of_lt_of_le h hεhi.1)
    · subst h
      have hβg : β ∈ comps a (app P (psi e β γ)) := by
        rw [comps_app]
        apply List.mem_append_right
        simp only [comps, if_neg hae, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl trivial)
      have hβb : β ∈ comps a b' := by
        rcases hgb with h | h
        · rw [← h]; exact hβg
        · exact comps_trans h β hβg
      exact hNB β hβb hb (hεhi.2 rfl)
    · subst h; subst hb
      rcases hgb with h | h
      · have hsz : size (app P (psi e b' γ)) = size b' := by rw [h]
        rw [size_app] at hsz; simp only [size] at hsz; omega
      · have hsz := size_comps h
        rw [size_app] at hsz; simp only [size] at hsz; omega

/-- **The components of the first differing summand.** Let the two states be `y′ = P + ψ_{e′}(b′) + R′` and
`y = P + ψ_e(b) + R` with `s < e′`, under the hypotheses of `hard_main`, and let the two summands be in the relation
`ψ_{e′}(b′) ⊴ ψ_e(b)` (equal or `◁`, as terms with one summand). Then `b′` and every component of `b′` and of `e′` at
the level `a` are at most `H s y′`. (A bad `g` is `P + ψ_ε(β) + γ` with `ψ_{e′}(b′) < ψ_ε(β) ≤ ψ_e(b)`; the equality
`ψ_ε(β) = ψ_{e′}(b′)` is excluded by the sizes. The definition of `◁` at `c = ψ_ε(β)` gives `g ≤ β`, or `g` at most a
component of `β` or of `ε`: a smaller bad component.) -/
theorem hard_first {a s y' y B P R' b' b R e' e : T}
    (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hse : s < e')
    (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hy' : y' = app P (psi e' b' R')) (hy : y = app P (psi e b R))
    (hX : LhdE (psi e' b' z) (psi e b z)) :
    ∀ g ∈ comps a (psi e' b' z), g ≤ H s y' := by
  have hy0 : y' ≠ z := by rintro rfl; exact T.not_lt_z _ hBy
  have hae : ¬ lt e' a = true := fun h =>
    lt_irrefl _ (lt_trans (lt_of_le_of_lt (not_lt.mp has) hse) (show e' < a from h))
  have hXle : psi e' b' z ≤ psi e b z := hX.elim (fun h => le_of_eq h) (fun h => le_of_lt h.1)
  have hee' : e' ≤ e := by
    rcases (le_iff _ _).mp hXle with h | h
    · rcases psi_lt_psi.mp h with h | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
      · exact le_of_eq h
    · simp only [psi.injEq] at h; exact le_of_eq h.1
  have hse2 : s < e := lt_of_lt_of_le hse hee'
  -- `ψ_s(y′) ≤ H s y′`
  have hpH : psi s y' z ≤ H s y' := by
    have hHne : H s y' ≠ z := by
      intro h0
      have := le_H hc'
      rw [h0] at this
      exact hy0 (le_antisymm this (z_le _))
    exact le_trans (H_summands_ge hc' _ (head_mem_summands hHne)) (head_le_self _)
  have hΩs : psi s z z ≤ psi s y' z := by
    rcases (le_iff _ _).mp (z_le y') with h0 | h0
    · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
    · rw [← h0]
  -- the components of the summand are components of `y′`
  have hsub : ∀ g ∈ comps a (psi e' b' z), g ∈ comps a y' := by
    intro g hg
    rw [hy', comps_app]
    apply List.mem_append_right
    simp only [comps, if_neg hae, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
    exact Or.inl hg
  -- the structure of `H s y`: `P` followed by a term with head subscript `e`
  have hyot : isOT y = true := isOT_arg hc
  have hebθ : ¬ psi e b z < psi (succ s) z z := by
    rw [psi_lt_psi_z_iff]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl _ (lt_of_lt_of_le hse2 (lt_succ_iff.mp h))
    · exact T.not_lt_z _ h
  have hθ : ∀ q ∈ summands (app P (psi e b z)), ¬ q < psi (succ s) z z := by
    intro q hq
    rw [summands_app, List.mem_append] at hq
    rcases hq with hq | hq
    · have hge : head (psi e b R) ≤ q := summand_ge_of_app (by rw [← hy]; exact hyot) hq
      exact fun h => hebθ (lt_of_le_of_lt hge h)
    · simp only [summands, List.mem_cons, List.not_mem_nil, or_false] at hq
      rw [hq]; exact hebθ
  have hH : ∃ Y, H s y = app P (psi e b Y) := by
    refine ⟨app (split R (psi (succ s) z z)).1
      (if (split y (psi (succ s) z z)).2 = z then z else psi s y z), ?_⟩
    rw [H_eq hc]
    have e1 : y = app (app P (psi e b z)) R := by
      rw [hy, app_assoc]; rfl
    have e2 : (split y (psi (succ s) z z)).1 =
        app (app P (psi e b z)) (split R (psi (succ s) z z)).1 := by
      conv => lhs; rw [e1, split_app_hi R hθ]
    rw [e2, app_assoc, app_assoc]; rfl
  obtain ⟨Y, hHY⟩ := hH
  have key : ∀ n, ∀ g ∈ comps a (psi e' b' z), size g ≤ n → g ≤ H s y' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro g hg hn
      by_contra hbad
      have hbad' : H s y' < g := not_le.mp hbad
      have hgy : g ∈ comps a y' := hsub g hg
      have hgc : g ∈ comps a (psi s y' z) := by
        simp only [comps, if_neg has, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inr (Or.inl hgy))
      -- (1) `g ≤ H s y`
      have h1 : g ≤ H s y := by
        obtain ⟨d, hd, hgd⟩ := hl.2 a (psi s y z) hl.1 (le_refl _) g hgc
        simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with (hd | hd | hd) | hd
        · subst hd; exact le_trans hgd (le_H hc)
        · have hdH : d ∈ comps a (H s y) := by
            rw [H_eq hc, comps_app]
            by_cases hlo : (split y (psi (succ s) z z)).2 = z
            · have e := split_app (psi (succ s) z z) y
              rw [hlo, app_z_right] at e
              rw [e]
              exact List.mem_append_left _ hd
            · rw [if_neg hlo]
              apply List.mem_append_right
              simp only [comps, if_neg has, List.mem_append, List.mem_cons]
              exact Or.inl (Or.inr (Or.inl hd))
          exact le_trans hgd (le_of_lt (comps_lt hold d hdH))
        · exfalso
          rcases hfr d hd with h | h
          · exact hbad (le_trans hgd (le_trans h (le_trans hΩs hpH)))
          · exact hbad (le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc')))
        · subst hd; exact absurd (lt_of_le_of_lt (z_le _) hbad') (not_lt.mpr hgd)
      -- (2) `g = P + g2`
      have hPg : app P (psi e' b' R') < g := lt_of_le_of_lt (by rw [← hy']; exact le_H hc') hbad'
      have hPlt : P < g := lt_of_le_of_lt (le_app_self _ _) hPg
      rcases lt_cases hPlt with hSB | ⟨g2, hg2, rfl⟩
      · exact absurd (hSB (psi e b Y)) (not_lt.mpr (by rw [← hHY]; exact h1))
      have h2lo : psi e' b' R' < g2 := (app_lt_app_left_iff P).mp hPg
      have h2hi : g2 ≤ psi e b Y := by
        rw [hHY] at h1
        by_contra hn
        exact absurd h1 (not_le.mpr ((app_lt_app_left_iff P).mpr (not_le.mp hn)))
      cases g2 with
      | z => exact absurd h2lo (T.not_lt_z _)
      | psi ε β γ =>
        have hsz : size (app P (psi ε β γ)) < size (psi e' b' z) := size_comps hg
        -- `ψ_{e′}(b′) < ψ_ε(β) ≤ ψ_e(b)`
        have hlo : psi e' b' z < psi ε β z := by
          rcases psi_lt_psi.mp h2lo with h | ⟨h, hb⟩ | ⟨h, hb, _⟩
          · exact psi_lt_psi.mpr (Or.inl h)
          · exact psi_lt_psi.mpr (Or.inr (Or.inl ⟨h, hb⟩))
          · exfalso; subst h; subst hb; rw [size_app] at hsz; simp only [size] at hsz; omega
        have hhi : psi ε β z ≤ psi e b z := by
          rcases (le_iff _ _).mp h2hi with h | h
          · rcases psi_lt_psi.mp h with h | ⟨h, hb⟩ | ⟨h, hb, _⟩
            · exact le_of_lt (psi_lt_psi.mpr (Or.inl h))
            · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨h, hb⟩)))
            · rw [h, hb]
          · simp only [psi.injEq] at h; rw [h.1, h.2.1]
        have hεlo : e' ≤ ε := by
          rcases psi_lt_psi.mp hlo with h | ⟨h, _⟩ | ⟨h, _, _⟩
          · exact le_of_lt h
          · exact le_of_eq h
          · exact le_of_eq h
        have hεa : ¬ lt ε a = true := fun h =>
          lt_irrefl _ (lt_of_le_of_lt hεlo (lt_of_lt_of_le (show ε < a from h) (not_lt.mp hae)))
        have hεg : ∀ d, (d = β ∨ d ∈ comps a β ∨ d ∈ comps a ε) → d ∈ comps a (app P (psi ε β γ)) := by
          intro d hd
          rw [comps_app]
          apply List.mem_append_right
          simp only [comps, if_neg hεa, List.mem_append, List.mem_cons]
          exact Or.inl hd
        have hdesc : ∀ d, (d = β ∨ d ∈ comps a β ∨ d ∈ comps a ε) → app P (psi ε β γ) ≤ d → False := by
          intro d hd hgd
          have hdg := hεg d hd
          have hde : d ∈ comps a (psi e' b' z) := comps_trans hg d hdg
          have hsd : size d < size (app P (psi ε β γ)) := size_comps hdg
          exact hbad (le_trans hgd (ih (size d) (by omega) d hde (le_refl _)))
        rcases hX with hX | hX
        · rw [hX] at hlo
          exact lt_irrefl _ (lt_of_lt_of_le hlo hhi)
        obtain ⟨d', hd', hgd'⟩ := hX.2 a (psi ε β z) hlo hhi (app P (psi ε β γ)) hg
        simp only [Gc, comps, if_neg hεa, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with hd' | hd'
        · exact hdesc d' hd' hgd'
        · subst hd'; exact hbad (le_trans hgd' (z_le _))
  exact fun g hg => key (size g) g hg (le_refl _)

/-- **The gap form of `HardArgI`**: the conclusion only for the components `g` of `y′` at the level `v(i)` that are not
components at the level `s`, lie above the old child `ψ_s(y)` and above the state `B` before `cs`, have a head subscript
above `s`, are at most the old state `H s y`, and are not components of a top-level subscript `e′` of `y′` that is
equal to or `◁` the subscript at the same place of `y` (`y′ = P + ψ_{e′}(b′) + R′`, `y = P + ψ_e(b) + R`, `s < e′ ⊴ e`;
these are covered by `hard_main`), nor components of a common prefix `P` of `y′` and `y` (`hard_prefix`); and when `g`
lies in the argument `b′` of a top-level summand `ψ_e(b′)` of `y′` whose place in `y` has `ψ_e(b)` (same subscript), some
component of `b′` at the level `v(i)` lies above `b′` and at most at `b` (otherwise `hard_arg` applies); and `g` is
not `b′` or a component of `b′` or of `e′` for a top-level summand `ψ_{e′}(b′)` of `y′`, `s < e′`, that is equal to or
`◁` the summand `ψ_e(b)` at the same place of `y` (`hard_first`). -/
def HardGapI (M : Mat) (x : Nat) (ρ ρ' : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ i, i < x → ∀ (Lc : List Nat) (cs : Nat), CL (M.take x) i = Lc ++ [cs] →
    ρ'.v i = ρ.v i → PO ρ ρ' cs → PV2 M ρ ρ' cs →
    (∀ c, c < x → rk true c < rk true i → PO ρ ρ' c ∧ PV2 M ρ ρ' c) → ∀ s y' y,
    ρ'.o cs = psi s y' z → ρ.o cs = psi s y z → lt (ρ.v i) s = true →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧ lt (psi (ρ.v i) z z) (psi s y' z) = true) →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true) →
    (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1 →
    ∀ g ∈ comps (ρ.v i) y', g ∉ comps s y' → psi s y z < g → lt s (lev g) = true → g ≤ H s y →
      spArg (ρ.v i) z (sumN (Lc.map ρ.o)) < g →
      (∀ P R' b' b R e' e, y' = app P (psi e' b' R') → y = app P (psi e b R) → s < e' → LhdE e' e →
        g ∉ comps (ρ.v i) e') →
      (∀ P X' b R e, y' = app P X' → y = app P (psi e b R) → s < e → g ∉ comps (ρ.v i) P) →
      (∀ P R' b' b R e, y' = app P (psi e b' R') → y = app P (psi e b R) → s < e →
        (g = b' ∨ g ∈ comps (ρ.v i) b') → ∃ β ∈ comps (ρ.v i) b', b' < β ∧ β ≤ b) →
      (∀ P R' b' b R e' e, y' = app P (psi e' b' R') → y = app P (psi e b R) → s < e' →
        LhdE (psi e' b' z) (psi e b z) → g ∉ comps (ρ.v i) (psi e' b' z)) → g ≤ H s y'

theorem HardArgI.toGap {M : Mat} {x : Nat} {ρ ρ' : Valn} {rk : Bool → Nat → Nat} (h : HardArgI M x ρ ρ' rk) :
    HardGapI M x ρ ρ' rk :=
  fun i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi g hg _ _ _ _ _ _ _ _ _ =>
    h i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi g hg

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M)
  {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hVS : VSmallF M ρ) (hFO : FrameOT M ρ)
include hx hR0 hZ2 hSD hZ1 hUAT hC hG hVS hFO

/-- `HardArgI` from its gap form (`hard_descent2`; `VSmallF` and `FrameOT` of `M` give the old side). -/
theorem hardArgI_of_gap (h : HardGapI M x ρ ρ' rk) : HardArgI M x ρ ρ' rk := by
  intro i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi
  have hiM : i < M.length := by omega
  have hc' : isOT (psi s y' z) = true := by rw [← hs']; exact hPO.2.1
  have hy0 : y' ≠ z := ne_z_of_lt ht'.1
  have hl : Lhd z (psi s y' z) (psi s y z) := by
    rcases hPO.1 with hE | ⟨⟨w', w, X, e1, _, _⟩, _⟩
    · rw [hs', hs] at hE
      rcases hE with hE | hE
      · simp only [psi.injEq] at hE
        rw [hE.2.1] at hhi
        exact absurd hhi (lt_irrefl _)
      · exact hE
    · rw [hs'] at e1
      simp only [psi.injEq] at e1
      exact absurd e1.2.1 hy0
  have has' : ¬ lt s (ρ.v i) = true := fun h' =>
    lt_irrefl _ (lt_trans (show ρ.v i < s from has) (show s < ρ.v i from h'))
  obtain ⟨Tl, hTl⟩ := cl_prefix hx hR0 hZ2 hSD hZ1 hUAT hi
  have hclM : CL M i = Lc ++ [cs] ++ Tl := by rw [hTl, hcl]
  have hcsM : cs < M.length := by
    have := (mem_children (cl_mem_children (show cs ∈ CL M i by rw [hclM]; simp))).2; omega
  have hvM : s = ρ.v cs := by
    obtain ⟨y0, hy0⟩ := o_psi_sub hC hcsM
    rw [hs] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (hG.ot_v cs hcsM)]
  have hfr := hVS i hiM Lc cs Tl (by rw [hclM]; simp)
  have hc : isOT (psi s y z) = true := by rw [← hs]; exact hG.ot_o cs hcsM
  -- the old value of the frame is standard
  obtain ⟨hsM, hpM⟩ := cl_vals hC hG hiM
  rw [hclM] at hsM hpM
  simp only [List.map_append, List.map_cons, List.map_nil] at hsM hpM
  have hp1 := List.pairwise_append.mp hpM
  have hsLc : ∀ t ∈ Lc.map ρ.o ++ [ρ.o cs], Single t := fun t ht => hsM t (by
    rcases List.mem_append.mp ht with h | h
    · simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inl h)
    · simp at h; rw [h]; simp)
  have hpLc : (Lc.map ρ.o ++ [ρ.o cs]).Pairwise (fun a b => b ≤ a) := hp1.1
  have hstate : spArg (ρ.v i) z (sumN ((Lc ++ [cs]).map ρ.o)) =
      step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z := by
    rw [List.map_append, List.map_singleton, sumN_append_dec hsLc hpLc,
      sumN_singleton (single_o hC hG hcsM), spArg_app, hs, spArg_single]
  have hot : isOT (psi (ρ.v i) (step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z) z) = true := by
    rw [← hstate]
    cases Tl with
    | nil =>
      have ho := o_spArg hC hG hiM
      rw [cvals_eq_map hC hG i, hclM] at ho
      simp only [List.append_nil] at ho
      rw [← ho]; exact hG.ot_o i hiM
    | cons c0 Tl' => exact hFO i hiM (Lc ++ [cs]) c0 Tl' (by rw [hclM])
  have hst : step (ρ.v i) (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) s y z = H s y := by
    unfold step; rw [if_pos ht]
  rw [hst] at hot
  have hfr' : ∀ d ∈ comps (ρ.v i) s, d ≤ psi s z z ∨ d ≤ spArg (ρ.v i) z (sumN (Lc.map ρ.o)) := by
    rw [hvM]; exact hfr
  refine hard_descent2 hc' hc has' hl ht'.1 hhi hfr' hot (fun g hg hgs h1 h2 h3 h4 => ?_)
  by_cases hm : ∃ P R' b' b R e' e, y' = app P (psi e' b' R') ∧ y = app P (psi e b R) ∧ s < e' ∧
      LhdE e' e ∧ g ∈ comps (ρ.v i) e'
  · obtain ⟨P, R', b', b, R, e', e, hy', hy, hse, hee, hge⟩ := hm
    exact hard_main hc' hc has' hse hl ht'.1 hfr' hot hy' hy hee g hge
  by_cases hp : ∃ P X' b R e, y' = app P X' ∧ y = app P (psi e b R) ∧ s < e ∧ g ∈ comps (ρ.v i) P
  · obtain ⟨P, X', b, R, e, hy', hy, hse, hgP⟩ := hp
    exact hard_prefix hc' hc has' hse hl ht'.1 hfr' hot hy' hy g hgP
  by_cases hq : ∃ P R' b' b R e, y' = app P (psi e b' R') ∧ y = app P (psi e b R) ∧ s < e ∧
      (g = b' ∨ g ∈ comps (ρ.v i) b') ∧ ∀ β ∈ comps (ρ.v i) b', b' < β → β ≤ b → False
  · obtain ⟨P, R', b', b, R, e, hy', hy, hse, hgb, hNB⟩ := hq
    exact hard_arg hc' hc has' hse hl ht'.1 hfr' hot hy' hy hNB g hgb
  by_cases hf : ∃ P R' b' b R e' e, y' = app P (psi e' b' R') ∧ y = app P (psi e b R) ∧ s < e' ∧
      LhdE (psi e' b' z) (psi e b z) ∧ g ∈ comps (ρ.v i) (psi e' b' z)
  · obtain ⟨P, R', b', b, R, e', e, hy', hy, hse, hX, hgX⟩ := hf
    exact hard_first hc' hc has' hse hl ht'.1 hfr' hot hy' hy hX g hgX
  · exact h i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi g hg hgs h1 h2 h3 h4
      (fun P R' b' b R e' e hy' hy hse hee hge => hm ⟨P, R', b', b, R, e', e, hy', hy, hse, hee, hge⟩)
      (fun P X' b R e hy' hy hse hgP => hp ⟨P, X', b, R, e, hy', hy, hse, hgP⟩)
      (fun P R' b' b R e hy' hy hse hgb => by
        by_contra hne
        exact hq ⟨P, R', b', b, R, e, hy', hy, hse, hgb, fun β hβ h1' h2' => hne ⟨β, hβ, h1', h2'⟩⟩)
      (fun P R' b' b R e' e hy' hy hse hX hgX => hf ⟨P, R', b', b, R, e', e, hy', hy, hse, hX, hgX⟩)

end

/-! ## `ab`: the lost leaf bump child -/

/-- A summand is a single term. -/
theorem summand_form : ∀ {t g : T}, g ∈ summands t → ∃ a y, g = psi a y z
  | z, _, h => by simp [summands] at h
  | psi a b c, g, h => by
    simp only [summands, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, b, rfl⟩
    · exact summand_form h

/-- **The absorption when `x` is a bump child of `i` and the earlier bump terms do not change.** Then the bump term of
`i` is `ω^(S+1)` in `M` and `ω^S` in `M.take x`; a summand `r` with `ω^S ≤ r < ω^(S+1)` is `ω^S`, and
`ω^S ◁ ω^(S+1)` (`single_between`, `lhd_omega_succ`). -/
theorem bumpAbs_lost {M : Mat} {x : Nat} (hx : x + 1 = M.length) {ρ σ' : Valn} (hG : Good3 M ρ) {i : Nat}
    (hxi : x ∈ children M i) (hxb : col M x = bump M i)
    (hsame : ∀ d ∈ children (M.take x) i, bumpTerm (M.take x) σ' i d = bumpTerm M ρ i d) :
    ∀ r ∈ summands (vOpt ρ (par M 1 i)), ¬ r < bumpW (M.take x) σ' i → r < bumpW M ρ i →
      Lhd z r (bumpW M ρ i) := by
  obtain ⟨XI, hXI, hXIc⟩ := children_M_eq hx i
  have hXIx : XI = [x] := by
    rcases hXIc with rfl | ⟨rfl, _⟩
    · exfalso
      rw [hXI, List.append_nil] at hxi
      have := (mem_children_take hxi).1
      omega
    · rfl
  subst hXIx
  have hxc : children M x = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro c hc; have := mem_children hc; omega
  have hbx : bumpTerm M ρ i x = one := by
    unfold bumpTerm; rw [if_pos hxb, hxc]
    simp only [List.map_nil, sumN_nil]
    rw [omega_small (T.z_lt_psi _ _ _)]; rfl
  set Lb := (children (M.take x) i).map (bumpTerm M ρ i) with hLb
  have hPot : ∀ t ∈ one :: Lb, isOT t = true := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG i d
  set Sp := sumN (one :: Lb) with hSp
  have hSot : isOT Sp = true := isOT_sumN _ hPot
  have hW : bumpW M ρ i = omega (succ Sp) := by
    unfold bumpW
    rw [hXI, List.map_append, List.map_singleton, hbx, ← List.cons_append, sumN_snoc,
      add_one_eq_succ hSot, sf_ot (isOT_succ hSot)]
  have hW' : bumpW (M.take x) σ' i = omega Sp := by
    unfold bumpW
    rw [List.map_congr_left hsame]
  intro r hr hn hlt
  rw [hW'] at hn
  rw [hW] at hlt ⊢
  obtain ⟨s, A, e1, e2⟩ := omega_succ_form hSot
  rw [e1] at hn
  rw [succ, e2] at hlt
  have hrA : r = psi s A z := single_between (summand_form hr) hn hlt
  rw [hrA, ← e1]
  exact lhd_omega_succ hSot

/-- **`BumpAbsCB2` outside the lost leaf bump child and not below `ε_0`**: the same statement, except at a column `i`
that has `x` as a bump child and whose earlier bump terms do not change in `M.take x`, and only when the bump term of
`i` in `M` is not below `ε_0` (below `ε_0` the absorption is automatic, `lhd_lt_small`). -/
def BumpAbsR (M : Mat) (x : Nat) (ρ : Valn) : Prop :=
  ∀ σ', Cons (M.take x) σ' → ∀ i, entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
    (∀ j ∈ children M i, col M j = bump M i → children M j = [x] → ρ.v x = z) →
    (StrongG M x ρ i ∨ XParNB M x ∨ ρ.v x = z) →
    ¬ (x ∈ children M i ∧ col M x = bump M i ∧
      ∀ d ∈ children (M.take x) i, bumpTerm (M.take x) σ' i d = bumpTerm M ρ i d) →
    ¬ bumpW M ρ i < E0 →
    (∀ r ∈ summands (vOpt ρ (par M 1 i)), ¬ r < bumpW (M.take x) σ' i → r < bumpW M ρ i →
        Lhd z r (bumpW M ρ i)) ∨
      (WkVA (σ'.v i) (ρ.v i) ∧ WCSP2 M ρ i (σ'.v i) ∧ CntX M ρ i)

theorem BumpAbsCB2.toR {M : Mat} {x : Nat} {ρ : Valn} (h : BumpAbsCB2 M x ρ) : BumpAbsR M x ρ :=
  fun σ' hσ i h1 h2 hc hg _ _ => h σ' hσ i h1 h2 hc hg

/-- `BumpAbsCB2` from `BumpAbsR` (`bumpAbs_lost`). -/
theorem bumpAbsCB2_of_R {M : Mat} {x : Nat} (hx : x + 1 = M.length) {ρ : Valn} (hG : Good3 M ρ)
    (h : BumpAbsR M x ρ) : BumpAbsCB2 M x ρ := by
  intro σ' hσ i h1 h2 hc hg
  by_cases hl : x ∈ children M i ∧ col M x = bump M i ∧
      ∀ d ∈ children (M.take x) i, bumpTerm (M.take x) σ' i d = bumpTerm M ρ i d
  · exact Or.inl (bumpAbs_lost hx hG hl.1 hl.2.1 hl.2.2)
  by_cases hE : bumpW M ρ i < E0
  · left
    have hVot : isOT (vOpt ρ (par M 1 i)) = true := by
      cases hp : par M 1 i with
      | none => rfl
      | some m =>
        have hiM : i < M.length := lt_of_entry_ne h1
        exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
    exact fun r hr _ hlt => lhd_lt_small (isOT_mem_summands hVot hr) hE hlt
  · exact h σ' hσ i h1 h2 hc hg hl hE

/-! ## The four inputs as separate residuals -/

/-- **The absorption at the upgrade of `x − 1`, with the canonical last term only**: `W = bumpW M ρ k` is the only `W`
with `v(k) = v(P_1 i) + W` (`add_right_injective`), so the quantifier over the decompositions of `ua` is not needed. -/
def UpgAbsC (M : Mat) (ρ : Valn) : Prop :=
  ∀ i k, i + 1 = M.length - 1 → upg M i = some k →
    (∀ q ∈ summands (vOpt ρ (par M 1 i)), q < bumpW M ρ k → Lhd z q (bumpW M ρ k)) ∨
      WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)

/-- The field `ua` of `DropInputsV3` from `UpgAbsC`. -/
theorem ua_of_upgAbsC {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) (hl : 2 ≤ M.length)
    (h : UpgAbsC M ρ) :
    ∀ i k W, i + 1 = M.length - 1 → upg M i = some k →
      ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
        (∀ q ∈ summands (vOpt ρ (par M 1 i)), q < W → Lhd z q W) ∨
          WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one) := by
  intro i k W hi hu hW _
  have hiM : i < M.length := by omega
  obtain ⟨_, _, _, _, hv, _⟩ := upg_target_val hC hG hiM hu
  have hWe : W = bumpW M ρ k := T2UpgAbs.add_right_injective _ (hW.symm.trans hv)
  rw [hWe]
  exact h i k hi hu

/-- **The weak component condition when `V` is a prefix of the parent's subscript**: the components of `V + 1` are
components of `V` (or `0`), and the components of `V` are components of `V ++ R`. -/
theorem wcs2_of_prefix (V R : T) : WCS2 (app V R) (add V one) := by
  intro u _ g hg
  rcases comps_add u V one g hg with h | h
  · exact Or.inr ⟨g, by rw [comps_app]; exact List.mem_append_left _ h, le_refl _⟩
  · left
    have hz : g = z := by
      have e : comps u one = (if lt z u = true then [] else z :: (comps u z ++ comps u z)) ++ comps u z := rfl
      rw [e] at h
      split at h
      · simp [comps] at h
      · simpa [comps] using h
    rw [hz]; exact z_le _

/-- **`UpgAbsC` when neither the bump term of `k` nor `v(P_1(x − 1))` is below `ε_0`.** If the bump term is below
`ε_0`, every smaller standard term is `◁` (`lhd_lt_small`): the strong alternative holds. If `V = v(P_1(x − 1))` is
below `ε_0`, then `V + 1` has `CS` (`cs_of_lt_E0`): the weak alternative holds. If `V` is a prefix (as a list of
summands) of `v(P_0(x − 1))`, the weak alternative holds (`wcs2_of_prefix`). -/
def UpgAbsE (M : Mat) (ρ : Valn) : Prop :=
  ∀ i k, i + 1 = M.length - 1 → upg M i = some k → ¬ bumpW M ρ k < E0 →
    ¬ vOpt ρ (par M 1 i) < E0 →
    (¬ ∃ R, vOpt ρ (par M 0 i) = app (vOpt ρ (par M 1 i)) R) →
    (∀ q ∈ summands (vOpt ρ (par M 1 i)), q < bumpW M ρ k → Lhd z q (bumpW M ρ k)) ∨
      WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)

theorem UpgAbsC.toE {M : Mat} {ρ : Valn} (h : UpgAbsC M ρ) : UpgAbsE M ρ :=
  fun i k hi hu _ _ _ => h i k hi hu

theorem upgAbsC_of_E {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (hl : 2 ≤ M.length) (h : UpgAbsE M ρ) :
    UpgAbsC M ρ := by
  intro i k hi hu
  have hVot : isOT (vOpt ρ (par M 1 i)) = true := by
    cases hp : par M 1 i with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 i m hp; omega)
  by_cases hE : bumpW M ρ k < E0
  · exact Or.inl fun q hq hlt => lhd_lt_small (isOT_mem_summands hVot hq) hE hlt
  by_cases hV : vOpt ρ (par M 1 i) < E0
  · exact Or.inr (Or.inl (cs_of_lt_E0 (isOT_add hVot rfl) (add_one_lt_E0 hV)))
  by_cases hP : ∃ R, vOpt ρ (par M 0 i) = app (vOpt ρ (par M 1 i)) R
  · obtain ⟨R, hR⟩ := hP
    refine Or.inr (Or.inr ?_)
    rw [hR]; exact wcs2_of_prefix _ R
  · exact h i k hi hu hE hV hP

/-- **The weak side alone** (a stronger form of `UpgAbsC`; measured with 0 failures, see `agents/std-has-inv/
drop-keeps-inv/upg-abs`): whenever `x − 1` upgrades, `v(P_1(x − 1)) + 1` has the weak component condition. -/
def UpgSide (M : Mat) (ρ : Valn) : Prop :=
  ∀ i k, i + 1 = M.length - 1 → upg M i = some k → WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)

theorem UpgSide.toC {M : Mat} {ρ : Valn} (h : UpgSide M ρ) : UpgAbsC M ρ :=
  fun i k hi hu => Or.inr (h i k hi hu)

/-- Residual `hard`: the gap form of the inductive `HardArg` at the last column of every standard matrix. -/
def HHardGap : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk →
    HardGapI M (M.length - 1) ρ (drop1 M (M.length - 1) rk) rk

/-- Residual `ws`: the shape of the weak sources at the bump terms in its deep form (`BumpWeakShapeD`: a weak source
`k` with `k + 1 < x` and without a counted child; the case `k = x − 1` is proved), and the component condition where the
induction uses it (`WeakCSBump`, `WeakCSUpg`; the rest of `WeakCS2` follows from the drop conclusion). -/
def HBumpWeakSrc : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk →
    BumpWeakShapeD M (M.length - 1) ρ (drop1 M (M.length - 1) rk) ∧
    WeakCSBump M (M.length - 1) ρ (drop1 M (M.length - 1) rk) ∧
    WeakCSUpg M (M.length - 1) ρ (drop1 M (M.length - 1) rk)

/-- Residual `ab`: the absorption at the bump terms, or its weak route, outside the lost leaf bump child. -/
def HBumpAbs : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk → BumpAbsR M (M.length - 1) ρ

/-- Residual `ua`: the absorption at the upgrade of `x − 1` (canonical form; the bump term and `v(P_1(x − 1))` not
below `ε_0`; `v(P_1(x − 1))` not a prefix of `v(P_0(x − 1))`), or its weak route. -/
def HUpgAbsC : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk → UpgAbsE M ρ

theorem hDropInputsI_of_parts (hH : HHardGap) (hW : HBumpWeakSrc) (hA : HBumpAbs) (hU : HUpgAbsC) :
    HDropInputsI :=
  fun M ρ rk hM hS hl I =>
    have S := sInv_std hM hS
    have hx : M.length - 1 + 1 = M.length := by omega
    have hR : Rk (M.take (M.length - 1)) rk :=
      rk_take (by omega) I.rank (counted_take_last (M := M) (by omega) S.r0p S.z2 S.sibDec S.z1c S.uat)
    ⟨hardArgI_of_gap hx S.r0p S.z2 S.sibDec S.z1c S.uat I.cons I.good I.vs I.fo (hH M ρ rk hM hS hl I),
      shapeI_of_D hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good (cons_of_rk hR) hR
        (hW M ρ rk hM hS hl I).1,
      (hW M ρ rk hM hS hl I).2.1, (hW M ρ rk hM hS hl I).2.2,
      bumpAbsCB2_of_R hx I.good (hA M ρ rk hM hS hl I),
    ua_of_upgAbsC I.cons I.good hl (upgAbsC_of_E I.good hl (hU M ρ rk hM hS hl I))⟩

/-- **`HDropInputsV3` from the four residuals** `HHardGap`, `HBumpWeakSrc`, `HBumpAbs`, `HUpgAbsC`. -/
theorem hDropInputsV3_of_parts (hH : HHardGap) (hW : HBumpWeakSrc) (hA : HBumpAbs) (hU : HUpgAbsC) :
    HDropInputsV3 :=
  hDropInputsV3_of_I (hDropInputsI_of_parts hH hW hA hU)

/-- The four residuals follow from `HDropInputsV3` (they are not stronger than the original inputs). -/
theorem parts_of_hDropInputsV3 (h : HDropInputsV3) : HHardGap ∧ HBumpWeakSrc ∧ HBumpAbs ∧ HUpgAbsC :=
  ⟨fun M ρ rk hM hS hl I => (HardArg.toI (h M ρ rk hM hS hl I).hard rk).toGap,
    fun M ρ rk hM hS hl I => ⟨(BumpWeakShapeSrcB.toI (h M ρ rk hM hS hl I).ws.1).toD, WeakCS2.toBump (h M ρ rk hM hS hl I).ws.2,
      WeakCS2.toUpg (h M ρ rk hM hS hl I).ws.2⟩,
    fun M ρ rk hM hS hl I => BumpAbsCB2.toR (h M ρ rk hM hS hl I).ab,
    fun M ρ rk hM hS hl I => by
      apply UpgAbsC.toE
      intro i k hi hu
      have hiM : i < M.length := by omega
      obtain ⟨_, _, _, _, hv, hs⟩ := upg_target_val I.cons I.good hiM hu
      exact (h M ρ rk hM hS hl I).ua i k _ hi hu hv (by
        obtain ⟨_, s, y, e⟩ := hs
        rw [e]; simp)⟩

#print axioms comps_small_of_lhd
#print axioms comps_le_of_lhdE
#print axioms vsmallNew_at
#print axioms drop_all_hardWIB
#print axioms hard_descent
#print axioms hard_descent2
#print axioms hard_main
#print axioms hard_prefix
#print axioms hard_arg
#print axioms hard_first
#print axioms weakCS2_of_drop
#print axioms shapeI_of_D
#print axioms cs_of_lt_E0
#print axioms upgAbsC_of_E
#print axioms bumpAbsCB2_of_R
#print axioms hDropInputsV3_of_I
#print axioms hDropInputsV3_of_parts
#print axioms parts_of_hDropInputsV3

end Ytosk.ADr
