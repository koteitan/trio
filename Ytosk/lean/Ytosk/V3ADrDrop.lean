/-
**V3ADrDrop: the drop lemma without the input `vst`, and with the inductive form of `hard` (agent Dr, 2026-11-15).**

`HDropInputsV3` (V3DropV3.lean) has five inputs: `hard`, `vst`, `ws`, `ab`, `ua`.
- `vst` (`VSmallNew`) is proved here: it follows from the drop conclusion `PV2` at the child and `VSmallF` of `M`
  (`comps_small_of_lhd`, `vsmallNew_at`). Inside the induction of the drop lemma `PV2` at the child is available, so the
  induction (`po_of_hardI`, `pv_of_hardWI`, `drop_all_hardWI`: copies of `po_of_hard2`, `pv_of_hardW2`, `drop_all_hardW2` of
  WfDrE1.lean) no longer takes `VSmallNew`.
- `hard` (`HardArg`) is needed only in its inductive form `HardArgI`: with `v′(i) = v(i)` and the drop conclusion
  `PO`, `PV2` at the child `cs` and at every column whose `o` call has a smaller rank than the `o` call of `i`.
- `hDropInputsV3_of_I : HDropInputsI → HDropInputsV3`, where `HDropInputsI` has the four inputs `HardArgI`, `ws`, `ab`, `ua`.
- `ua` is needed only for the canonical last term `W = bumpW M ρ k` (`UpgAbsC`, `ua_of_upgAbsC`).
- `hard_descent`, `hard_descent2`: `HardArgI` follows from its gap form `HardGapI` (only the components that are not components
  at the level `s`, lie above the old child `ψ_s(y)`, have a head subscript above `s` and are at most `H s y`).
- `hDropInputsV3_of_parts : HHardGap → HBumpWeakSrc → HBumpAbs → HUpgAbsC → HDropInputsV3`: the four residuals, one per input.
-/
import Ytosk.V3DropV3
import Ytosk.V3OmegaComps
import Ytosk.V3T2UpgAbs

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

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  {ρ ρ' : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) ρ') (hRk' : Rk (M.take x) rk)
  (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ)
  (hHard : HardArgI M x ρ ρ' rk)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard

/-- `pv_of_hardW` with `PV2` / `WeakCS2` / `WCSP2`. -/
theorem pv_of_hardWI {i : Nat} (hi : i < x) (hWC : WeakCS2 M x ρ ρ')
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
        · have h' := hWC i hi (by rw [ek, ek']; exact hlv)
          rw [ek'] at h'; exact h'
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
    (hBump : (∀ i, i < x → (∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, k < x →
        PO ρ ρ' k ∧ PV2 M ρ ρ' k) → ChgX M x false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → PV2 M ρ ρ' i) ∧
      WeakCS2 M x ρ ρ')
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
        apply pv_of_hardWI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard hi hBump.2
        · intro hCv h1 h2
          apply hBump.1 i hi _ hCv h1 h2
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
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hAbs : BumpAbsCB2 M x ρ) (hWS : BumpWeakSrcB2 M x ρ ρ')
    (hX1 : ∀ i k W, i + 1 = x → upg M i = some k → ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
      (∀ r ∈ summands (vOpt ρ (par M 1 i)), r < W → Lhd z r W) ∨
        WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)) :
    ∀ i, i < x → PO ρ ρ' i ∧ PV2 M ρ ρ' i :=
  drop_all_hardWI hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hVS hF hFO hHard
    (bump_dropB2 hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hKD hTD hAbs hWS) hX1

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
  ws : BumpWeakSrcB2 M (M.length - 1) ρ (drop1 M (M.length - 1) rk)
  ab : BumpAbsCB2 M (M.length - 1) ρ
  ua : ∀ i k W, i + 1 = M.length - 1 → upg M i = some k →
    ρ.v k = add (vOpt ρ (par M 1 i)) W → W ≠ z →
      (∀ q ∈ summands (vOpt ρ (par M 1 i)), q < W → Lhd z q W) ∨
        WCSP2 M ρ i (add (vOpt ρ (par M 1 i)) one)

/-- The residual: the four inputs at every standard matrix. -/
def HDropInputsI : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk → DropInputsI M ρ rk

theorem DropInputsV3.toI {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (R : DropInputsV3 M ρ rk) :
    DropInputsI M ρ rk := ⟨HardArg.toI R.hard rk, R.ws, R.ab, R.ua⟩

/-- The five inputs of `DropInputsV3` from the four of `DropInputsI`. -/
theorem dropInputsV3_of_I {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (S : SInv M) (I : Inv3V3 M ρ rk) (hl : 2 ≤ M.length) (R : DropInputsI M ρ rk) :
    DropInputsV3 M ρ rk := by
  have hx : M.length - 1 + 1 = M.length := by omega
  have hcnt := counted_take_last (M := M) (by omega) S.r0p S.z2 S.sibDec S.z1c S.uat
  have hR : Rk (M.take (M.length - 1)) rk := rk_take (by omega) I.rank hcnt
  have hD := drop_all_hardWIB hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good
    (cons_of_rk hR) hR I.vs I.fc I.fo R.hard I.kd I.td R.ab R.ws R.ua
  exact ⟨hardArg_of_I hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good (cons_of_rk hR) hR hD R.hard,
    vsmallNew_of_drop hx S.r0p S.z2 S.sibDec S.z1c S.uat I.good I.vs (fun i hi => (hD i hi).2),
    R.ws, R.ab, R.ua⟩

/-- **`HDropInputsV3` from the four inputs** (`vst` is proved; `hard` in its inductive form). -/
theorem hDropInputsV3_of_I (h : HDropInputsI) : HDropInputsV3 :=
  fun M ρ rk hM hS hl I => dropInputsV3_of_I (sInv_std hM hS) I hl (h M ρ rk hM hS hl I)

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
most a component of `y`, hence at most `H s y` (the old value `ψ_a(H s y)` is standard). So only the components that
are not components at the level `s`, lie above `ψ_s(y)`, have a head subscript above `s` and are at most `H s y` remain. -/
theorem hard_descent2 {a s y' y B : T} (hc' : isOT (psi s y' z) = true) (hc : isOT (psi s y z) = true)
    (has : ¬ lt s a = true) (hl : Lhd z (psi s y' z) (psi s y z)) (hBy : B < y')
    (hhi : (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1)
    (hfr : ∀ d ∈ comps a s, d ≤ psi s z z ∨ d ≤ B)
    (hold : isOT (psi a (H s y) z) = true)
    (hgap : ∀ g ∈ comps a y', g ∉ comps s y' → psi s y z < g → lt s (lev g) = true → g ≤ H s y →
      g ≤ H s y') :
    ∀ g ∈ comps a y', g ≤ H s y' := by
  have hy0 : y' ≠ z := by
    rintro rfl; exact T.not_lt_z _ hBy
  apply hard_descent hc' has hl hy0 hhi
  intro g hg h1 h2
  by_cases hgs : g ∈ comps s y'
  · exact le_trans (le_of_lt (comps_lt hc' g hgs)) (le_H hc')
  have hgc : g ∈ comps a (psi s y' z) := by
    simp only [comps, if_neg has, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr (Or.inl hg))
  obtain ⟨d, hd, hgd⟩ := hl.2 a (psi s y z) hl.1 (le_refl _) g hgc
  simp only [Gc, comps, if_neg has, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (hd | hd | hd) | hd
  · subst hd; exact hgap g hg hgs h1 h2 (le_trans hgd (le_H hc))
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
    exact hgap g hg hgs h1 h2 (le_trans hgd (le_of_lt (comps_lt hold d hdH)))
  · rcases hfr d hd with h | h
    · exfalso
      have h0 : psi s z z ≤ psi s y z := by
        rcases (le_iff _ _).mp (z_le y) with h0 | h0
        · exact le_of_lt (psi_lt_psi.mpr (Or.inr (Or.inl ⟨rfl, h0⟩)))
        · rw [← h0]
      exact lt_irrefl _ (lt_of_lt_of_le h1 (le_trans hgd (le_trans h h0)))
    · exact le_trans (le_trans hgd h) (le_trans (le_of_lt hBy) (le_H hc'))
  · subst hd; exact absurd (lt_of_le_of_lt (z_le _) h1) (not_lt.mpr hgd)

/-- **The gap form of `HardArgI`**: the conclusion only for the components `g` of `y′` at the level `v(i)` that are not
components at the level `s`, lie above the old child `ψ_s(y)`, have a head subscript above `s`, and are at most the
old state `H s y`. -/
def HardGapI (M : Mat) (x : Nat) (ρ ρ' : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ i, i < x → ∀ (Lc : List Nat) (cs : Nat), CL (M.take x) i = Lc ++ [cs] →
    ρ'.v i = ρ.v i → PO ρ ρ' cs → PV2 M ρ ρ' cs →
    (∀ c, c < x → rk true c < rk true i → PO ρ ρ' c ∧ PV2 M ρ ρ' c) → ∀ s y' y,
    ρ'.o cs = psi s y' z → ρ.o cs = psi s y z → lt (ρ.v i) s = true →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y' = true ∧ lt (psi (ρ.v i) z z) (psi s y' z) = true) →
    (lt (spArg (ρ.v i) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v i) z z) (psi s y z) = true) →
    (split y' (psi (succ s) z z)).1 < (split y (psi (succ s) z z)).1 →
    ∀ g ∈ comps (ρ.v i) y', g ∉ comps s y' → psi s y z < g → lt s (lev g) = true → g ≤ H s y →
      g ≤ H s y'

theorem HardArgI.toGap {M : Mat} {x : Nat} {ρ ρ' : Valn} {rk : Bool → Nat → Nat} (h : HardArgI M x ρ ρ' rk) :
    HardGapI M x ρ ρ' rk :=
  fun i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi g hg _ _ _ _ =>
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
  exact hard_descent2 hc' hc has' hl ht'.1 hhi (by rw [hvM]; exact hfr) hot
    (h i hi Lc cs hcl hv hPO hPV hlow s y' y hs' hs has ht' ht hhi)

end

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

/-- Residual `ws`: the weak sources at the bump terms (`BumpWeakShapeSrcB` and `WeakCS2`). -/
def HBumpWeakSrc : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk →
    BumpWeakSrcB2 M (M.length - 1) ρ (drop1 M (M.length - 1) rk)

/-- Residual `ab`: the absorption at the bump terms, or its weak route. -/
def HBumpAbs : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk → BumpAbsCB2 M (M.length - 1) ρ

/-- Residual `ua`: the absorption at the upgrade of `x − 1` (canonical form), or its weak route. -/
def HUpgAbsC : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → Inv3V3 M ρ rk → UpgAbsC M ρ

theorem hDropInputsI_of_parts (hH : HHardGap) (hW : HBumpWeakSrc) (hA : HBumpAbs) (hU : HUpgAbsC) :
    HDropInputsI :=
  fun M ρ rk hM hS hl I =>
    have S := sInv_std hM hS
    ⟨hardArgI_of_gap (show M.length - 1 + 1 = M.length by omega) S.r0p S.z2 S.sibDec S.z1c S.uat
        I.cons I.good I.vs I.fo (hH M ρ rk hM hS hl I),
      hW M ρ rk hM hS hl I, hA M ρ rk hM hS hl I,
    ua_of_upgAbsC I.cons I.good hl (hU M ρ rk hM hS hl I)⟩

/-- **`HDropInputsV3` from the four residuals** `HHardGap`, `HBumpWeakSrc`, `HBumpAbs`, `HUpgAbsC`. -/
theorem hDropInputsV3_of_parts (hH : HHardGap) (hW : HBumpWeakSrc) (hA : HBumpAbs) (hU : HUpgAbsC) :
    HDropInputsV3 :=
  hDropInputsV3_of_I (hDropInputsI_of_parts hH hW hA hU)

/-- The four residuals follow from `HDropInputsV3` (they are not stronger than the original inputs). -/
theorem parts_of_hDropInputsV3 (h : HDropInputsV3) : HHardGap ∧ HBumpWeakSrc ∧ HBumpAbs ∧ HUpgAbsC :=
  ⟨fun M ρ rk hM hS hl I => (HardArg.toI (h M ρ rk hM hS hl I).hard rk).toGap,
    fun M ρ rk hM hS hl I => (h M ρ rk hM hS hl I).ws,
    fun M ρ rk hM hS hl I => (h M ρ rk hM hS hl I).ab,
    fun M ρ rk hM hS hl I => by
      intro i k hi hu
      have hiM : i < M.length := by omega
      obtain ⟨_, _, _, _, hv, hs⟩ := upg_target_val I.cons I.good hiM hu
      exact (h M ρ rk hM hS hl I).ua i k _ hi hu hv (by
        obtain ⟨_, s, y, e⟩ := hs
        rw [e]; simp)⟩

#print axioms comps_small_of_lhd
#print axioms vsmallNew_at
#print axioms drop_all_hardWIB
#print axioms hard_descent
#print axioms hard_descent2
#print axioms hDropInputsV3_of_I
#print axioms hDropInputsV3_of_parts
#print axioms parts_of_hDropInputsV3

end Ytosk.ADr
