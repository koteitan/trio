/-
**fd-shift: `T2CopyK FDshAt` from the component conditions `FDIn` at the rewriting copy frames (2026-11-15, agent CpF).**

`FDshAt` (the `σ`-invariance of `FrameDom` at a copy frame) speaks of every `C` in an interval.  The term lemma
`FDCopyRoot.frameDom_sh_root` derives it from three component conditions: `VDomF V V′ a` (the components of `V′`, at
every level `≤ f(a)`), the domination of the components of `V` at the levels `≤ V`, and `KG` at the level `V` when
`a = V`.  `VDomF` at every copy frame with a counted child is false on a grafted set (the residual `T2CopyK CopyVDomK`
of an earlier top theorem).  `FDIn` asks the first two conditions only at the frames where `FDshAt` has something to
prove: the child rewrites and its subscript is above `V`.  `KG` at `a = V` comes from `T2VRAK KAG2` (the third
alternative of `KAG2` is empty when `a = V`), the standard form of the state from `FrameOT` of `M[n − 1]`.
-/
import Ytosk.V3KAG2Prefix
import Ytosk.V3FDCopyRoot

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The component conditions at a rewriting copy frame** with the subscript of the child above `V`:
`VDomF V V′ a`, and every component of `V` at a level `u ≤ V` is at most `Ω_{f(a)}` or below a component of `f(a)`. -/
def FDIn (V V' a : T) (Lv : List T) (cv : T) : Prop :=
  ∀ s y, cv = psi s y z → V < s →
    lt (spArg a z (sumN Lv)) y = true → lt (psi a z z) (psi s y z) = true →
    VDomF V V' a ∧ ∀ u, u ≤ V → ∀ d ∈ comps u V,
      d ≤ psi (shf V V' a) z z ∨ ∃ e ∈ comps u (shf V V' a), d ≤ e

theorem compsAN_z (V u : T) (n : Nat) : compsAN V u n z = [] := by
  cases n <;> simp [compsAN]

/-- **`T2CopyK FDshAt`** at a step of type `t = 2` from `FDIn`, `T2VRAK KAG2` and `FrameOT` of the expansions. -/
theorem t2CopyK_FDshAt_of_in {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hSeedFO : T2SeedFrames QFO M) (hIn : T2CopyK FDIn M) (hAG : T2VRAK KAG2 M) :
    T2CopyK FDshAt M := by
  have hM := C.std
  have hS := C.ne
  have hl : 2 ≤ M.length := len2_of_t2 C hz h2
  have I := coreW C.S C.I
  have D := C.drop hl
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have hT : ∀ τ, Cons (M.take (M.length - 1)) τ → FrameOT (M.take (M.length - 1)) τ :=
    fun τ hτ => clField_congr (Q := QFO) I1.fo (agree_of_cons I1.cons hτ I1.rank)
  have hF := frameOT_expand_t2V3U hB hM hS I D hz h2 hT hSeedFO
  have hCR := t2CopyResV3 hM hS I hz h2
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  intro r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
  change Cons (G2 M r L n) σ at hCN
  change Cons (G2 M r L (n - 1)) ρP at hCP
  change Good3 (G2 M r L (n - 1)) ρP at hGP
  change i < (G2 M r L (n - 1)).length at hi
  change TRIO.le1 (G2 M r L (n - 1)) r i at hg
  change CL (G2 M r L (n - 1)) i = Lc ++ c :: R at hCL
  have hx : M.length - 1 = r + L := by omega
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hl hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hc : c ∈ CL (G2 M r L (n - 1)) i := by rw [hCL]; simp
  have hFOP : FrameOT (G2 M r L (n - 1)) ρP := by
    rw [← hexp (n - 1)] at hCP ⊢
    exact hF (n - 1) (by omega) ρP hCP
  obtain ⟨_hKV, _hBase, hV', hVV⟩ := hCR r L hlen hr n hn σ ρP hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hV := hGP.ot_v r hrP
  have ha := hGP.ot_v i hi
  have hVa := v_le_of_le1 (vMono1_of hCP hGP) (i + 1) r i (Nat.lt_succ_self i) hg
  intro s y hcv hVs htr1 htr2 hFD
  obtain ⟨hDom, hRoot⟩ := hIn r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL s y hcv hVs htr1 htr2
  have hcOT : isOT (psi s y z) = true := by
    rw [← hcv]
    exact hGP.ot_o c (mem_children (cl_mem_children hc)).2
  have hKG : ρP.v i = ρP.v r → ∀ fuel d,
      d ∈ compsAN (ρP.v r) (ρP.v r) fuel (sub s (ρP.v r)) →
      d ≤ psi s z z ∨ d ≤ spArg (ρP.v i) z (sumN (Lc.map ρP.o)) := by
    intro haV fuel d hd
    have hK := hAG r L hlen hr n hn σ ρP hCN hCP hGP i hri hi hg Lc c R hCL
      (ρP.v r) (Or.inl haV.symm) (le_refl _)
    rcases hK.2 s y hcv hVs fuel d hd with h | h | ⟨m, d', hd', _⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [haV, sub_self_T, compsAN_z] at hd'
      simp at hd'
  exact FDCopyRoot.frameDom_sh_root hV hV' hVV ha hVa hcOT rfl
    (hFOP i hi Lc c R hCL) hVs htr2 hDom hRoot hKG hFD

/-- **The residual `hFD` of `translation_order_res30`** from `FDIn` at the rewriting copy frames, the residual
`hAGP` (`T2VRAK KAG2P`), and two facts that the chain of the top theorem derives from the other residuals:
`T2BelowAtV3U` and the standard form of the states at the seed frames. -/
theorem hFD_of_in (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M)) :
    T2AtV3 (fun M _ => T2CopyK FDshAt M) :=
  fun M ρ rk C hz h2 => t2CopyK_FDshAt_of_in C hz h2 (hBXU M ρ rk C hz h2) (hFO M ρ rk C hz h2)
    (hIn M ρ rk C hz h2) (t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2))

#print axioms t2CopyK_FDshAt_of_in
#print axioms hFD_of_in

end Ytosk.ACpF
