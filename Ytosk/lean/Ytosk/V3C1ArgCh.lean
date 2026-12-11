/-
**`C1X1Lhd` from a chain of frames** (2026-12-11).

`C1X1Lhd` asks `X₁ ⊴ Y` for the arguments of `r` in `T = M.take x` and in `M`.  The relation of the `ψ` terms that
the drop lemma gives does not give the relation of their arguments (`c1-lev-t/search_arg_lhd.py`), but the arguments
are built frame by frame: with `CL(c) = pre ++ [b]` in `T` and in `M`, the same `v(c)` and the same `o` on `pre`, the
argument of `c` is `step v(c) B v(b) arg(b)` (`c1_arg_last_step`), and
* if neither step triggers, `o_T(b) ⊴ o_M(b)` gives the relation (`lhdE_step_nn'`);
* if both trigger with the same subscript and a nonzero low part, the arguments are the high part followed by
  `o(b)` (`H_eq`), so with the same high part `o_T(b) ⊴ o_M(b)` gives the relation (`lhdE_app`);
* if both trigger with high arguments, the arguments of `c` are those of `b` (`H_of_high`): one frame down.
`ArgCh` is this chain; `argCh_lhd` gives `⊴` of the arguments at its top.  Measured: the chain exists at `r` in every
C1 matrix of the eight sets of `c1-lev-t`, of depth at most 2 (`probe_x1chain.py`).
-/
import Ytosk.V3C1X1Lhd

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- The step of the child `ψ_s(y)` on the state `B` at the level `a` triggers. -/
def ChTrig (a B s y : T) : Prop := lt B y = true ∧ lt (psi a z z) (psi s y z) = true

/-- **The chain of frames from `c`** (`N` with `τ`, `M` with `ρ`): see the file header. -/
inductive ArgCh (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL N c = [] → CL M c = [] → ArgCh N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL N c = pre ++ [b] → CL M c = pre ++ [b] → τ.v c = ρ.v c →
      (∀ d ∈ pre, τ.o d = ρ.o d) → LhdE (τ.o b) (ρ.o b) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (τ.v b) (argT N τ b) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) → ArgCh N M τ ρ c
  | lo {c b : Nat} {pre : List Nat} : CL N c = pre ++ [b] → CL M c = pre ++ [b] → τ.v c = ρ.v c →
      (∀ d ∈ pre, τ.o d = ρ.o d) → LhdE (τ.o b) (ρ.o b) → τ.v b = ρ.v b →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT N τ b) →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).1 = (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).1 →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).2 ≠ z →
      (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).2 ≠ z → ArgCh N M τ ρ c
  | hi {c b : Nat} {pre : List Nat} : CL N c = pre ++ [b] → CL M c = pre ++ [b] → τ.v c = ρ.v c →
      (∀ d ∈ pre, τ.o d = ρ.o d) → τ.v b = ρ.v b →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT N τ b) →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
      (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
      ArgCh N M τ ρ b → ArgCh N M τ ρ c

section
variable {N M : Mat} {τ ρ : Valn} (hC' : Cons N τ) (hG' : Good3 N τ) (hC : Cons M ρ) (hG : Good3 M ρ)
include hC' hG' hC hG

/-- The argument of `c` in `N` written with the state of `M` (the same `v(c)` and the same `o` on `pre`). -/
theorem argT_N_step {c b : Nat} {pre : List Nat} (hN : CL N c = pre ++ [b]) (hv : τ.v c = ρ.v c)
    (hpre : ∀ d ∈ pre, τ.o d = ρ.o d) :
    argT N τ c = step (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (τ.v b) (argT N τ b) z := by
  rw [c1_arg_last_step hC' hG' hN, hv, List.map_congr_left hpre]

/-- The state before the last counted child is at least its value (`M`). -/
theorem state_ge_last {c b : Nat} {pre : List Nat} (hM : CL M c = pre ++ [b]) :
    ∀ q ∈ summands (spArg (ρ.v c) z (sumN (pre.map ρ.o))), ρ.o b ≤ q := by
  have hb : b ∈ CL M c := by rw [hM]; simp
  have hcM : c < M.length := by
    have h2 := mem_children (cl_mem_children hb); omega
  obtain ⟨hs, hp⟩ := cl_vals hC hG hcM
  rw [hM, List.map_append] at hs hp
  have hsL : ∀ t ∈ pre.map ρ.o, Single t := fun t ht => hs t (List.mem_append_left _ ht)
  have hpL : (pre.map ρ.o).Pairwise (fun a b => b ≤ a) := (List.pairwise_append.mp hp).1
  have hLc : ∀ t ∈ pre.map ρ.o, ρ.o b ≤ t := fun t ht => (List.pairwise_append.mp hp).2.2 t ht _ (by simp)
  have hLs := sumN_dec _ hsL hpL
  have hsb : Single (ρ.o b) := hs _ (List.mem_append_right _ (by simp))
  obtain ⟨s0, y0, h0⟩ := hsb.2
  rw [h0]
  apply spArg_summands_ge ⟨s0, y0, rfl⟩ (sumN (pre.map ρ.o)) z hLs.1
  · rw [hLs.2]; intro q hq; rw [← h0]; exact hLc q hq
  · simp [summands]

/-- **`⊴` of the arguments at the top of a chain.** -/
theorem argCh_lhd : ∀ {c : Nat}, ArgCh N M τ ρ c → LhdE (argT N τ c) (argT M ρ c) := by
  intro c h
  induction h with
  | nil hN hM =>
    left; simp [argT, hN, hM, sumN, spArg]
  | @nn c b pre hN hM hv hpre hrel hn' hn =>
    have hbN : b < N.length := (mem_children (cl_mem_children (show b ∈ CL N c by rw [hN]; simp))).2
    have hbM : b < M.length := (mem_children (cl_mem_children (show b ∈ CL M c by rw [hM]; simp))).2
    rw [argT_N_step hC' hG' hC hG hN hv hpre, c1_arg_last_step hC hG hM]
    have hX : LhdE (psi (τ.v b) (argT N τ b) z) (psi (ρ.v b) (argT M ρ b) z) := by
      have e1 : τ.o b = psi (τ.v b) (argT N τ b) z := o_cl_eq hC' hG' hbN
      have e2 : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hC hG hbM
      rw [← e1, ← e2]; exact hrel
    have hB := state_ge_last hC' hG' hC hG hM
    have e2 : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hC hG hbM
    rw [e2] at hB
    exact lhdE_step_nn' hX hn' hn hB
  | @lo c b pre hN hM hv hpre hrel hvb ht' ht hhi hlo' hlo =>
    have hbN : b < N.length := (mem_children (cl_mem_children (show b ∈ CL N c by rw [hN]; simp))).2
    have hbM : b < M.length := (mem_children (cl_mem_children (show b ∈ CL M c by rw [hM]; simp))).2
    rw [argT_N_step hC' hG' hC hG hN hv hpre, c1_arg_last_step hC hG hM, hvb]
    have e1 : τ.o b = psi (ρ.v b) (argT N τ b) z := by rw [← hvb]; exact o_cl_eq hC' hG' hbN
    have e2 : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hC hG hbM
    have hot' : isOT (psi (ρ.v b) (argT N τ b) z) = true := by rw [← e1]; exact hG'.ot_o b hbN
    have hot : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← e2]; exact hG.ot_o b hbM
    unfold ChTrig at ht' ht
    unfold step
    rw [if_pos ht', if_pos ht, H_eq hot', H_eq hot, if_neg hlo', if_neg hlo, hhi]
    apply lhdE_app
    rw [← e1, ← e2]; exact hrel
  | @hi c b pre hN hM hv hpre hvb ht' ht hh' hh _ ih =>
    have hbM : b < M.length := (mem_children (cl_mem_children (show b ∈ CL M c by rw [hM]; simp))).2
    have hs : isOT (ρ.v b) = true := hG.ot_v b hbM
    rw [argT_N_step hC' hG' hC hG hN hv hpre, c1_arg_last_step hC hG hM, hvb]
    unfold ChTrig at ht' ht
    unfold step
    rw [if_pos ht', if_pos ht, H_of_high hs hh', H_of_high hs hh]
    exact ih

end

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of frames exists at `r`, and the argument `Y` of `r`
in `M` is high. -/
def C1ArgCh (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgCh (M.take (r + L)) M τ ρ r ∧
      (∀ g ∈ summands (argT M ρ r), ¬ g < psi (succ (ρ.v r)) z z)

/-- **`C1X1Lhd` from `C1ArgCh`.** -/
theorem c1X1Lhd_of_ch {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgCh M ρ) :
    C1X1Lhd M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  obtain ⟨hch, hhi⟩ := h r L hlen hr q hq hqr hncl hun τ hτ
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG' := good3_take_anyV3U (coreW C.S C.I) (C.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG'
  exact ⟨argT M ρ r, o_cl_eq C.I.cons C.I.good hrM, hhi, argCh_lhd hτ hG' C.I.cons C.I.good hch⟩

end Ytosk.ACpF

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
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hCh : T2AtV3 (fun M ρ => ACpF.C1ArgCh M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hCh hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgCh`** (2026-12-11): `res75` with `C1X1Lhd` from the chain (`c1X1Lhd_of_ch`). -/
theorem translation_order_res76
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res75 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1X1Lhd_of_ch C (hCh M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res86
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res85 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1X1Lhd_of_ch C (hCh M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.argCh_lhd
#print axioms Ytosk.ACpF.c1X1Lhd_of_ch
#print axioms Ytosk.V3Main.SeedPF.translation_order_res76
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res86
