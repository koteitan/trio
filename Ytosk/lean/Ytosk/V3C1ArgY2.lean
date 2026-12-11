/-
**The chain with the triggers in `M` only** (2026-12-11).

`C1ArgChY` (`V3C1ArgY.lean`) asks for the chain `ArgChM`, whose rewriting frames (`lo`, `hi`) state the trigger in
`T = M.take x`.  Here the trigger is stated in `M`, with `b` the only counted child of `c` (measured: every rewriting
frame of `M` on the chain has `pre = []`), and the trigger in `T` is proved: the counted children of `b` agree in `T`
and `M` (`cl_C`, `cl_take_C`), so the argument of `o_T(b)` is nonzero with the one of `o_M(b)` (`argT_ne_zero_iff`); a
column of `T` with a nonzero argument keeps its `v` (`new_rewrite_same_v2`), and `v(c)` is kept (`frame_take`).
`C1ArgChY2`: top theorems `res80`, `res90`.

**`C1ArgChY2` is false** (measured the same day, `probe_x1y2.py` on `descA_unt`): 7 C1 matrices have a rewriting frame
with earlier counted children, e.g. the 19 columns `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)
(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(5,1,0)(1,1,1)(2,1,1)` with `r = 0`, `CL_M(r) = [1, 7]`.  So `res80`,
`res90` take a false hypothesis.  `V3C1ArgY3.lean` allows earlier counted children (`C1ArgChY3`, `res81`, `res91`).
-/
import Ytosk.V3C1ArgY

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of frames with the triggers in `M`**: at a rewriting frame `b` is the only counted child of `c`. -/
inductive ArgChY2 (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChY2 N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      (argT N τ b = z → LhdE (τ.v b) (ρ.v b)) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) → ArgChY2 N M τ ρ c
  | lo {c b : Nat} : CL M c = [b] → ChTrig (ρ.v c) z (ρ.v b) (argT M ρ b) →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).1 = (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).1 →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).2 ≠ z →
      (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).2 ≠ z → ArgChY2 N M τ ρ c
  | hi {c b : Nat} : CL M c = [b] → ChTrig (ρ.v c) z (ρ.v b) (argT M ρ b) →
      (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
      (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
      ArgChY2 N M τ ρ b → ArgChY2 N M τ ρ c

theorem lt_z_of_ne' {y : T} (h : y ≠ z) : lt z y = true := by
  cases y with
  | z => exact absurd rfl h
  | psi => rfl

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
  (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none)
  {τ : Valn} (hτ : Cons (M.take (r + L)) τ) (hG' : Good3 (M.take (r + L)) τ)
  (hRk' : Rk (M.take (r + L)) rk) (hdrop : ∀ i, i < r + L → PO ρ τ i ∧ PV2 M ρ τ i)
include hM hS I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop

/-- **One rewriting frame**: the trigger in `M` gives the one in `T`, when `b` is the only counted child. -/
theorem trig_take_of_M {c b : Nat} (hrc : r ≤ c) (hc : c < r + L) (hcq : c ≠ q) (hcl : CL M c = [b])
    (ht : ChTrig (ρ.v c) z (ρ.v b) (argT M ρ b)) :
    ChTrig (τ.v c) (spArg (τ.v c) z (sumN (([] : List Nat).map τ.o))) (τ.v b) (argT (M.take (r + L)) τ b) := by
  have hx : r + L + 1 = M.length := hlen
  have hpq : par M 0 q = some r := par0_q_t2 hM hS I hlen hr hq hqr
  have hCL : ∀ c, c < r + L → c ≠ q → c ≠ r → CL (M.take (r + L)) c = CL M c := fun c hc hcq hcr =>
    cl_take_C hM hS I hlen hr hq hqr hc hcq hcr
  have hCLc : CL (M.take (r + L)) c = CL M c := by
    by_cases hcr : c = r
    · subst hcr; exact (cl_C hM hS I hlen hr hq hqr hncl hun).symm
    · exact hCL c hc hcq hcr
  have hbM : b ∈ CL M c := by rw [hcl]; simp
  have hbc := cl_mem_children hbM
  have hpb := (mem_children_iff.mp hbc).2
  have hcb : c < b := (mem_children hbc).1
  have hbx : b < r + L := by
    have hbl := (mem_children hbc).2
    have hbx' : b ≠ r + L := by intro e; rw [e, hq] at hpb; cases hpb; exact hcq rfl
    omega
  have hbq : b ≠ q := by
    intro e
    rw [e, hpq] at hpb; cases hpb
    exact hncl ⟨[], by rw [hcl, e]; rfl⟩
  have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hbM' : b < M.length := by omega
  -- the argument of `o_T(b)` is nonzero
  have hyM : argT M ρ b ≠ z := ne_z_of_lt ht.1
  have hclb : CL M b ≠ [] := (AC2.argT_ne_zero_iff I.cons I.good hbM').mp hyM
  have hyT : argT (M.take (r + L)) τ b ≠ z := by
    apply (AC2.argT_ne_zero_iff hτ hG' hbN).mpr
    rw [hCL b hbx hbq (by omega)]; exact hclb
  -- `v(b)` and `v(c)` are kept
  have hoT : τ.o b = psi (τ.v b) (argT (M.take (r + L)) τ b) z := o_cl_eq hτ hG' hbN
  have hvb : τ.v b = ρ.v b :=
    new_rewrite_same_v2 hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hdrop hbx hoT hyT
  have hvc : τ.v c = ρ.v c :=
    (frame_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hc
      (L := []) (c := b) (R := []) (by rw [hCLc, hcl]; rfl)).1
  refine ⟨lt_z_of_ne' hyT, ?_⟩
  rw [hvb, hvc]
  have h2 : psi (ρ.v c) z z < psi (ρ.v b) (argT M ρ b) z := ht.2
  show psi (ρ.v c) z z < psi (ρ.v b) (argT (M.take (r + L)) τ b) z
  rcases psi_lt_psi_z_iff.mp h2 with h | ⟨h, _⟩
  · exact psi_lt_psi_z_iff.mpr (Or.inl h)
  · exact psi_lt_psi_z_iff.mpr (Or.inr ⟨h, lt_z_of_ne' hyT⟩)

/-- **`ArgChM` from `ArgChY2`** (case C1): the chain stays below `x`, away from `q`, and at or below `r`. -/
theorem argChM_of_Y2 :
    ∀ {c : Nat}, ArgChY2 (M.take (r + L)) M τ ρ c → r ≤ c → c < r + L → c ≠ q →
      ArgChM (M.take (r + L)) M τ ρ c := by
  have hpq : par M 0 q = some r := par0_q_t2 hM hS I hlen hr hq hqr
  have hnext : ∀ c b, r ≤ c → c ≠ q → CL M c = [b] → r ≤ b ∧ b < r + L ∧ b ≠ q := by
    intro c b hrc hcq hcl
    have hbM : b ∈ CL M c := by rw [hcl]; simp
    have hbc := cl_mem_children hbM
    have hpb := (mem_children_iff.mp hbc).2
    have hbl := (mem_children hbc).1
    have hbl' := (mem_children hbc).2
    refine ⟨by omega, ?_, ?_⟩
    · have hbx : b ≠ r + L := by intro e; rw [e, hq] at hpb; cases hpb; exact hcq rfl
      omega
    · intro e
      rw [e, hpq] at hpb; cases hpb
      exact hncl ⟨[], by rw [hcl, e]; rfl⟩
  intro c h
  induction h with
  | @nil c hM' => intro _ _ _; exact ArgChM.nil hM'
  | @nn c b pre hM' hrelv hn => intro _ _ _; exact ArgChM.nn hM' hrelv hn
  | @lo c b hM' ht hhi hlo' hlo =>
    intro hrc hc hcq
    exact ArgChM.lo (pre := []) (by rw [hM']; rfl)
      (trig_take_of_M hM hS I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop hrc hc hcq hM' ht) hhi hlo' hlo
  | @hi c b hM' ht hh' hh _ ih =>
    intro hrc hc hcq
    obtain ⟨hrb, hbx, hbq⟩ := hnext c b hrc hcq hM'
    exact ArgChM.hi (pre := []) (by rw [hM']; rfl)
      (trig_take_of_M hM hS I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop hrc hc hcq hM' ht) hh' hh
      (ih hrb hbx hbq)

end

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of frames with the triggers in `M` exists at `r`. -/
def C1ArgChY2 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChY2 (M.take (r + L)) M τ ρ r

/-- **`C1ArgChY` from `C1ArgChY2`.** -/
theorem c1ArgChY_of_Y2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgChY2 M ρ) :
    C1ArgChY M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx : r + L + 1 = M.length := hlen
  obtain ⟨hC1, hR1, hG1, hd1⟩ := t2_drop_ctxV3 I (C.drop (by omega)) hx
  have hA := agree_of_cons hτ hC1 hR1
  have hG' : Good3 (M.take (r + L)) τ := good3_congr hG1 (agree_of_cons hC1 hτ hR1)
  have hdrop : ∀ i, i < r + L → PO ρ τ i ∧ PV2 M ρ τ i := by
    intro i hi
    have hiN : i < (M.take (r + L)).length := by rw [lenT hx]; exact hi
    exact po_pv2_of_eq (hA i hiN).1 (hA i hiN).2 (hd1 i hi)
  exact argChM_of_Y2 C.std C.ne I hlen hr hq hqr hncl hun hτ hG' hR1 hdrop
    (h r L hlen hr q hq hqr hncl hun τ hτ) (le_refl r) hrx (Ne.symm hqr)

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
    (hChY2 : T2AtV3 (fun M ρ => ACpF.C1ArgChY2 M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChY2 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChY2`** (2026-12-11): `res79` with `C1ArgChY` from `C1ArgChY2` (`c1ArgChY_of_Y2`). -/
theorem translation_order_res80
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res79 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChY_of_Y2 C (hChY2 M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res90
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res89 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChY_of_Y2 C (hChY2 M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.trig_take_of_M
#print axioms Ytosk.ACpF.argChM_of_Y2
#print axioms Ytosk.ACpF.c1ArgChY_of_Y2
#print axioms Ytosk.V3Main.SeedPF.translation_order_res80
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res90
