/-
**The chain with the triggers in `M`, with earlier counted children** (2026-12-11).

`C1ArgChY2` (`V3C1ArgY2.lean`) asked `pre = []` at a rewriting frame; that is false (`descA_unt`, 19 columns:
`CL_M(r) = [1, 7]` and the step of `7` rewrites).  Here a rewriting frame may have earlier counted children `pre`.  The
trigger in `T = M.take x` is proved from the trigger in `M`: `v(c)` and the values on `pre` are kept (`frame_take`), so
the state `B` before `b` is the same in `T` and `M`; at a `lo` frame `B ≤ H`, the common high part of the arguments
of `b` (otherwise `H + lo_M < B` by `app_lt_of_lt_hi`, since the summands of `B` are at least `o_M(b)`
(`state_ge_last`) and the low summands of the argument are below `o_M(b)` (`lo_summands_lt`)), so `B < H + lo_T`; at a
`hi` frame `B < arg_T(b)` is a field.  Then the argument of `o_T(b)` is nonzero, `v(b)` is kept (`new_rewrite_same_v2`),
and the second half of the trigger follows from the one in `M`.  `C1ArgChY3`: top theorems `res81`, `res91`.
-/
import Ytosk.V3C1ArgY2

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of frames with the triggers in `M`** (earlier counted children allowed). -/
inductive ArgChY3 (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChY3 N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      (argT N τ b = z → LhdE (τ.v b) (ρ.v b)) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) → ArgChY3 N M τ ρ c
  | lo {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).1 = (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).1 →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).2 ≠ z →
      (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).2 ≠ z → ArgChY3 N M τ ρ c
  | hi {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true →
      (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
      (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
      ArgChY3 N M τ ρ b → ArgChY3 N M τ ρ c

/-- **At a `lo` frame the state is below the argument in `T`**: the state is at most the common high part. -/
theorem lo_state_lt {N M : Mat} {τ ρ : Valn} (hC' : Cons N τ) (hG' : Good3 N τ) (hC : Cons M ρ) (hG : Good3 M ρ)
    {c b : Nat} {pre : List Nat} (hcl : CL M c = pre ++ [b])
    (ht : ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b))
    (hhi : (split (argT N τ b) (psi (succ (ρ.v b)) z z)).1 = (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).1)
    (hloT : (split (argT N τ b) (psi (succ (ρ.v b)) z z)).2 ≠ z)
    (hloM : (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).2 ≠ z) :
    lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true := by
  set B := spArg (ρ.v c) z (sumN (pre.map ρ.o)) with hBdef
  set θ := psi (succ (ρ.v b)) z z
  have hbM : b ∈ CL M c := by rw [hcl]; simp
  have hbl : b < M.length := (mem_children (cl_mem_children hbM)).2
  have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hC hG hbl
  have hot : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← hoM]; exact hG.ot_o b hbl
  have hB : ∀ q ∈ summands B, ρ.o b ≤ q := state_ge_last hC' hG' hC hG hcl
  have hyM := split_app θ (argT M ρ b)
  have hyT := split_app θ (argT N τ b)
  rw [hhi] at hyT
  -- `B ≤ H`
  have hBH : B ≤ (split (argT M ρ b) θ).1 := by
    by_contra hn
    have hHB : (split (argT M ρ b) θ).1 < B := lt_of_not_ge hn
    have hL : (split (argT M ρ b) θ).2 = z ∨ head (split (argT M ρ b) θ).2 < psi (ρ.v b) (argT M ρ b) z :=
      Or.inr (lo_summands_lt hot _ (head_mem_summands hloM))
    have := app_lt_of_lt_hi (θ := psi (ρ.v b) (argT M ρ b) z) hHB
      (fun q hq => by rw [← hoM]; exact not_lt.mpr (hB q hq)) hL
    rw [hyM] at this
    have h1 : B < argT M ρ b := ht.1
    exact lt_asymm h1 this
  have h2 : (split (argT M ρ b) θ).1 < argT N τ b := by
    rw [← hyT]; exact lt_app_of hloT
  exact lt_of_le_of_lt hBH h2

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
  (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none)
  {τ : Valn} (hτ : Cons (M.take (r + L)) τ) (hG' : Good3 (M.take (r + L)) τ)
  (hRk' : Rk (M.take (r + L)) rk) (hdrop : ∀ i, i < r + L → PO ρ τ i ∧ PV2 M ρ τ i)
include hM hS I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop

/-- **One rewriting frame**: the trigger in `M` and `B < arg_T(b)` give the trigger in `T`. -/
theorem trig_take_of_lt {c b : Nat} {pre : List Nat} (hrc : r ≤ c) (hc : c < r + L) (hcq : c ≠ q)
    (hcl : CL M c = pre ++ [b])
    (ht : ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b))
    (hBT : lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true) :
    ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT (M.take (r + L)) τ b) := by
  have hx : r + L + 1 = M.length := hlen
  have hpq : par M 0 q = some r := par0_q_t2 hM hS I hlen hr hq hqr
  have hCLc : CL (M.take (r + L)) c = CL M c := by
    by_cases hcr : c = r
    · subst hcr; exact (cl_C hM hS I hlen hr hq hqr hncl hun).symm
    · exact cl_take_C hM hS I hlen hr hq hqr hc hcq hcr
  have hbM : b ∈ CL M c := by rw [hcl]; simp
  have hbc := cl_mem_children hbM
  have hpb := (mem_children_iff.mp hbc).2
  have hbl := (mem_children hbc).2
  have hbx : b < r + L := by
    have hbx' : b ≠ r + L := by intro e; rw [e, hq] at hpb; cases hpb; exact hcq rfl
    omega
  have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hyT : argT (M.take (r + L)) τ b ≠ z := ne_z_of_lt hBT
  have hoT : τ.o b = psi (τ.v b) (argT (M.take (r + L)) τ b) z := o_cl_eq hτ hG' hbN
  have hvb : τ.v b = ρ.v b :=
    new_rewrite_same_v2 hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hdrop hbx hoT hyT
  obtain ⟨hvc, hpre, _⟩ := frame_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hc
      (L := pre) (c := b) (R := []) (by rw [hCLc, hcl])
  rw [hvc, hpre, hvb]
  refine ⟨hBT, ?_⟩
  have h2 : psi (ρ.v c) z z < psi (ρ.v b) (argT M ρ b) z := ht.2
  show psi (ρ.v c) z z < psi (ρ.v b) (argT (M.take (r + L)) τ b) z
  rcases psi_lt_psi_z_iff.mp h2 with h | ⟨h, _⟩
  · exact psi_lt_psi_z_iff.mpr (Or.inl h)
  · exact psi_lt_psi_z_iff.mpr (Or.inr ⟨h, lt_z_of_ne' hyT⟩)

/-- **`ArgChM` from `ArgChY3`** (case C1). -/
theorem argChM_of_Y3 :
    ∀ {c : Nat}, ArgChY3 (M.take (r + L)) M τ ρ c → r ≤ c → c < r + L → c ≠ q →
      ArgChM (M.take (r + L)) M τ ρ c := by
  have hpq : par M 0 q = some r := par0_q_t2 hM hS I hlen hr hq hqr
  have hnext : ∀ c b pre, r ≤ c → c ≠ q → CL M c = pre ++ [b] → r ≤ b ∧ b < r + L ∧ b ≠ q := by
    intro c b pre hrc hcq hcl
    have hbM : b ∈ CL M c := by rw [hcl]; simp
    have hbc := cl_mem_children hbM
    have hpb := (mem_children_iff.mp hbc).2
    have hcb := (mem_children hbc).1
    have hbl' := (mem_children hbc).2
    refine ⟨by omega, ?_, ?_⟩
    · have hbx : b ≠ r + L := by intro e; rw [e, hq] at hpb; cases hpb; exact hcq rfl
      omega
    · intro e
      rw [e, hpq] at hpb; cases hpb
      exact hncl ⟨pre, by rw [hcl, e]⟩
  intro c h
  induction h with
  | @nil c hM' => intro _ _ _; exact ArgChM.nil hM'
  | @nn c b pre hM' hrelv hn => intro _ _ _; exact ArgChM.nn hM' hrelv hn
  | @lo c b pre hM' ht hhi hlo' hlo =>
    intro hrc hc hcq
    have hBT := lo_state_lt hτ hG' I.cons I.good hM' ht hhi hlo' hlo
    exact ArgChM.lo hM'
      (trig_take_of_lt hM hS I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop hrc hc hcq hM' ht hBT) hhi hlo' hlo
  | @hi c b pre hM' ht hBT hh' hh _ ih =>
    intro hrc hc hcq
    obtain ⟨hrb, hbx, hbq⟩ := hnext c b pre hrc hcq hM'
    exact ArgChM.hi hM'
      (trig_take_of_lt hM hS I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop hrc hc hcq hM' ht hBT) hh' hh
      (ih hrb hbx hbq)

end

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of frames with the triggers in `M` exists at `r`. -/
def C1ArgChY3 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChY3 (M.take (r + L)) M τ ρ r

/-- **`C1ArgChY` from `C1ArgChY3`.** -/
theorem c1ArgChY_of_Y3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgChY3 M ρ) :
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
  exact argChM_of_Y3 C.std C.ne I hlen hr hq hqr hncl hun hτ hG' hR1 hdrop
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
    (hChY3 : T2AtV3 (fun M ρ => ACpF.C1ArgChY3 M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChY3 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChY3`** (2026-12-11): `res79` with `C1ArgChY` from `C1ArgChY3` (`c1ArgChY_of_Y3`). -/
theorem translation_order_res81
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res79 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChY_of_Y3 C (hChY3 M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res91
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res89 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChY_of_Y3 C (hChY3 M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.lo_state_lt
#print axioms Ytosk.ACpF.trig_take_of_lt
#print axioms Ytosk.ACpF.argChM_of_Y3
#print axioms Ytosk.ACpF.c1ArgChY_of_Y3
#print axioms Ytosk.V3Main.SeedPF.translation_order_res81
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res91
