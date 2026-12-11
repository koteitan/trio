/-
**The chain of frames without the counted children of `M.take x`** (2026-12-11).

`ArgChW` (`V3C1ArgW.lean`) asks at each frame `CL(c) = pre ++ [b]` in `T = M.take x` and in `M`.  In case C1 the
first follows from the second along the chain: the parent of `q` is `r` (`par0_q_t2`), so `x` and `q` are children of
no chain column other than `q` and `r`; at `r` the counted children agree (`cl_C`), and at a column `c ≠ q, r` below
`x` every counted child of `c` in `M` stays counted in `T` (`counted_take_of`), so `CL_T(c) = CL_M(c)`
(`cl_take_C`).  The chain never reaches `q`: `q` would be the last counted child of `r`.  `ArgChM` is `ArgChW` with
only `CL_M`, and in case `nn` with the argument `0` in `T` it asks `v_T(b) ⊴ v_M(b)` in place of `o_T(b) ⊴ o_M(b)`
(`lhdE_oq_v`); `argChW_of_M` gives `ArgChW`, and `C1ArgChM` the top theorems `res78`, `res88`.  Measured
(`c1-lev-t/probe_x1nn0.py`): that case occurs at 15,117 of 19,014 C1 matrices, always with `v_T(b) ◁ v_M(b)`; there `b`
has no counted children, and `v(b)` grows through the bump term of a child of `b` (`probe_x1vb.py`): `x` is a bump child
of `q`, which raises `v(q)`, and a column below `b` upgrades to `q`.
-/
import Ytosk.V3C1ArgW

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of frames from `c`, with the counted children of `M` only** (`N = M.take x` with `τ`, `M` with `ρ`). -/
inductive ArgChM (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChM N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      (argT N τ b = z → LhdE (τ.v b) (ρ.v b)) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) → ArgChM N M τ ρ c
  | lo {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT N τ b) →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).1 = (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).1 →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).2 ≠ z →
      (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).2 ≠ z → ArgChM N M τ ρ c
  | hi {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT N τ b) →
      (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
      (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
      ArgChM N M τ ρ b → ArgChM N M τ ρ c

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
include hM hS I hlen hr hq hqr

/-- **Case C1: away from `q` and `r`, `x` does not change the counted children.** -/
theorem cl_take_C {c : Nat} (hc : c < r + L) (hcq : c ≠ q) (hcr : c ≠ r) :
    CL (M.take (r + L)) c = CL M c := by
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hpq : par M 0 q = some r := par0_q_t2 hM hS I hlen hr hq hqr
  obtain ⟨Tl, hTl⟩ := cl_prefix (show r + L + 1 = M.length from hlen) I.r0p I.z2 I.sd I.z1 I.uat hc
  suffices hT : Tl = [] by rw [hTl, hT, List.append_nil]
  rcases Tl with _ | ⟨d, Tl'⟩
  · rfl
  · exfalso
    have hdM : d ∈ CL M c := by rw [hTl]; simp
    have hdc := cl_mem_children hdM
    have hcnt : Counted M c d := by unfold CL at hdM; simpa using (List.mem_filter.mp hdM).2
    have hpd := (mem_children_iff.mp hdc).2
    have hdl := (mem_children_iff.mp hdc).1
    have hdx : d ≠ r + L := by
      intro e; rw [e, hq] at hpd; cases hpd; exact hcq rfl
    have hdq : d ≠ q := by
      intro e; rw [e, hpq] at hpd; cases hpd; exact hcr rfl
    have hL' : 0 < r + L - q := by omega
    have hlen' : q + (r + L - q) + 1 = M.length := by omega
    have hp' : par M 0 (q + (r + L - q)) = some q := by rw [show q + (r + L - q) = r + L by omega]; exact hq
    have hcntT' := counted_take_of hlen' hL' hp' (show d < q + (r + L - q) by omega) hdq hcnt (by omega)
    rw [show q + (r + L - q) = r + L by omega] at hcntT'
    have hdcT : d ∈ children (M.take (r + L)) c := by
      rw [children_take, List.mem_filter]; exact ⟨hdc, by simp; omega⟩
    have hdT : d ∈ CL (M.take (r + L)) c := by
      unfold CL; exact List.mem_filter.mpr ⟨hdcT, by simpa using hcntT'⟩
    have hs := cl_sorted M c
    rw [hTl] at hs
    have := (List.pairwise_append.mp hs).2.2 d hdT d (by simp)
    omega

/-- **`ArgChW` from `ArgChM`** (case C1): the chain stays below `x` and away from `q`. -/
theorem argChW_of_M (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none) {τ : Valn}
    (hτ : Cons (M.take (r + L)) τ) (hG' : Good3 (M.take (r + L)) τ) :
    ∀ {c : Nat}, ArgChM (M.take (r + L)) M τ ρ c → c < r + L → c ≠ q → ArgChW (M.take (r + L)) M τ ρ c := by
  have hpq : par M 0 q = some r := par0_q_t2 hM hS I hlen hr hq hqr
  -- the counted children of a chain column agree in `T` and `M`
  have hCL : ∀ c, c < r + L → c ≠ q → CL (M.take (r + L)) c = CL M c := by
    intro c hc hcq
    by_cases hcr : c = r
    · subst hcr; exact (cl_C hM hS I hlen hr hq hqr hncl hun).symm
    · exact cl_take_C hM hS I hlen hr hq hqr hc hcq hcr
  -- the last counted child of a chain column is below `x` and is not `q`
  have hnext : ∀ c b pre, c ≠ q → CL M c = pre ++ [b] → b < r + L ∧ b ≠ q := by
    intro c b pre hcq hcl
    have hbM : b ∈ CL M c := by rw [hcl]; simp
    have hbc := cl_mem_children hbM
    have hpb := (mem_children_iff.mp hbc).2
    have hbl := (mem_children_iff.mp hbc).1
    refine ⟨?_, ?_⟩
    · have hbx : b ≠ r + L := by intro e; rw [e, hq] at hpb; cases hpb; exact hcq rfl
      omega
    · intro e
      rw [e, hpq] at hpb; cases hpb
      exact hncl ⟨pre, by rw [hcl, e]⟩
  intro c h
  induction h with
  | @nil c hM' =>
    intro hc hcq
    exact ArgChW.nil (by rw [hCL c hc hcq, hM']) hM'
  | @nn c b pre hM' hrelv hn =>
    intro hc hcq
    have hrel : argT (M.take (r + L)) τ b = z → LhdE (τ.o b) (ρ.o b) := by
      intro h0
      have hbM : b ∈ CL M c := by rw [hM']; simp
      have hbl := (mem_children (cl_mem_children hbM)).2
      have hbx := (hnext c b pre hcq hM').1
      have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
      have e1 : τ.o b = psi (τ.v b) z z := by rw [o_cl_eq hτ hG' hbN]; unfold argT at h0; rw [h0]
      rw [e1, o_cl_eq I.cons I.good hbl]
      exact lhdE_oq_v (hrelv h0)
    exact ArgChW.nn (by rw [hCL c hc hcq, hM']) hM' hrel hn
  | @lo c b pre hM' ht hhi hlo' hlo =>
    intro hc hcq
    exact ArgChW.lo (by rw [hCL c hc hcq, hM']) hM' ht hhi hlo' hlo
  | @hi c b pre hM' ht hh' hh _ ih =>
    intro hc hcq
    obtain ⟨hbx, hbq⟩ := hnext c b pre hcq hM'
    exact ArgChW.hi (by rw [hCL c hc hcq, hM']) hM' ht hh' hh (ih hbx hbq)

end

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of frames, with the counted children of `M` only, exists
at `r`, and the argument `Y` of `r` in `M` is high. -/
def C1ArgChM (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChM (M.take (r + L)) M τ ρ r ∧
      (∀ g ∈ summands (argT M ρ r), ¬ g < psi (succ (ρ.v r)) z z)

/-- **`C1ArgChW` from `C1ArgChM`.** -/
theorem c1ArgChW_of_M {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgChM M ρ) :
    C1ArgChW M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  obtain ⟨hch, hhi⟩ := h r L hlen hr q hq hqr hncl hun τ hτ
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG' := good3_take_anyV3U (coreW C.S C.I) (C.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG'
  exact ⟨argChW_of_M C.std C.ne (coreW C.S C.I) hlen hr hq hqr hncl hun hτ hG' hch hrx (Ne.symm hqr), hhi⟩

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
    (hChM : T2AtV3 (fun M ρ => ACpF.C1ArgChM M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChM hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChM`** (2026-12-11): `res77` with `C1ArgChW` from `C1ArgChM` (`c1ArgChW_of_M`). -/
theorem translation_order_res78
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res77 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChW_of_M C (hChM M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res88
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res87 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChW_of_M C (hChM M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.cl_take_C
#print axioms Ytosk.ACpF.argChW_of_M
#print axioms Ytosk.V3Main.SeedPF.translation_order_res78
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res88
