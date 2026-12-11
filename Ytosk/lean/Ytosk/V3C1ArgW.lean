/-
**The chain of frames with fewer fields** (2026-12-11).

`ArgCh` (`V3C1ArgCh.lean`) asks at each frame `(c, b)` of the chain, `CL(c) = pre ++ [b]` in `T = M.take x` and in `M`,
for the same `v(c)`, the same values on `pre`, the step of `b` in both (`nn`: no rewrite in either; `lo`, `hi`: a
rewrite in both with the same `v(b)`), and in `nn`, `lo`, `o_T(b) ⊴ o_M(b)`.  Most of it is proved here from the drop:
* `v(c)` and the values on `pre` agree (`frame_take`);
* a rewrite in `T` is a rewrite in `M` with the same subscript (`frame_take_rw2`), so in `nn` only the step in `M`
  is asked, and in `lo`, `hi` only the step in `T`, and `v_T(b) = v_M(b)` follows;
* when the argument of `o_T(b)` is not `0` (in `lo` and `hi` because the step in `T` rewrites), the drop relation
  `PO` of `b` gives `o_T(b) ⊴ o_M(b)` (its weak alternative has the argument `0`); so `nn` asks `⊴` only when that
  argument is `0`.
`ArgChW` is what is left; `argCh_of_W` gives `ArgCh`, and `C1ArgChW` the top theorems `res77`, `res87`.
-/
import Ytosk.V3C1ArgCh
import Ytosk.WfDrL4

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The chain of frames from `c`, with fewer fields** (`N = M.take x` with `τ`, `M` with `ρ`). -/
inductive ArgChW (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL N c = [] → CL M c = [] → ArgChW N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL N c = pre ++ [b] → CL M c = pre ++ [b] →
      (argT N τ b = z → LhdE (τ.o b) (ρ.o b)) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) → ArgChW N M τ ρ c
  | lo {c b : Nat} {pre : List Nat} : CL N c = pre ++ [b] → CL M c = pre ++ [b] →
      ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT N τ b) →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).1 = (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).1 →
      (split (argT N τ b) (psi (succ (ρ.v b)) z z)).2 ≠ z →
      (split (argT M ρ b) (psi (succ (ρ.v b)) z z)).2 ≠ z → ArgChW N M τ ρ c
  | hi {c b : Nat} {pre : List Nat} : CL N c = pre ++ [b] → CL M c = pre ++ [b] →
      ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT N τ b) →
      (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
      (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
      ArgChW N M τ ρ b → ArgChW N M τ ρ c

theorem po_pv2_of_eq {M : Mat} {ρ τ ρ' : Valn} {i : Nat} (ho : τ.o i = ρ'.o i) (hv : τ.v i = ρ'.v i)
    (h : PO ρ ρ' i ∧ PV2 M ρ ρ' i) : PO ρ τ i ∧ PV2 M ρ τ i := by
  unfold PO PV2 at *; rw [ho, hv]; exact h

section
variable {M : Mat} {x : Nat} (hx : x + 1 = M.length)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  {ρ τ : Valn} {rk : Bool → Nat → Nat}
  (hC : Cons M ρ) (hG : Good3 M ρ) (hC' : Cons (M.take x) τ) (hG' : Good3 (M.take x) τ)
  (hRk' : Rk (M.take x) rk)
  (hdrop : ∀ i, i < x → PO ρ τ i ∧ PV2 M ρ τ i)
include hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop

/-- One frame: `v(c)`, the values on `pre`, and the step of `b` in `M` from the step in `T`. -/
theorem argW_frame {c b : Nat} {pre : List Nat} (hN : CL (M.take x) c = pre ++ [b]) (hM : CL M c = pre ++ [b]) :
    τ.v c = ρ.v c ∧ (∀ d ∈ pre, τ.o d = ρ.o d) ∧ b < x ∧
      (ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT (M.take x) τ b) →
        τ.v b = ρ.v b ∧ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b)) := by
  have hbT : b ∈ CL (M.take x) c := by rw [hN]; simp
  have hbx : b < x := by have := (mem_children (cl_mem_children hbT)).2; rw [lenT hx] at this; exact this
  have hcb : c < b := (mem_children (cl_mem_children hbT)).1
  have hbM : b < M.length := by omega
  obtain ⟨hv, hL, _⟩ := frame_take hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' (show c < x by omega)
    (show CL (M.take x) c = pre ++ b :: [] from hN)
  refine ⟨hv, List.map_inj_left.mp hL, hbx, fun ht => ?_⟩
  have hbN : b < (M.take x).length := by rw [lenT hx]; exact hbx
  have hoT : τ.o b = psi (τ.v b) (argT (M.take x) τ b) z := o_cl_eq hC' hG' hbN
  obtain ⟨_, _, _, y, hyM, _, htM⟩ := frame_take_rw2 hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hRk' hdrop
    (show CL (M.take x) c = pre ++ b :: [] from hN) hoT ht
  have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq hC hG hbM
  rw [hoM] at hyM
  injection hyM with h1 h2
  subst h2
  refine ⟨h1.symm, ?_⟩
  rw [h1]; exact htM

/-- When the argument of `o_T(b)` is not `0`, the drop relation of `b` is `⊴` (its weak alternative has the
argument `0`). -/
theorem argW_lhd0 {b : Nat} (hbx : b < x) (hne : argT (M.take x) τ b ≠ z) : LhdE (τ.o b) (ρ.o b) := by
  rcases (hdrop b hbx).1.1 with h | ⟨⟨w', w, X, h1, _, _⟩, _⟩
  · exact h
  · exfalso
    have hbN : b < (M.take x).length := by rw [lenT hx]; exact hbx
    have hoT : τ.o b = psi (τ.v b) (argT (M.take x) τ b) z := o_cl_eq hC' hG' hbN
    rw [hoT] at h1
    injection h1 with _ h2
    exact hne h2

/-- In a frame whose step rewrites in `T`, the drop relation of `b` is `⊴`. -/
theorem argW_lhd {c b : Nat} {pre : List Nat} (hbx : b < x)
    (ht : ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT (M.take x) τ b)) :
    LhdE (τ.o b) (ρ.o b) := by
  refine argW_lhd0 hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop hbx ?_
  intro h0
  have h := ht.1
  rw [h0, lt_z_false] at h
  exact Bool.false_ne_true h

/-- **`ArgCh` from `ArgChW`.** -/
theorem argCh_of_W : ∀ {c : Nat}, ArgChW (M.take x) M τ ρ c → ArgCh (M.take x) M τ ρ c := by
  intro c h
  induction h with
  | nil hN hM => exact ArgCh.nil hN hM
  | @nn c b pre hN hM hrel0 hn =>
    obtain ⟨hv, hpre, hbx, htr⟩ := argW_frame hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop hN hM
    have hrel : LhdE (τ.o b) (ρ.o b) := by
      by_cases h0 : argT (M.take x) τ b = z
      · exact hrel0 h0
      · exact argW_lhd0 hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop hbx h0
    refine ArgCh.nn hN hM hv hpre hrel ?_ hn
    intro ht'
    have hmap : pre.map τ.o = pre.map ρ.o := List.map_inj_left.mpr hpre
    have ht : ChTrig (τ.v c) (spArg (τ.v c) z (sumN (pre.map τ.o))) (τ.v b) (argT (M.take x) τ b) := by
      rw [hv, hmap]; exact ht'
    obtain ⟨_, htM⟩ := htr ht
    exact hn htM
  | @lo c b pre hN hM ht hhi hlo' hlo =>
    obtain ⟨hv, hpre, hbx, htr⟩ := argW_frame hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop hN hM
    obtain ⟨hvb, htM⟩ := htr ht
    have hrel := argW_lhd hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop hbx ht
    have hmap : pre.map τ.o = pre.map ρ.o := List.map_inj_left.mpr hpre
    have ht' : ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT (M.take x) τ b) := by
      rw [← hv, ← hmap, ← hvb]; exact ht
    exact ArgCh.lo hN hM hv hpre hrel hvb ht' htM hhi hlo' hlo
  | @hi c b pre hN hM ht hh' hh _ ih =>
    obtain ⟨hv, hpre, _, htr⟩ := argW_frame hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC' hG' hRk' hdrop hN hM
    obtain ⟨hvb, htM⟩ := htr ht
    have hmap : pre.map τ.o = pre.map ρ.o := List.map_inj_left.mpr hpre
    have ht' : ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT (M.take x) τ b) := by
      rw [← hv, ← hmap, ← hvb]; exact ht
    exact ArgCh.hi hN hM hv hpre hvb ht' htM hh' hh ih

end

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain of frames with fewer fields exists at `r`, and the
argument `Y` of `r` in `M` is high. -/
def C1ArgChW (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChW (M.take (r + L)) M τ ρ r ∧
      (∀ g ∈ summands (argT M ρ r), ¬ g < psi (succ (ρ.v r)) z z)

/-- **`C1ArgCh` from `C1ArgChW`.** -/
theorem c1ArgCh_of_W {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgChW M ρ) :
    C1ArgCh M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  obtain ⟨hch, hhi⟩ := h r L hlen hr q hq hqr hncl hun τ hτ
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
  exact ⟨argCh_of_W hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hG' hR1 hdrop hch, hhi⟩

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
    (hChW : T2AtV3 (fun M ρ => ACpF.C1ArgChW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChW hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChW`** (2026-12-11): `res76` with `C1ArgCh` from `C1ArgChW` (`c1ArgCh_of_W`). -/
theorem translation_order_res77
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res76 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgCh_of_W C (hChW M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res87
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res86 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgCh_of_W C (hChW M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.argCh_of_W
#print axioms Ytosk.ACpF.c1ArgCh_of_W
#print axioms Ytosk.V3Main.SeedPF.translation_order_res77
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res87
