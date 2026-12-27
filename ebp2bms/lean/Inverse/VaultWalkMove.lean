import Inverse.VaultWalkSub

/-! # The step at an old counted child is monotone in its output -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h


omit h in
theorem same {A C : List Nat} (he : CL M d = A ++ j::C) (hj : j ∈ CL (M.take p) d) :
    (valuation (M.take p)).v d = (valuation M).v d ∧ A.map (valuation (M.take p)).o = A.map (valuation M).o ∧ ∃ R, CL (M.take p) d = A ++ j::R := by
  have I := H.inv
  obtain ⟨hdj,hjl⟩ := mem_children (cl_mem_children hj)
  rw [lenT H.len] at hjl
  have hd := hdj.trans hjl
  have hv : (valuation M).v d = (valuation (M.take p)).v d := by
    apply (H.agree hd).2
    intro hh
    exact ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hh).1 rfl hd).2.1 j
      (cl_mem_children hj) (of_decide_eq_true (List.mem_filter.mp hj).2)
  obtain ⟨K,R,hk⟩ := List.mem_iff_append.mp hj
  obtain ⟨D,hD⟩ := cl_prefix H.len I.r0p I.z2 I.sibDec I.z1c I.uat hd
  rw [hk,List.append_assoc,List.cons_append] at hD
  have hh := (before he).symm.trans (before hD)
  subst K
  refine ⟨hv.symm,?_,R,hk⟩
  apply List.map_congr_left
  intro e he'
  have hej := (sib_order (cl_sorted _ _) he).1 e he'
  have ht : e ∈ CL (M.take p) d := by simp [hk,he']
  exact ((H.agree (hej.trans hjl)).1 (H.unchanged ht hj hej)).symm

omit h in
theorem bare (hj : j < p) (ht : (valuation (M.take p)).o j = psi s y z) (hm : (valuation M).o j = psi t w z) :
    y = z ∨ s = t := by
  have I := H.inv
  have hs := Sibling.take (i:=p) H.std
  have hc := consistent hs.1 hs.2
  have hjt : j < (M.take p).length := by rwa [lenT H.len]
  by_cases hh : ChgX M p false j
  · have hh' := ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hh).1 rfl hj).2.1
    rw [(hc _ hjt).1,WfQrL10.oRhs_sub (fun c he => not_counted_iff (hh' c he)),
      sf,sf,sp,add_z_right] at ht
    exact .inl (psi.inj ht).2.1.symm
  obtain ⟨a,ha⟩ := o_psi_sub hc hjt
  obtain ⟨b,hb⟩ := o_psi_sub (consistent H.std.1 H.std.2) (by have := H.len;omega : j < M.length)
  rw [(H.agree hj).2 hh] at hb
  exact .inr ((psi.inj (ht.symm.trans ha)).1.trans (psi.inj (hb.symm.trans hm)).1)

omit h in
theorem move {A C : List Nat} (he : CL M d = A ++ j::C) (hj : j ∈ CL (M.take p) d)
    (hm : isOT ((valuation M).o j) = true) (ho : (valuation (M.take p)).o j ≤ (valuation M).o j)
    (ht' : (valuation (M.take p)).o j = psi s y z) (hm' : (valuation M).o j = psi t w z) :
    step ((valuation (M.take p)).v d) (t2B ((valuation (M.take p)).v d) (valuation (M.take p)) A) s y z ≤
      step ((valuation M).v d) (t2B ((valuation M).v d) (valuation M) A) t w z := by
  obtain ⟨hv,hh,_⟩ := same H he hj
  have hl := (mem_children (cl_mem_children hj)).2
  have ht := H.pre.ot_o j hl
  rw [ht'] at ht ho
  rw [hm'] at hm ho
  rw [t2B,t2B,hv,hh]
  exact step_mono_mix ht hm ho (bare H (by rwa [lenT H.len] at hl) ht' hm')

#print axioms move
end Walk
end Ytosk.Inverse.Extension
