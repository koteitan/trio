import Inverse.VaultOrderSub

/-! # Outputs away from the two boundary columns -/
namespace Ytosk.Inverse.OrderProof
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

variable (good : Regular)

open ThirdRow AT0
namespace Scene
variable (H : Scene M N r L q n)
include H

include good
open Indirect

theorem fixed {A C : List Nat} (hi : i < r+L) (hr : i ≠ r) (hq : i ≠ q)
    (ha : CL M i = A ++ j::C) :
    (valuation N).v i = (valuation M).v i ∧ A.map (valuation N).o = A.map (valuation M).o := by
  have he := (H.side good hi hr hq).2.symm.trans ha
  obtain ⟨_,_,hv,ho⟩ := align good H.source.std hi (by have := H.source.len;omega) he
  rw [← H.common] at he
  obtain ⟨_,_,hv',ho'⟩ := align good H.std hi H.size.le he
  rw [H.common] at hv' ho'
  exact ⟨hv'.trans hv.symm,ho'.trans ho.symm⟩

theorem zeroOr (hi : i < r+L) (hd : q ≠ r → i ≠ q) :
    input N i = z ∨ (valuation N).v i = (valuation M).v i := by
  by_cases hr : i = r
  · right;rw [hr,H.root]
  have hq : i ≠ q := by grind
  rcases AT0.nil_or_snoc (CL M i) with he|⟨A,j,he⟩
  · left;rw [input,(H.side good hi hr hq).1,he];rfl
  exact .inr (H.fixed good hi hr hq he).1

theorem out (R : Rk M rk) (hi : i < r+L) (hr : i ≠ r) (hq : i ≠ q)
    (hv : (valuation N).v i ≤ (valuation M).v i)
    (ho : ∀ j, j < r+L → rk true j < rk true i → (q ≠ r → j ≠ q) →
      (valuation N).o j ≤ (valuation M).o j) :
    (valuation N).o i ≤ (valuation M).o i := by
  have hs := H.source.std
  have hg := good _ hs
  have gn := good _ H.std
  have hm : i < M.length := by have := H.source.len;omega
  have hn := hi.trans H.size
  have C := consistent hs.1 hs.2
  have D := consistent H.std.1 H.std.2
  have he := (H.side good hi hr hq).1
  rw [o_cl_eq D gn hn,o_cl_eq C hg hm,he]
  rcases AT0.nil_or_snoc (CL M i) with ha|⟨A,j,ha⟩
  · rw [ha];exact le_psi_sub hv
  have hj : j ∈ CL M i := by simp [ha]
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hj' := cl_mem_children hj
  obtain ⟨hl,hd⟩ := H.child hr hq hj'
  have hh := ho j hl ((R i hm).2.1 _ hj' hc.1 hc.2) hd
  rw [o_cl_eq D gn (hl.trans H.size),o_cl_eq C hg (mem_children hj').2] at hh
  obtain ⟨hv',hu⟩ := H.fixed good hi hr hq ha
  obtain ⟨hk,h₁,_⟩ := stage H.std gn (he.trans ha)
  obtain ⟨hk',h₂,_⟩ := stage hs hg ha
  have ha' : acc N i A = acc M i A := by unfold acc t2B;rw [hv',hu]
  rw [ha]
  change psi _ (acc N i _) z ≤ psi _ (acc M i _) z
  rw [hk,hk',hv',ha']
  exact psi_arg_le (step_mono_mix h₁ h₂ hh (H.zeroOr good hl hd))

#print axioms out
end Scene

end Ytosk.Inverse.OrderProof

