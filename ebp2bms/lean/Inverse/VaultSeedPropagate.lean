import Inverse.VaultSeedSetup

/-! # Passing the comparison through a counted edge, including changes of height -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {G : T} (H : Context M P p r q d G rk)
include H


def Resolved (M P : Mat) (r d i : Nat) (G : T) :=
  Tail ((valuation M).v r) G ((valuation M).v d) (input M i) (input P i)

theorem Context.rise : (valuation M).v r < (valuation M).v d :=
  H.small.trans (H.high _ (cl_mem_children H.front.mem) H.front.before)

theorem Context.index (hi : Line M r q d i) (hl : rk true i < rk true r)
    (hn : CL M i ≠ []) :
    (valuation M).v d ≤ (valuation M).v i ∧ (valuation P).v i = (valuation M).v i := by
  obtain ⟨j,C,hc,hj,_⟩ := H.down hi hl hn
  have hc' := (H.list hi.seen.1.2.1 hi.seen.1.1.ne').trans hc
  have hm : j ∈ CL M i := by simp [hc]
  obtain ⟨X,J⟩ := sInvXJ_std H.left.std.1 H.left.std.2
  refine ⟨?_,(H.same hc hc' hj.seen.1.2.1).1⟩
  exact hi.branch.floor X (cl_mem_children H.front.mem) H.front.lane.rise H.ready J
    ((H.ready.rank i hi.branch.guard.2.2.1).1.trans hl) ⟨_,cl_mem_children hm⟩

theorem Context.propagate {A K : List Nat} (ha : CL M i = A ++ [j])
    (ha' : CL P i = A ++ j::K) (hj : Line M r q d j) (hl : rk true j < rk true r)
    (hn : CL M j ≠ []) (he : Resolved M P r d j G)
    (hb : isOT (acc M i A) = true)
    (hf : sh ((valuation M).v r) (level ((valuation M).v r) G) (acc M i A) = acc M i A)
    (hu : sh ((valuation M).v r) (level ((valuation M).v r) G) (input M i) = input M i) :
    Tail ((valuation M).v r) G ((valuation M).v d) (input M i) (acc P i (A ++ [j])) := by
  obtain ⟨hle,heq⟩ := H.index hj hl hn
  obtain ⟨hv',he'⟩ := H.same ha ha' hj.seen.1.2.1
  have hh : acc P i A = acc M i A := by unfold acc t2B;rw [hv',he']
  obtain ⟨hm,hom,hlm⟩ := stage H.left.std H.leftGood ha
  obtain ⟨hp,hop,hlp⟩ := stage H.right.std H.rightGood ha'
  have hx : input M i = step ((valuation M).v i) (acc M i A) ((valuation M).v j) (input M j) z := by
    change acc M i (CL M i) = _
    rwa [ha]
  rw [hx] at hu ⊢
  rw [hp,hv',hh,heq]
  rw [heq] at hop hlp
  rw [hh] at hlp
  exact Tail.up he (H.leftGood.ot_v _ H.ready.size) H.ot H.limit hle (H.vis hj hl)
    ((H.fixed _ hj.seen).2 (H.vis hj hl)) hb hf hu hom hop hlm hlp

#print axioms Context.propagate

end Indirect
end Ytosk.Inverse.ThirdRow

