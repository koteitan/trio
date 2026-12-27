import Inverse.VaultSeedLeaf

/-! # Reduce the complete counted path to one high terminal index -/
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


def Need (M : Mat) (r q d j : Nat) :=
  Line M r q d j ∧ CL M j = [] ∧ entry M 1 d < entry M 1 j

theorem Context.finish (hn : CL M d ≠ []) (hj : Line M r q d j)
    (he : CL M j = []) (htip : ∀ k, Need M r q d k → TipRoute M P r k G) :
    TipRoute M P r j G := by
  by_cases hh : entry M 1 d < entry M 1 j
  · exact htip j ⟨hj,he,hh⟩
  have hd := cl_mem_children H.front.mem
  have hr := hj.branch.rise hd
  have hl : entry M 1 j = entry M 1 d := by have := H.front.one;omega
  have hf : Lane M r q d j := ⟨H.front,hj.branch,hl,hj.walk,hj.seen.1.2.1⟩
  have hdj : d < j := lt_of_le_of_ne hj.branch.under.le (by intro h;subst j;contradiction)
  obtain ⟨hu,hm,hc⟩ := hf.jump H.left.std H.ready H.qmem H.jump he hdj hn
  exact H.toFork.routeTip H.leftGood H.rightGood hm hu hf.next
    H.qm H.qp H.small H.large hc

theorem Context.resolve (hn : CL M d ≠ [])
    (htip : ∀ k, Need M r q d k → TipRoute M P r k G)
    (hi : Line M r q d i) (hl : rk true i < rk true r) (he : CL M i ≠ []) :
    Resolved M P r d i G := by
  induction i using WellFounded.induction (measure (rk true)).wf with
  | h i ih =>
    obtain ⟨j,A,ha,hj,hji⟩ := H.down hi hl he
    by_cases hnil : CL M j = []
    · exact H.at_leaf hi hl ha hj hnil (H.finish hn hj hnil htip)
    have hlj := hji.trans hl
    have ha' := (H.list hi.seen.1.2.1 hi.seen.1.1.ne').trans ha
    have hseen (k) (hk : k ∈ A) := H.kid hi hl (j:=k) (by simp [ha,hk])
    obtain ⟨hb,hf⟩ := H.fixed_sum hi.branch.guard.2.2.1 hseen (.inr ⟨hi.seen,H.vis hi hl⟩)
    have ht := H.propagate ha ha' hj hlj hnil (ih j hji hj hlj hnil) hb hf (H.fixed_input hi hl)
    change Tail _ _ _ (input M i) (acc P i (CL P i))
    rwa [ha']

theorem Context.top {A : List Nat} (ha : CL M r = A ++ [d])
    (ha' : CL P r = (A ++ [d]) ++ [q]) (hn : CL M d ≠ [])
    (htip : ∀ k, Need M r q d k → TipRoute M P r k G) :
    Route ((valuation M).v r) G (input M r) (acc P r (A ++ [d])) := by
  have hm := H.front.mem
  have hc := of_decide_eq_true (List.mem_filter.mp hm).2
  have hl := (H.ready.rank r H.ready.size).2.1 d (cl_mem_children hm) hc.1 hc.2
  have he := H.resolve hn htip H.first hl hn
  have hj (k) (hk : k ∈ A) : k ∈ CL M r := by simp [ha,hk]
  have hk (k) (hh : k ∈ A) : k < q :=
    ((sib_order (cl_sorted M r) ha).1 k hh).trans H.front.before
  obtain ⟨hb,hf⟩ := H.fixed_sum (A:=A) H.ready.size
    (fun k h => direct_seen (hj k h) (hk k h)) (.inl ⟨rfl,fun k h => H.high k
      (cl_mem_children (hj k h)) (hk k h)⟩)
  rw [List.append_assoc,List.singleton_append] at ha'
  exact (H.propagate ha ha' H.first hl hn he hb hf H.rootFixed).1

#print axioms Context.top

end Indirect
end Ytosk.Inverse.ThirdRow

