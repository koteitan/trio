import Inverse.VaultSeedLaneStep

/-! # A constant-height descent of unbounded length -/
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

theorem Fork.lane {G : T} (H : Fork M P p r q)
    (hg : Good3 M (valuation M)) (gp : Good3 P (valuation P)) (ht : Matching)
    (hR : Ready M (valuation M) rk r)
    (hq : q ∈ children M r) (hu : upg M (q-1) = some q)
    (hmq : (valuation M).v q = target ((valuation M).v r) G)
    (hnq : (valuation P).v q = level ((valuation M).v r) G)
    (hvs : (valuation M).v r < level ((valuation M).v r) G)
    (hb : level ((valuation M).v r) G < target ((valuation M).v r) G)
    (hv : (valuation M).v r < (valuation M).v d)
    (hd : (valuation P).v d = (valuation M).v d)
    (ha : ¬ Ascent M r q d) (hn : CL M d ≠ [])
    (hf : Lane M r q d i) (hl : rk true i < rk true r) (hi : CL M i ≠ []) :
    (valuation P).v i = (valuation M).v d ∧
    EndAt ((valuation M).v r) G ((valuation M).v d) (input M i) (input P i) := by
  have X := (sInvXJ_std H.left.std.1 H.left.std.2).1
  obtain ⟨hr,h₂,h₁⟩ := Extension.Walk.root X.toSInv hq hu
  have hguard : Guard M r q := ⟨anc0_of_child hq,
    le1_par1_up ⟨hR.size,hR.size,.refl⟩ h₁ (mem_children hq).2⟩
  induction i using WellFounded.induction (measure (rk true)).wf with
  | h i ih =>
    obtain ⟨j,C,hc,hj,hji⟩ := hf.descend hR X hr hq hguard hl ha hi
    have hil := (mem_children (cl_mem_children hf.mem)).1.trans_le hf.branch.under.le
    have hc' := (H.list hf.next hil.ne').trans hc
    obtain ⟨hv',he⟩ := H.same hc hc' hj.next
    have hm := hf.sub H.left.std hg hr hi
    refine ⟨hv'.trans hm,?_⟩
    change EndAt _ _ _ (acc M i (CL M i)) (acc P i (CL P i))
    rw [hc,hc']
    by_cases hnil : CL M j = []
    · have hem : j ∈ CL M i := by simp [hc]
      have hdj := hf.branch.under.le.trans_lt (mem_children (cl_mem_children hem)).1
      obtain ⟨hU,hmj,hjump⟩ := hj.jump H.left.std hR hq hu hnil hdj hn
      obtain ⟨ha,hl,ha',hl',htip⟩ := H.tip hg gp ht (cl_mem_children hf.mem)
        hdj hmj hU hj.next hmq hnq hvs hb hjump
      rw [hd] at hl'
      unfold acc
      rw [append_leaf H.left.std hg ha hc,append_leaf H.right.std gp ha' hc',hv']
      have hh : t2B ((valuation M).v i) (valuation P) C =
          t2B ((valuation M).v i) (valuation M) C := by unfold t2B;rw [he]
      rw [hh]
      exact ⟨⟨_,_,_,_,_,rfl,rfl,hl,hl'⟩,prepend htip⟩
    obtain ⟨hp',hh⟩ := ih j hji hj (hji.trans hl) hnil
    exact H.stage hg gp hc hc' hj.next hv hm.le (hj.sub H.left.std hg hr hnil) hp' hh

#print axioms Fork.lane

end Indirect
end Ytosk.Inverse.ThirdRow

