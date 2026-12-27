import Inverse.VaultSeedBranches

/-! # Descendants of a branch remain before q and all strict ancestors are visible -/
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


theorem Context.before (ha : Anc0 M d i) : i < q := by
  by_contra! hn
  have hh := anc_between ha q H.front.before.le hn
  exact (mem_children (cl_mem_children H.front.mem)).1.not_ge
    (anc0_par hh H.front.before.ne H.rootL).le

theorem Context.visible (ha : Extension.Walk.Branch M r d i) :
    (valuation M).v r < (valuation M).v i := by
  have hn := ((mem_children (cl_mem_children H.front.mem)).1.trans_le ha.under.le).ne'
  have hl := ha.guard.2
  clear ha
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain ⟨m,hm,hg⟩ := le1_par1_down hl hn
    have hv := v_par1_lt H.ready.cons H.leftGood H.ready.rank _ i m le_rfl hl.2.1
      (by have := par1_entry_lt hm;omega) hm
    by_cases he : m = r
    · rwa [he] at hv
    exact (ih m (par_lt _ _ _ _ hm) he hg).trans hv

theorem Context.sight (ha : Extension.Walk.Branch M r d i) : TVis M (valuation M) r q i := by
  have hd := cl_mem_children H.front.mem
  refine ⟨(mem_children hd).1.trans_le ha.under.le,H.before ha.under,?_⟩
  intro m hm hmi _
  apply H.visible (ha.above hd _ hmi)
  rcases anc0_total hmi ha.under with h|h
  · by_cases he : m = d
    · subst m;exact .refl _
    exact (hm.not_ge (anc0_par h he (mem_children_iff.mp hd).2).le).elim
  exact h

theorem Context.basis : Basis ((valuation M).v r) G :=
  ⟨H.leftGood.ot_v r H.ready.size,H.ot,H.small,H.limit⟩

#print axioms Context.sight

end Indirect
end Ytosk.Inverse.ThirdRow

