import Inverse.VaultSeedFirst

/-! # The list on deletion is a prefix of the list before q -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne


omit h hp hne in
theorem cut_list (hc : Cut N p) (hi : i < p) : CL (N.take (p+1)) i = CL N i := by
  unfold CL
  rw [← hc.kids hi]
  apply List.filter_congr
  intro j hj
  exact decide_eq_decide.mpr (counted_of_cnt (fun _ => hc.cnt_eq hi hj))

theorem short (hnc : ¬ Counted M r q) :
    CL M r = prior M r q ∧ (lower M).take (r+L) = expand M 1 ∧
    CL (lower M) r = prior M r q ++ [q] ∧
    ∃ R, prior M r q = CL (expand M 1) r ++ R := by
  have hi := par_lt _ _ _ _ h.par
  have hcl : CL M r = prior M r q := by
    symm
    apply List.filter_eq_self.mpr
    intro i hh
    apply decide_eq_true
    apply lt_of_le_of_ne (Gate.last_child h hp hne i (cl_mem_children hh))
    rintro rfl
    exact hnc (of_decide_eq_true (List.mem_filter.mp hh).2)
  have hT : (lower M).take (r+L) = expand M 1 := by
    rw [← h.first (le_refl 2),List.take_take,Nat.min_eq_left (by omega)]
    obtain ⟨Q,hQ⟩ := expansion_prefix M (show 1 ≤ 2 by omega)
    rw [hQ,← show (expand M 1).length = r+L by rw [h.length,one_mul],List.take_left]
  refine ⟨hcl,hT,?_,?_⟩
  · rw [← h.first (le_refl 2),cut_list (h.cut (le_refl 2)) hi]
    exact (layout h hp hne (le_refl 2)).1
  rw [← hcl,h.one_step]
  have I := h.inv
  exact cl_prefix h.len I.r0p I.z2 I.sibDec I.z1c I.uat hi

#print axioms short

end Indirect
end Ytosk.Inverse.ThirdRow

