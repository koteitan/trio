import Inverse.VaultSeedPrepend

/-! # Only the final counted child can change before q -/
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



open Extension.Walk
omit hne in
theorem kept (hd : d ∈ CL M r) (hl : d < q) : d ∈ CL (M.take (r+L)) r := by
  have hq := par_lt _ _ _ _ hp
  have hm := cl_mem_children hd
  have hi := (mem_children hm).1
  have hc : Counted M r d := of_decide_eq_true (List.mem_filter.mp hd).2
  have ht : Counted (M.take (r+L)) r d := by
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hq.le
    have hh : par M 0 (q+m) = some q := by rwa [← he]
    rw [he]
    exact counted_take_of (by rw [← he];exact h.len) (by omega) hh (by omega) hl.ne hc (by omega)
  exact List.mem_filter.mpr ⟨by rw [children_take];simp [hm,show d < r+L by omega],decide_eq_true ht⟩

theorem shared {A : List Nat} (hnc : ¬ Counted M r q)
    (gt : Good3 (expand M 1) (valuation (expand M 1)))
    (he : CL M r = A ++ [d]) :
    A.map (valuation M).o = A.map (valuation (expand M 2)).o := by
  obtain ⟨hcl,hT,hP,_⟩ := short h hp hne hnc
  have D : Extension.Data (lower M) (r+L) := by
    refine ⟨Sibling.take (h.standard_step 2),?_,by rwa [hT]⟩
    rw [lower,List.length_take,← h.len]
    have := (h.cut (le_refl 2)).size
    omega
  have D' : Extension.Data M (r+L) := ⟨h.std,h.len,by rwa [← h.one_step]⟩
  have hd : d ∈ CL M r := by simp [he]
  have hdq := of_decide_eq_true (List.mem_filter.mp (show d ∈ prior M r q by rwa [← hcl])).2
  have hm := kept h hp hd hdq
  have hl := (same D' he hm).2.1
  rw [← hcl,he,List.append_assoc,List.singleton_append] at hP
  rw [h.one_step] at hT
  have hu := (same D hP (by rwa [hT])).2.1
  rw [hT] at hu
  rw [← hl,hu]
  apply List.map_congr_left
  intro e hm
  exact (earlier h hp hne (le_refl 2) (by rw [← hcl,he];exact List.mem_append_left _ hm)).symm

#print axioms shared

end Indirect
end Ytosk.Inverse.ThirdRow

