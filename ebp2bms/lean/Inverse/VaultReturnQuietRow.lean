import Inverse.VaultReturnMatchedRow

/-! # Exact child lists and stable indices in a subtree ending before the gap -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure PastNode (M : Mat) (x u m l : Nat) : Prop where
  path : Anc0 M (x+m) (x+l)
  old : l < u
  off : ¬ Anc0 M (x+l) (x+u)
  nb : TNB (M.take (x+u)) (x+l)

theorem PastNode.rows (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (z : PastNode M x u m l) :
    CL (M.take b) (x+l) = CL (M.take (x+u)) (x+l) ∧
    CL M (a+l) = CL (M.take (a+u)) (a+l) := by
  have := z.old
  have := f.len
  have := f.size
  constructor
  · have take : (M.take b).take (x+u) = M.take (x+u) := by rw [List.take_take,min_eq_left f.len.le]
    rw [← take]
    exact of_not_not (fun ne => z.off (anc0_of_take (growing_list (Sibling.take hs)
      (prior_part hv _) (by omega) (by rw [List.length_take];omega) ne)))
  exact of_not_not (fun ne => z.off (high_ancestor f.gap z.old (growing_list hs hv (by omega) f.gap.size ne)))

theorem BranchBounds.equal_index (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (path : Anc0 M (x+m) (x+l)) (old : l < u) (nb : TNB (M.take (x+u)) (x+l))
    (nonempty : CL (M.take (x+u)) (x+l) ≠ []) :
    (valuation (M.take b)).v (x+l) = (valuation M).v (a+l) := by
  have := path.le
  have := (mem_children f.left).1
  have := f.before
  have := f.len
  have := f.size
  have pair := (bound (x+l) path (by omega) nb).2
  rw [show x+l+(a-x) = a+l by omega] at pair
  have peer := f.link.cl _ (by omega : x < x+l) (by rw [List.length_take];omega)
  rw [show x+l+(a-x) = a+l by omega] at peer
  have same := index_fixed (Sibling.take (i:=b) hs) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rwa [List.take_take,min_eq_left f.len.le] : CL _ (x+l) ≠ [])
  rw [List.take_take,min_eq_left f.len.le] at same
  rw [index_fixed hs hv f.gap.size.le (by rw [peer];simp [nonempty] : CL _ (a+l) ≠ [])]
  exact (same.trans_le pair.le).antisymm pair.upper

variable {A : List Nat}

theorem MatchedRow.child (row : MatchedRow M x b a u l q A D F)
    (path : Anc0 M (x+m) (x+l)) :
    Anc0 M (x+m) (x+q) ∧ q < u ∧ TNB (M.take (x+u)) (x+q) := by
  have mem : x+q ∈ CL (M.take (x+u)) (x+l) := by simp [row.old]
  have child := cl_mem_children mem
  have hc := child
  rw [children_take,List.mem_filter] at hc
  have : x+q < x+u := of_decide_eq_true hc.2
  refine ⟨path.trans (anc0_of_child hc.1),by omega,?_⟩
  intro j hp
  rw [(mem_children_iff.mp child).2] at hp
  cases hp
  exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp mem).2).1

theorem PastNode.next (z : PastNode M x u m l) (row : MatchedRow M x b a u l q A D F) :
    PastNode M x u m q := by
  obtain ⟨path,old,nb⟩ := row.child z.path
  have mem : x+q ∈ CL (M.take (x+u)) (x+l) := by simp [row.old]
  exact ⟨path,old,fun ha => z.off ((anc0_of_take (anc0_of_child (cl_mem_children mem))).trans ha),nb⟩


#print axioms PastNode.rows
#print axioms BranchBounds.equal_index
#print axioms PastNode.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
