import Inverse.VaultReturnBranchPair

/-! # Identify the actual target and both of its truncated evaluations -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B R P : List T} {w V U : T} {D : List Nat}

theorem aligned_last (hs : standard M) (hv : Prior M) (f : HeartMatch M x i r u)
    (xl : x+u ≤ b) (bl : b ≤ M.length) (il : i+u ≤ M.length) (hu : 0 < u)
    (rows : ∀ t, 0 < t → t ≤ u → kids (M.take (i+t)) i =
      (kids (M.take (x+t)) x).map (sh V U))
    (he : CL (M.take (i+u)) i = D ++ [c])
    (total : kids (M.take b) x = P ++ w::R) (len : D.length = P.length) :
    ∃ m A, 0 < m ∧ m < u ∧ c = i+m ∧
      CL (M.take (x+u)) x = A ++ [x+m] ∧ A.length = P.length ∧
      w = (valuation (M.take b)).o (x+m) ∧
      (valuation (M.take (i+u))).o c = sh V U ((valuation (M.take (x+u))).o (x+m)) := by
  have sizes (t) (pos : 0 < t) (le : t ≤ u) :
      (CL (M.take (i+t)) i).length = (CL (M.take (x+t)) x).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length (rows t pos le)
  have len' := sizes u hu le_rfl
  rw [he,List.length_append,List.length_singleton] at len'
  rcases nil_or_snoc (CL (M.take (x+u)) x) with e|⟨A,d,e⟩
  · simp [e] at len'
  obtain ⟨m,pos,lt,rfl,eq⟩ := f.last_slot hs hv (xl.trans bl) il sizes e he
  rw [e,List.length_append,List.length_singleton] at len'
  have al : A.length = P.length := by omega
  obtain ⟨S,eq'⟩ := short_cl hs hv xl bl x
  rw [Divergence.kids,eq',e,List.append_assoc,List.singleton_append,List.map_append,List.map_cons] at total
  have same := rows u hu le_rfl
  rw [Divergence.kids,Divergence.kids,he,e,List.map_append,List.map_singleton,
    List.map_append,List.map_singleton,List.map_append,List.map_singleton] at same
  exact ⟨m,A,pos,lt,eq,e,al,(prefix_slot total (by simp [al])).2.symm,
    by simpa using congrArg List.getLast? same⟩

theorem branch_shift_exit (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v d)
    (notOm : (valuation M).o d ≠ Om ((valuation M).v d))
    (move : sh ((valuation M).v i) U ((valuation M).o d) ≠ (valuation M).o d) :
    ∃ c, BranchExit M i d c ∧
      shf ((valuation M).v i) U ((valuation M).v c) ≠ (valuation M).v c := by
  have dl := (mem_children hd).2
  obtain ⟨mid,top⟩ := br.high _ hd (by omega)
  apply br.exit hs hg end' hz hd u lt _ move
  apply fixed_index hs hv hg hz hd (by omega) top _ u lt abs lo
  intro e
  have nil : CL M d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have cnt : Counted M d l := of_decide_eq_true (List.mem_filter.mp hl).2
    exact cnt.1 (bump_of_topped hs (cl_mem_children hl) e)
  apply notOm
  rw [o_cl_eq (consistent hs.1 hs.2) hg dl,nil];rfl


#print axioms aligned_last
#print axioms branch_shift_exit
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
