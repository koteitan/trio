import Inverse.VaultReturnExitPair

/-! # The last column of the matched subtree is a lower call -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem prefix_rk (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (hl : u ≤ M.length) : Rk (M.take u) rk := by
  apply rk_take hl hr
  intro i c _ ch cnt
  obtain ⟨R,eq⟩ := cl_extend hs hv hl i
  have mem : c ∈ CL M i := by
    rw [eq]
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨ch,decide_eq_true cnt⟩)
  exact of_decide_eq_true (List.mem_filter.mp mem).2

theorem path_rank {f g : ColCall} (hr : Rk M rk) (hp : ColPath M f g) :
    rk g.1 g.2 ≤ rk f.1 f.2 := by
  induction hp with
  | refl => exact le_rfl
  | tail _ e ih => exact (decreases hr e).le.trans ih

theorem BranchExit.calls (hs : standard M) (f : BranchExit M i d c) :
    ColPath M (true,d) (false,c) := by
  have end' : EndAt M d c := by
    refine ⟨f.path.le,fun _ h h' => anc_between f.path _ h h',?_⟩
    rcases f.out with e|⟨ch,_⟩
    · exact not_anc_out e.ge (f.path.le.trans_lt f.size)
    exact not_anc_sib f.child ch (by have := f.path.le;omega)
  rcases colReach_of_endAt (sInvXJ_std hs.1 hs.2).1 end' f.size with h|⟨p,_,_,e,_⟩
  · exact h
  have := e2_of_col e
  have := f.bot
  omega

theorem ExitPair.rank (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (f : ExitPair M x b i a u m q r) (hl : i+u ≤ M.length)
    (cnt : i+m ∈ CL M i) : rk false (i+q) < rk true i := by
  have ch := cl_mem_children cnt
  have hi := (mem_children ch).1.trans (mem_children ch).2
  have hc : Counted M i (i+m) := of_decide_eq_true (List.mem_filter.mp cnt).2
  exact (path_rank (prefix_rk hs hv hr hl) (f.right.calls (Sibling.take hs))).trans_lt
    ((hr _ hi).2.1 _ ch hc.1 hc.2)



theorem exit_next (hs : standard M) (hc : c ∈ children M i)
    (mid : entry M 1 c = entry M 1 i+1) (top : entry M 2 c = 1) (hz : entry M 2 i = 0)
    (path : Anc0 M c d) (par : Ytosk.par M 1 d = some i) (bot : entry M 2 d = 0)
    (hk : k ∈ children M i) (le : c < k) (high : entry M 1 i < entry M 1 k)
    (last : entry M 2 k = 1) :
    upg M d = some c ∨ d+1 ∈ children M i ∧ d+1 ≤ k ∧ upg M d = some (d+1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have dk : d < k := by
    by_contra! h
    exact not_anc_sib hc hk le.ne (anc_between path k le.le h)
  have := (mem_children hk).2
  have := (mem_children hc).1
  have ne : c ≠ d := by rintro rfl;omega
  have := path.le
  have := (par1_facts par).2.2.2 c (anc0_of_child hc) path (mem_children hc).1.ne' ne
  have := par1_entry_lt par
  have form : col M c = (entry M 0 i+1,entry M 1 d,entry M 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hc).2,top,hz,show entry M 1 c = entry M 1 d by omega]
  by_cases deep : entry M 0 i+1 < entry M 0 (d+1)
  · exact .inl (upg_of_anc_target (by omega) (by omega) bot par
      (par1_of_child (mem_children_iff.mp hc).2 (by omega)) form path ne deep)
  obtain ⟨j,hj,a⟩ := child_toward (anc_between (anc0_of_child hk) (d+1) (by omega) dk)
    (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hj).2
  obtain rfl : j = d+1 := by by_contra n;have := anc0_e0_lt a n;omega
  have same := t_child_col X (mem_children_iff.mp hk).2 (mem_children hk).2 last high hj dk
  have := (show entry M 1 (d+1) = entry M 1 k from e1_of_col same)
  have := X.r1s _ _ (mem_children_iff.mp hk).2
  have hp := par1_of_child (mem_children_iff.mp hj).2 (by omega)
  have eq : col M (d+1) = (entry M 0 i+1,entry M 1 d,entry M 2 i+1) := by
    rw [same,col_eq_entries,X.r0p _ _ (mem_children_iff.mp hk).2,last,hz,
      show entry M 1 k = entry M 1 d by omega]
  refine .inr ⟨hj,dk,?_⟩
  unfold upg
  rw [if_neg (by omega),par]
  exact if_pos ⟨hp,eq⟩

#print axioms exit_next
#print axioms ExitPair.rank
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
