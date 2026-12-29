import Inverse.VaultReturnFirstZero

/-! # The first visible argument of an old term with unchanged index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem first_visible (hs : standard M) (hv : Prior M) (hu : u < b) (hl : b < M.length)
    (hc : c ∈ children M i) (mid : entry M 1 c = entry M 1 i+1) (bot : entry M 2 c = 1)
    (old : c < u) (path : Anc0 M c u) (nil : CL (M.take u) c = [])
    (fix : (valuation (M.take u)).v c = (valuation (M.take b)).v c) :
    FirstZero M i c u := by
  have root := (prior_v_le hs hv old (by omega : u ≤ u+1) (by omega)).antisymm
    ((prior_v_le hs hv (by omega : c < u+1) hu hl).trans_eq fix.symm)
  have change := must_grow hs hv hu hl (R:=kids (M.take b) c)
    (by simp [Divergence.kids,nil]) old path root
  rw [nil] at change
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ change
  have ch := cl_mem_children hj
  have top := empty_top (Sibling.take hs) (by rw [entry_take M 2 old,bot]) nil
  have ne : col M j ≠ bump M c := by
    have cnt : Counted _ _ _ := of_decide_eq_true (List.mem_filter.mp hj).2
    have h := cnt.1
    have := (mem_children ch).2
    rw [List.length_take] at this
    rwa [col_take M (by omega),bump_take M (by omega)] at h
  rw [children_take,List.mem_filter] at ch
  have le : j < u+1 := of_decide_eq_true ch.2
  obtain rfl : j = u := by
    by_contra h
    have bad := bump_of_topped (Sibling.take hs)
      (by rw [children_take,List.mem_filter];exact ⟨ch.1,decide_eq_true (by omega)⟩ :
        j ∈ children (M.take u) c) top
    rw [col_take M (by omega),bump_take M (by omega)] at bad
    contradiction
  exact ⟨hc,old,mid,bot,top,ch.1,nonbump_zero hs bot ch.1 ne,
    (sInvXJ_std hs.1 hs.2).1.loc.2.1 _ _ bot ch.1⟩

theorem zero_of_copy {V U F : T} (hs : standard M) (hg : Good3 M (valuation M))
    (l : c < M.length) (high : V < (valuation M).v c)
    (eq : sh V U ((valuation M).o c) = Om F) : CL M c = [] := by
  have cons := consistent hs.1 hs.2
  rw [o_cl_eq cons hg l,sh_psi_gt high] at eq
  have nil := sh_eq_z_iff.mp (psi.inj eq).2.1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  have gt := (show z < Om ((valuation M).v k) from z_lt_psi _ _ _).trans_le (counted_floor cons hg hk)
  exact gt.ne nil.symm


#print axioms first_visible
#print axioms zero_of_copy
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
