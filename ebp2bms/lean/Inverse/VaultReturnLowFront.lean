import Inverse.VaultReturnLowWeight

/-! # A low index reversal needs at least one grandchild on the left -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem LowIndex.new_depth (hs : standard M) (gap : HeartGap M x a r u)
    (br : HighBranch M x (b-1)) (len : x+u < b) (bl : b < M.length)
    (f : LowIndex M rk x b a u m) (new : New M (a+m) (a+u)) :
    Anc0 M (x+m) (x+u) ∧ entry M 0 (x+m)+1 < entry M 0 (x+u) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := f.inside
  obtain ⟨j,hj,eq,path⟩ := new_path hs new (by omega) gap.size
  have left := high_ancestor gap f.inside ((anc0_of_child hj).trans path)
  refine ⟨left,?_⟩
  obtain ⟨mid,top⟩ := br.high _ f.left (by omega)
  have guard := le1_par1_up (le1_self (by omega))
    (par1_of_child (mem_children_iff.mp f.left).2 (by omega)) (mem_children f.left).2
  have he := gap.same.middle f.inside
  rw [if_pos guard] at he
  have := gap.same.depth f.inside
  have := e0_of_col eq
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [heartCol,TRIO.collt] at drop
  by_cases ne : j ≠ a+u
  · have := anc0_e0_lt path ne;omega
  obtain rfl := not_ne_iff.mp ne
  have := bump_e1 eq
  have one : entry M 2 (a+u) = 1 := e2_of_col eq
  by_contra! le
  obtain ⟨c,hc,ha⟩ := child_toward left (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  obtain rfl : c = x+u := by
    by_contra hn
    have := anc0_e0_lt ha hn
    omega
  have := X.loc.2.1 _ _ top hc
  have := X.z2 (x+u)
  split at drop <;> omega

theorem LowIndex.front {V U : T} (hs : standard M) (hv : Prior M)
    (gap : HeartGap M x a r u) (br : HighBranch M x (b-1)) (len : x+u < b) (bl : b < M.length)
    (step : BranchStep M x a u V U) (f : LowIndex M rk x b a u m)
    (inc : weight (RowsAt (M.take (a+u)) (a+m)) < weight (RowsAt M (a+m))) :
    Front M (x+m) := by
  have := f.deep
  have al := gap.size
  obtain ⟨_,q,ex,map⟩ := step
  have xl : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have lt := (mem_children f.left).1
  have eq := map.cl _ lt xl
  rw [show x+m+q = a+m by omega] at eq
  have nil : CL (M.take (x+u)) (x+m) = [] := by
    by_contra ne
    exact f.inc.ne (index_fixed hs hv al.le (by rw [eq];simpa using ne)).symm
  have top := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),(br.high _ f.left (by omega)).2]) nil
  by_cases new : New M (a+m) (a+u)
  · obtain ⟨path,deep⟩ := f.new_depth hs gap br len bl new
    obtain ⟨j,hj,hp⟩ := child_toward path (by omega) (by omega)
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp hj).2
    have jl := hp.le.lt_of_ne (by intro h;subst j;omega)
    have shape := bump_of_topped (Sibling.take hs) (by
      rw [children_take,List.mem_filter];exact ⟨hj,decide_eq_true jl⟩ :
      j ∈ children (M.take (x+u)) (x+m)) top
    rw [col_take M jl,bump_take M (by omega)] at shape
    obtain ⟨k,hk,_⟩ := child_toward hp jl.ne (by omega)
    exact (front_of hs hj shape hk).1
  have nonflat : ¬ Flat M (a+m) := by
    intro flat
    apply inc.ne
    apply congrArg weight
    unfold RowsAt
    rw [unchanged new (by omega)]
    unfold blocks
    apply List.map_congr_left
    intro c hc
    obtain ⟨hc,eq⟩ := List.mem_filter.mp hc
    rw [children_take,List.mem_filter] at hc
    have cl : c < a+u := of_decide_eq_true hc.2
    rw [col_take M cl,bump_take M (by omega)] at eq
    rw [children_take,flat _ hc.1 (of_decide_eq_true eq)]
    rfl
  unfold Flat at nonflat
  push Not at nonflat
  obtain ⟨c,hc,eq',ne⟩ := nonflat
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ ne
  have fr := (front_of hs hc eq' hk).1
  have l : a+m+2 < a+u := lt_of_not_ge fun le =>
    new ⟨_,fr.first,fr.bumpCol,.inr ⟨_,fr.grand,le⟩⟩
  have e := map.kids (x+m+1) (by omega) (by rw [List.length_take];omega)
  rw [show x+m+1+q = a+m+1 by omega] at e
  have old : a+m+2 ∈ children (M.take (a+u)) (a+m+1) := by
    rw [children_take,List.mem_filter];exact ⟨fr.grand,decide_eq_true l⟩
  rw [e] at old
  obtain ⟨z,hz,ez⟩ := List.mem_map.mp old
  rw [children_take,List.mem_filter] at hz
  exact (front_of hs f.bumpLeft.1 f.bumpLeft.2 hz.1).1


#print axioms LowIndex.new_depth
#print axioms LowIndex.front
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
