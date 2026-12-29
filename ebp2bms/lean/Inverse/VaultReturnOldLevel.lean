import Inverse.VaultReturnOldSlot

/-! # If the right subscript does not grow then all three outer indices agree -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L : List T} {e w : T}

theorem high_ancestor (g : HeartGap M x a r u) (lt : m < u)
    (path : Anc0 M (a+m) (a+u)) : Anc0 M (x+m) (x+u) := by
  apply path_of_depth (by omega)
  intro y l le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ y)
  have := g.same.depth lt
  have := anc0_interval path (a+j) (by omega) (by omega)
  rcases lt_or_eq_of_le (by omega : j ≤ u) with h|rfl
  · have := g.same.depth h;omega
  have d := g.drop
  rw [entry_col M (a+j)] at d
  simp only [heartCol,TRIO.collt] at d
  omega

theorem no_triple_before (hs : standard M) (path : Anc0 M i k) (lt : i+2 < k)
    (hl : k < M.length) (f : Triple M i) : False := by
  have h1 := anc0_last_child (show (children M i).getLast? = some (i+1) by rw [(f.only hs).1];rfl)
      path (by omega) hl
  have h2 := anc0_last_child (show (children M (i+1)).getLast? = some (i+2) by rw [(f.only hs).2];rfl)
      h1 (by omega) hl
  have := anc0_leaf (f.leaf hs).2 h2
  omega

theorem OldSlot.left_child (f : OldSlot M x b i k a u m e) : x+m ∈ children M x := by
  obtain ⟨A,eq⟩ := f.left
  have h := cl_mem_children (show x+m ∈ CL (M.take (x+u)) x by simp [eq])
  rw [children_take,List.mem_filter] at h
  exact h.1

theorem OldSlot.level (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0)
    (gap : HeartGap M x a r u) (len : x+u < b) (bl : b < M.length)
    (f : OldSlot M x b i k a u m e)
    (lt : (valuation (M.take b)).v x < (valuation M).v a)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (right : Anc0 M (a+m) (a+u))
    (fixed : (valuation (M.take (a+u))).v (a+m) = (valuation M).v (a+m)) :
    Anc0 M (x+m) (x+u) ∧
    (valuation M).v (a+m) = (valuation (M.take b)).v (x+m) ∧
    (valuation (M.take (x+u))).v (x+m) = (valuation (M.take b)).v (x+m) := by
  have inside := f.inside
  have al := gap.size
  have jl := (mem_children (cl_mem_children f.second)).2
  have sm := (rank_at_child h f.second).trans hr
  have ar := (output h hh jl sm).1
  have l := Sibling.take (i:=b) hs
  have xl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left := f.term.trans (o_cl_eq (consistent l.1 l.2) (hv _ bl).1.1 xl)
  have st := Sibling.take (i:=a+u) hs
  have old := o_cl_eq (consistent st.1 st.2) (hv _ al).1.1
    (by rw [List.length_take];omega : a+m < (M.take (a+u)).length)
  have path := high_ancestor gap inside right
  have upper := lev_le_of_le f.low
  have lower := lev_le_of_le f.high
  rw [left,old,fixed,lev_psi,lev_psi] at upper
  rw [left,ar,lev_psi,lev_psi] at lower
  have sub := le_antisymm upper lower
  refine ⟨path,sub,?_⟩
  have chi := f.left_child
  have := (mem_children chi).1
  obtain ⟨mid,top⟩ := br.high _ chi (by omega)
  have su := Sibling.take (i:=x+u) hs
  have good := (hv _ (by omega : x+u < M.length)).1.1
  have root := read_prefix hs hv (by omega : x+m < x+u) (mem_children chi).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp chi).2 (by omega)))
  have full := read_prefix hs hv (by omega : x+m < b) (mem_children chi).1 bl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp chi).2 (by omega)))
  rw [← full] at root
  have ch : x+m ∈ children (M.take (x+u)) x := by
    rw [children_take,List.mem_filter];exact ⟨chi,decide_eq_true (by omega)⟩
  have high : entry (M.take (x+u)) 1 x < entry (M.take (x+u)) 1 (x+m) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  have guard := le1_par1_up (le1_self ((mem_children ch).1.trans (mem_children ch).2))
    (par1_of_child (mem_children_iff.mp ch).2 high) (mem_children ch).2
  have gt := guard_high su good guard (mem_children ch).1
  rw [root] at gt
  have eq := f.copy
  rw [old,fixed,sub,o_cl_eq (consistent su.1 su.2) good (mem_children ch).2,sh_psi_gt gt] at eq
  have tall := f.tall.above
  rw [left,lev_psi] at tall
  have gap' := br.level hs hv bl lt.le (fun _ _ _ => rfl) ab chi (by omega) tall
  refine (prior_v_le hs hv (by omega : x+m < x+u) len.le bl).eq_or_lt.resolve_right ?_
  intro small
  have triple := gap'.force su good
    (anc0_to_take (anc_between br.path (x+u-1) (by omega) (by omega)) (by omega : x+u-1 < x+u))
    (by rw [List.length_take];omega) (by rw [entry_take M 2 (by omega),zero])
    ch high (by rw [entry_take M 2 (by omega),top]) root (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans hr))
    lt small (psi.inj eq).1.le
  have size := triple.size
  rw [List.length_take] at size
  exact no_triple_before hs path (by omega) (by omega) triple.lift


#print axioms OldSlot.level
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
