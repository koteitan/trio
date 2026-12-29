import Inverse.VaultReturnExtraPrefix

/-! # When an old row persists, the next column must expose the active child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem short_cl (hs : standard M) (hv : Prior M) (hu : u ≤ b) (hl : b ≤ M.length) (i : Nat) :
    ∃ R, CL (M.take b) i = CL (M.take u) i ++ R := by
  have eq := cl_extend (Sibling.take hs) (prior_part hv b)
    (by rw [List.length_take];omega : u ≤ (M.take b).length) i
  rwa [List.take_take,min_eq_left hu] at eq

theorem same_slots (hs : standard M) (hv : Prior M) (hu : u ≤ b) (hl : b ≤ M.length)
    {R : List T} (same : kids (M.take b) i = kids (M.take u) i ++ R) (hc : c ∈ CL (M.take u) i) :
    (valuation (M.take b)).o c = (valuation (M.take u)).o c := by
  obtain ⟨S,hS⟩ := short_cl hs hv hu hl i
  obtain ⟨A,B,he⟩ := List.append_of_mem hc
  simp only [Divergence.kids,hS,he,List.map_append,List.map_cons,List.append_assoc,List.cons_append] at same
  exact (prefix_slot same (by rw [List.length_map,List.length_map])).2

theorem must_grow (hs : standard M) (hv : Prior M) (hu : u < b) (hl : b < M.length)
    {R : List T} (same : kids (M.take b) i = kids (M.take u) i ++ R)
    (hi : i < u) (path : Anc0 M i u)
    (root : (valuation (M.take u)).v i = (valuation (M.take (u+1))).v i) :
    CL (M.take (u+1)) i ≠ CL (M.take u) i := by
  intro eq
  have old := Sibling.take (i:=u) hs
  have next := Sibling.take (i:=u+1) hs
  have lt := strict_range hs hv hi (by omega : u < u+1) (by omega) path
  have vals : (CL (M.take u) i).map (valuation (M.take (u+1))).o =
      (CL (M.take u) i).map (valuation (M.take u)).o := by
    apply List.map_congr_left
    intro c hc
    have := (mem_children (cl_mem_children hc)).2
    rw [List.length_take] at this
    exact ((prior_le hs hv (by omega : c < u+1) hu hl).trans_eq
      (same_slots hs hv hu.le hl.le same hc)).antisymm
      (prior_le hs hv (by omega) (by omega) (by omega))
  rw [o_cl_eq (consistent old.1 old.2) (hv _ (by omega : u < M.length)).1.1
        (by rw [List.length_take];omega : i < (M.take u).length),
      o_cl_eq (consistent next.1 next.2) (hv _ (by omega : u+1 < M.length)).1.1
        (by rw [List.length_take];omega : i < (M.take (u+1)).length),
      eq,vals,root] at lt
  exact lt_irrefl _ lt

theorem opening (hs : standard M) (hv : Prior M) (hu : u < b) (hl : b < M.length)
    {R : List T} (same : kids (M.take b) i = kids (M.take u) i ++ R)
    (hc : c ∈ children M i) (lt : c < u) (path : Anc0 M c u)
    (high : entry M 1 i < entry M 1 c) :
    c ∉ CL (M.take u) i ∧ c ∈ CL (M.take (u+1)) i := by
  have ic := (mem_children hc).1
  have hidden : c ∉ CL (M.take u) i :=
    fun h => (strict_range hs hv lt hu hl path).ne (same_slots hs hv hu.le hl.le same h).symm
  have root (v) (l : c < v) (e : v ≤ M.length) :
      (valuation (M.take v)).v i = (valuation M).v i :=
    read_prefix hs hv l ic e (.inl (by rw [par_take M 1 _ l];exact par1_of_child (mem_children_iff.mp hc).2 high))
  have diff := must_grow hs hv hu hl same (by omega) ((anc0_of_child hc).trans path)
    ((root u lt (by omega)).trans (root _ (by omega) (by omega)).symm)
  obtain ⟨L,e⟩ := short_cl hs hv (by omega : u ≤ u+1) (by omega) i
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ (show L ≠ [] by intro h;rw [h,List.append_nil] at e;contradiction)
  have mem : k ∈ CL (M.take (u+1)) i := by rw [e];exact List.mem_append_right _ hk
  have child := cl_mem_children mem
  rw [children_take,List.mem_filter] at child
  have le : k < u+1 := of_decide_eq_true child.2
  refine ⟨hidden,?_⟩
  rcases lt_trichotomy k c with l|rfl|g
  · have hm : c ∈ children (M.take (u+1)) i :=
      by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩
    have early := cl_earlier hm mem l
    rw [List.take_take,min_eq_left (by omega)] at early
    obtain ⟨D,ed⟩ := short_cl hs hv lt.le (by omega) i
    have ord := cl_sorted (M.take (u+1)) i
    rw [e,ed] at ord
    exact (lt_irrefl k ((List.pairwise_append.mp ord).2.2 _ (List.mem_append_left _ early) _ hk)).elim
  · exact mem
  exact (not_anc_sib hc child.1 g.ne (anc_between path k g.le (by omega))).elim


#print axioms opening
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
