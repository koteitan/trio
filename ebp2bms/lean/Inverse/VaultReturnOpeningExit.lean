import Inverse.VaultReturnOpeningOrigin

/-! # The column following a same-level leaf either stays below its parent or starts the next sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem same_row_next (hs : standard M) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (mid : entry M 1 c = entry M 1 i+1) (bot : entry M 2 c = 1)
    (leaf : u ∈ children M c) (e : entry M 1 u = entry M 1 c) (zero : entry M 2 u = 0)
    (hl : u+1 < M.length) (path : Anc0 M i (u+1)) :
    upg M u = some c ∨ u+1 ∈ children M i ∧
      (entry M 1 (u+1) = entry M 1 i+1 → entry M 2 (u+1) = 1 → upg M u = some (u+1)) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := (mem_children hc).1
  have := (mem_children leaf).1
  have par := par1_of_child (mem_children_iff.mp hc).2 (show entry M 1 i < entry M 1 c by omega)
  have source := par1_same_of_eq (mem_children leaf).2 (mem_children_iff.mp leaf).2 e par
  by_cases deep : entry M 0 i+1 < entry M 0 (u+1)
  · left
    exact upg_of_anc_target hl (by omega) zero source par
      (by rw [entry_col M c,X.r0p _ _ (mem_children_iff.mp hc).2,e,bot,hz])
      (anc0_of_child leaf) (by omega) deep
  obtain ⟨d,hd,ha⟩ := child_toward path (by omega) hl
  have := X.r0p _ _ (mem_children_iff.mp hd).2
  obtain rfl : d = u+1 := by
    by_contra ne
    have := anc0_e0_lt ha ne
    omega
  refine .inr ⟨hd,?_⟩
  intro mid' bot'
  have par' := par1_of_child (mem_children_iff.mp hd).2 (show entry M 1 i < entry M 1 (u+1) by omega)
  have col' : col M (u+1) = (entry M 0 i+1,entry M 1 u,entry M 2 i+1) := by
    rw [entry_col M (u+1),X.r0p _ _ (mem_children_iff.mp hd).2,e,mid',mid,bot',hz]
  unfold upg
  rw [if_neg (by omega),source]
  exact if_pos ⟨par',col'⟩

theorem Opened.exit (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c) :
    u+1 ∈ children M i ∧ upg M u = some (u+1) := by
  have := f.high
  have := f.old
  have := (mem_children f.child).1
  obtain ⟨leaf,zero,_⟩ := f.leaf hs (by omega)
  have path := anc_between branch.path (u+1) (by omega) (by omega)
  rcases same_row_next hs hz f.child f.high f.bot leaf (by omega) zero (by omega) path with
    h|⟨hc,go⟩
  · exact (lt.ne (left_jump hs hv hl l h)).elim
  obtain ⟨high,bot⟩ := branch.high _ hc (by omega)
  exact ⟨hc,go high bot⟩

theorem Opened.only (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c) :
    (valuation (M.take b)).o c =
      psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  obtain ⟨child,jump⟩ := f.exit hs hv hz mid branch l hl lt
  have X := (sInvXJ_std hs.1 hs.2).1
  have st := Sibling.take (i:=b) hs
  have hg := (hv _ hl).1.1
  have cons := consistent st.1 st.2
  have := f.old
  have hu : u < (M.take b).length := by rw [List.length_take];omega
  have em : CL (M.take b) u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm := cl_mem_children hk
    rw [children_take,List.mem_filter] at hm
    exact (mem_children hm.1).1.ne' (leaf_of_upg_next X.r0p jump _ (anc0_of_child hm.1))
  obtain ⟨leaf,zero,_⟩ := f.leaf hs (by omega)
  have row : CL (M.take b) c = [u] := by
    have mem := zero_take leaf zero (by omega : u < b)
    obtain ⟨L,R,eq⟩ := List.append_of_mem mem
    have ord := sib_order (cl_sorted _ _) eq
    have both (k) (hk : k ∈ CL (M.take b) c) : k = u := by
      have ch := cl_mem_children hk
      rw [children_take,List.mem_filter] at ch
      have := sib_before_lt (mem_children_iff.mp child).2 f.child (by omega) ch.1
      by_contra ne
      have late := f.old
      have h : k ∈ children (M.take u) c := by
        rw [children_take,List.mem_filter];exact ⟨ch.1,decide_eq_true (by omega)⟩
      have e := bump_of_topped (Sibling.take hs) h (f.change hs (by omega)).1
      rw [col_take M (by omega),bump_take M late] at e
      exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp hk).2).1
        (by rwa [col_take M (by omega),bump_take M (by omega)])
    have lnil : L = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun k hk => (ord.1 k hk).ne (both k (by rw [eq];simp [hk])))
    have rnil : R = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun k hk => (ord.2 k hk).ne' (both k (by rw [eq];simp [hk])))
    rwa [lnil,rnil,List.nil_append] at eq
  rw [o_cl_eq cons hg (by rw [List.length_take];omega : c < (M.take b).length),
    row,List.map_singleton,o_cl_eq cons hg hu,em]
  change psi _ (spArg _ z (sumN [Om ((valuation (M.take b)).v u)])) z = _
  unfold Om
  rw [sumN_single (isOT_psi_zz (hg.ot_v _ hu))]
  simp [spArg,step,show Ytosk.lt z z = false from rfl]


#print axioms Opened.only
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
