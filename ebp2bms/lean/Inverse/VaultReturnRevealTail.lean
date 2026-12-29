import Inverse.VaultReturnRevealRank

/-! # Every later counted output is smaller than the newly visible one -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Revealed

theorem margin (H : Data M p) (hv : Prior M) (g : Chain M d j t)
    (bad : OutputFailure M d j t s) (v : Revealed M d j t s c) :
    add ((valuation M).v (j+s)) (omega one) ≤ (valuation (M.take (d+t+1))).v c := by
  have := g.before
  have := g.size
  have := v.old
  have := (mem_children v.child).1
  have hc := v.appears
  have hz := v.top
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm := cl_mem_children hc
  have ha' := (mem_children hm).2
  have hp := (mem_children_iff.mp hm).2
  have hin := ha'
  rw [List.length_take] at hin
  have he : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 c := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    have := v.rise
    omega
  have hpar := par1_of_child hp he
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨cons,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum hc (by omega) (by rw [entry_take M 2 (by omega : c < d+t+1),hz];decide)
  rw [hpar] at hgt
  rw [bad.equal]
  exact hgt

theorem smaller (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (v : Revealed M d j t s c)
    (hf : Fresh M d j t s) (hk : k ∈ CL M (j+s)) (le : shk d (j-d) c ≤ k) :
    (valuation M).o k < (valuation (M.take (d+t+1))).o c := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have hr : j+s < M.length := by omega
  by_cases mem : shk d (j-d) c ∈ CL M (j+s)
  · have lt := v.counted_smaller H hv h hh ctx mem
    rcases lt_or_eq_of_le le with lt'|eq
    · obtain ⟨A,B,he⟩ := List.append_of_mem mem
      have hm : k ∈ B := by
        rw [he] at hk
        rcases List.mem_append.mp hk with h|h
        · exact (lt'.not_ge ((sib_order (cl_sorted _ _) he).1 _ h).le).elim
        exact (List.mem_cons.mp h).resolve_left lt'.ne'
      have dec := hh _ hr ctx.small
      change ((CL M (j+s)).map (valuation M).o).Pairwise _ at dec
      rw [he,List.map_append,List.map_cons] at dec
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp dec).2.1).1 _
        (List.mem_map_of_mem hm)).trans_lt lt
    rwa [← eq]
  have child := cl_mem_children hk
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have ht := Sibling.take (i:=d+t+1) H.std
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hcl := (mem_children (cl_mem_children v.appears)).2
  obtain ⟨hc,mid,bot,_⟩ := v.right g
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hp := (mem_children_iff.mp child).2
  have hq := (mem_children_iff.mp hc).2
  have := X.r1s _ _ hp
  have := X.z2 k
  by_cases hi : entry M 1 (j+s) < entry M 1 k ∧ entry M 2 k = 1
  · have eq : col M (shk d (j-d) c) = col M k := by
      rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ hq,mid,bot,hi.2]
      rw [show entry M 1 k = entry M 1 (j+s)+1 by omega]
    have top : topped M (shk d (j-d) c) = true := by
      have hn : ¬ Counted M (j+s) (shk d (j-d) c) := fun h =>
        mem (List.mem_filter.mpr ⟨hc,decide_eq_true h⟩)
      exact ((not_counted_iff hn).resolve_left (by intro e;have := bump_e1 e;omega)).2
    obtain ⟨small,ev⟩ := v.fresh_rank H hv h hh ctx sharp hf
    have bound := topped_peer H hv h hh ctx.lower hc child
      (lt_of_le_of_ne le (by intro e;subst k;contradiction)) eq top (small.trans ctx.small) rank
    rw [ev] at bound
    apply bound.trans_lt
    rw [o_cl_eq cons hg hcl]
    obtain ⟨leaf,hz,_⟩ := v.leaf g
    have floor := counted_floor cons hg (zero_take leaf hz (by omega : d+t < d+t+1))
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_lt_psi _ _ _).trans_le floor⟩)
  rw [(output h hh (mem_children child).2 (rank.trans ctx.small)).1,o_cl_eq cons hg hcl]
  apply psi_lt_psi_z_iff.mpr
  left
  apply lt_of_lt_of_le _ (v.margin H hv g bad)
  by_cases low : entry M 1 k ≤ entry M 1 (j+s)
  · exact (ctx.lower_tail H h hh v.bottom hk low).trans_lt (lt_add_principal _ _ _)
  rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) (by omega) (by omega)]
  exact add_lt_add_left _ (by decide)
end Revealed

#print axioms Revealed.smaller
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
