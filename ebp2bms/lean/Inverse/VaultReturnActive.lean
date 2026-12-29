import Inverse.VaultReturnFloor

/-! # A failed output comparison is active on both paths

A strict reversal needs a newly counted child or a newly nonempty
argument of the last old child. In both cases the difference is
below the root of the comparison.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem growing_list (hs : standard M) (hv : Prior M)
    (hy : y < u) (hl : u < M.length) (hne : CL M y ≠ CL (M.take u) y) :
    Anc0 M y u := by
  obtain ⟨L,hL⟩ := cl_extend hs hv hl.le y
  have hne' : L ≠ [] := by intro he;apply hne;rw [hL,he,List.append_nil]
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hne'
  have hh : k ∈ CL M y := by rw [hL];exact List.mem_append_right _ hk
  have hn : k ∉ CL (M.take u) y := by
    intro h
    have order := cl_sorted M y
    rw [hL] at order
    exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 _ h _ hk)
  have hc := cl_mem_children hh
  have ha := anc0_of_child hc
  by_contra hno
  have hb {a} (h : Anc0 M k a) : a < u :=
    lt_of_not_ge fun he => hno (anc_between (ha.trans h) u hy.le he)
  have hu := hb (.refl k)
  have he : children (M.take u) k = children M k := by
    rw [children_take,List.filter_eq_self]
    exact fun _ ha => decide_eq_true (hb (anc0_of_child ha))
  have ht := topped_eq_of he (fun _ h => col_take M (hb (anc0_of_child h))) (bump_take M hu)
  have cnt : Counted M y k := of_decide_eq_true (List.mem_filter.mp hh).2
  apply hn
  apply List.mem_filter.mpr
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true hu⟩,decide_eq_true ?_⟩
  unfold Counted
  rw [col_take M hu,bump_take M hy,ht]
  refine ⟨cnt.1,fun h => cnt.2 ⟨?_,h.2⟩⟩
  obtain ⟨w,hw,hw'⟩ := (isUpg_take M hl.le k).mp h.1
  exact List.any_eq_true.mpr ⟨w,List.mem_range.mpr (by omega),decide_eq_true hw'⟩

theorem old_index (hs : standard M) (hv : Prior M) (g : Cut.Split M d j t)
    (hc : c ∈ CL (M.take (d+t)) (d+s))
    (hn : CL (M.take (j+t)) (shk d (j-d) c) ≠ []) :
    (valuation M).v (shk d (j-d) c) = (valuation (M.take (d+t+1))).v c := by
  have := g.size
  have := g.before
  obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hcl
  have hne := hn
  have hne' : CL (M.take (d+t)) c ≠ [] := by
    rw [g.cl (by omega : d ≤ c) (by omega)] at hne
    simpa using hne
  have hp : Prior (M.take (d+t+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv b (by omega)
  have ht := index_fixed (Sibling.take hs) hp (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length)
    (c:=c) (by rwa [List.take_take,min_eq_left (by omega)])
  rw [List.take_take,min_eq_left (by omega)] at ht
  rw [ht,index_fixed hs hv g.size.le hne]
  have eq := (g.sync t le_rfl (c-d) (by omega)).2
  rw [show d+(c-d) = c by omega,show j+(c-d) = shk d (j-d) c by rw [shk,if_pos (by omega)];omega] at eq
  exact eq.symm


theorem active (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s) :
    Anc0 M (j+s) (j+t) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  by_cases hne : CL M (j+s) = CL (M.take (j+t)) (j+s)
  case neg => exact growing_list H.std hv (by omega) g.size hne
  have len : (kids M (j+s)).length = (CL (M.take (j+t)) (j+s)).length := by
    rw [Divergence.kids,List.length_map,hne]
  cases bad.need with
  | fresh P l r x sz hL hR =>
    rw [hR,List.length_append,List.length_cons] at len
    omega
  | rewrite P l r x w b a y sz hL hR _ hm hy hsub hlt =>
    rw [hR,List.length_append,List.length_cons] at len
    obtain rfl : r = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : psi a y z = x := List.mem_singleton.mp hm
    have hy' := (z_le _).trans_lt hy
    rw [g.cl_length ctx.within] at sz
    rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with he|⟨A,c,he⟩
    · simp [he] at sz
    have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
    obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
    rw [List.length_take] at hcl
    obtain ⟨L,R,left,right,_⟩ := Split.align_kids H.std hv g ctx.within he
    unfold Divergence.kids at hL hR
    rw [left] at hL
    rw [right] at hR
    simp only [he,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at sz
    have eqL := (at_place hL sz).1
    have eqR := (at_place hR (by rw [List.length_map,sz])).1
    have hm : shk d (j-d) c ∈ CL M (j+s) := by simp [right]
    have cnt : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hm).2
    have hr := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2
    have hx := (output h hh (mem_children (cl_mem_children hm)).2 (hr.trans ctx.small)).1
    rw [eqR] at hx
    obtain ⟨ea,ey,_⟩ := psi.inj hx
    by_cases hem : CL (M.take (j+t)) (shk d (j-d) c) = []
    · have hne' : CL M (shk d (j-d) c) ≠ CL (M.take (j+t)) (shk d (j-d) c) := by
        intro h'
        rw [h',hem] at ey
        exact hy'.ne ey.symm
      apply (anc0_of_child (cl_mem_children hm)).trans
      apply growing_list H.std hv _ g.size hne'
      rw [shk,if_pos (by omega)];omega
    have eq := old_index H.std hv g hc hem
    have hs := Sibling.take (i:=d+t+1) H.std
    have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
    obtain ⟨v,ev⟩ := o_psi_sub (consistent hs.1 hs.2) hl
    rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl),eqL] at ev
    exact (hlt.ne ((ea.trans eq).trans (psi.inj ev).1.symm)).elim

theorem direct_shape (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (ha : d+t ∈ children M (d+s)) :
    j+t ∈ children M (j+s) ∧
      (col M (d+t) = bump M (d+s) ∨
       entry M 1 (d+t) = entry M 1 (d+s)+1 ∧
       entry M 2 (d+s) = 0 ∧
       (entry M 1 (j+s) ≤ entry M 1 (j+t) ∨
         upg M (d+t-1) = some (d+t))) := by
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have hr := active H hv h hh ctx bad
  have := g.offset H.std
  have h₀ := (g.same s ctx.within).1
  have h₁ := (g.same s ctx.within).2.1
  have ha' := (mem_children_iff.mp ha).2
  have := X.r0p _ _ ha'
  have := X.r1s _ _ ha'
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have := anc0_e0_lt hr (by omega)
  have hu : j+t ∈ children M (j+s) := by
    obtain ⟨b,hb,hb'⟩ := child_toward hr (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hb).2
    by_cases e : b = j+t
    · rwa [← e]
    have := anc0_e0_lt hb' e
    omega
  refine ⟨hu,?_⟩
  by_cases eb : col M (d+t) = bump M (d+s)
  · exact .inl eb
  right
  have raised : entry M 2 (d+t) ≠ 0 → entry M 1 (d+s) < entry M 1 (d+t) := by
    intro h₂
    have := J _ _ h₂ ha'
    have := X.z2 (d+t)
    by_contra! he
    apply eb
    rw [col_eq_entries,bump]
    simp only [Prod.mk.injEq]
    omega
  have either : entry M 1 (j+s) ≤ entry M 1 (j+t) ∨ upg M (d+t-1) = some (d+t) := by
    by_cases huse : isUpg (M.take (d+t+1)) (d+t) = true
    · obtain ⟨k,hk,hk'⟩ := (isUpg_take M (by omega : d+t+1 ≤ M.length) _).mp huse
      have := upg_le hk'
      rw [show d+t-1 = k by omega];exact .inr hk'
    left
    apply direct_low H hv h hh ctx bad _ hu
    apply List.mem_filter.mpr
    refine ⟨by rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩,decide_eq_true ?_⟩
    unfold Counted
    rw [col_take M (by omega : d+t < d+t+1),bump_take M (by omega : d+s < d+t+1)]
    exact ⟨eb,fun h => huse h.1⟩
  have he : entry M 1 (d+s) < entry M 1 (d+t) := by
    by_cases hz : entry M 2 (d+t) = 0
    · rcases either with h|h
      · omega
      exact (upg_ne_e2z h hz).elim
    exact raised hz
  refine ⟨by omega,?_,either⟩
  by_contra hn
  have := X.z2 (d+s)
  exact he.not_ge (X.loc.2.1 _ _ (by omega) ha)

#print axioms active
#print axioms direct_shape
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
