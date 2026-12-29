import Inverse.VaultReturnHighCut

/-! # A new large child forces a previously aligned high branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace ExtraHigh

theorem after (g : Chain M d j t) (hv : Prior M) (e : ExtraHigh M d j t s k)
    (hc : c ∈ children M (j+s)) (hl : c ≤ j+t) : c ≤ k := by
  obtain ⟨R,er⟩ := e.tail
  by_contra! lt
  have early := cl_earlier hc e.counted lt
  have hp : Prior (M.take (j+t)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  obtain ⟨L,hL⟩ := cl_extend (Sibling.take g.std) hp
    (by rw [List.length_take];have := g.size;omega : c ≤ (M.take (j+t)).length) (j+s)
  rw [List.take_take,min_eq_left hl] at hL
  have order := cl_sorted M (j+s)
  rw [er,hL] at order
  exact (lt_irrefl k) ((List.pairwise_append.mp order).2.2 _
    (List.mem_append_left _ early) _ List.mem_cons_self)

theorem shape (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (zero : entry M 2 (j+s) = 0)
    (e : ExtraHigh M d j t s k) :
    entry M 1 k = entry M 1 (j+s)+1 ∧ entry M 2 k = 1 := by
  have hc := cl_mem_children e.counted
  obtain ⟨ik,hk⟩ := mem_children hc
  have hv := e.high
  unfold LargeAt at hv
  rw [(output h hh hk ((rank_at_child h e.counted).trans ctx.small)).1,lev_psi] at hv
  have gt : entry M 1 (j+s) < entry M 1 k := by
    by_contra! low
    exact hv.not_gt ((ctx.lower_tail H h hh zero e.counted low).trans_lt (lt_add_principal _ _ _))
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r1s _ _ (mem_children_iff.mp hc).2
  refine ⟨by omega,?_⟩
  by_contra hn
  have := X.z2 k
  rw [raised_one H h hc ((h.rank _ (ik.trans hk)).1.trans ctx.small) (by omega) gt] at hv
  exact hv.not_gt (add_lt_add_left _ (by decide))

theorem branch (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (zero : entry M 2 (j+s) = 0)
    (e : ExtraHigh M d j t s k) :
    ∃ c, RaisedAt M d j t s c ∧ entry M 2 c = 1 ∧ c < d+t ∧ shk d (j-d) c ≤ k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have path : Anc0 M (j+s) (j+t) := by
    apply growing_list H.std hv (by omega) g.size
    obtain ⟨R,er⟩ := e.tail
    intro eq
    have hlen := congrArg List.length (er.symm.trans eq)
    simp at hlen
  have left := g.left_path H.std ctx.within path
  obtain ⟨c,hc,ha⟩ := child_toward left (by omega) (by omega)
  have child := cl_mem_children e.counted
  obtain ⟨mid,bot⟩ := e.shape H h hh ctx zero
  have lt : c < d+t := by
    rcases lt_or_eq_of_le ha.le with lt|eq
    · exact lt
    subst c
    have le := e.after g hv (ctx.direct_at H hc path) le_rfl
    rcases ctx.new_shape H hc child le with low|⟨_,hz⟩ <;> omega
  have := (mem_children hc).1
  obtain ⟨hm,hl⟩ := g.inserted (by omega : d ≤ d+s) hc lt
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hm
  have le := e.after g hv hm hl.le
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have col := AQS.sib_colLe X.loc.1 hm child le
  rw [entry_col M k,entry_col M (shk d (j-d) c)] at col
  simp only [colLe] at col
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := X.r0p _ _ (mem_children_iff.mp hm).2
  have := X.r1s _ _ (mem_children_iff.mp hm).2
  have := X.z2 (shk d (j-d) c)
  have := child_mid H.std (first_child child) hm (mem_children hm).1
  have := (g.same s ctx.within).2.1
  refine ⟨c,⟨by omega,by omega,zero,hc,ha,?_⟩,?_,lt,le⟩ <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c) <;>
    have := g.same u (by omega) <;>
    simp only [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at * <;> omega

end ExtraHigh


#print axioms ExtraHigh.branch
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
