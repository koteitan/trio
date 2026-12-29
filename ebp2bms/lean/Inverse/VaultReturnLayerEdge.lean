import Inverse.VaultReturnLayerTerminal

/-! # The first new child in a layered comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

theorem leaf_parent (hs : standard M) (gap : LayerGap M x a u)
    (old : q < u) (pc : a+q ∈ children M (a+z')) (top : entry M 2 (x+q) = 1)
    (leaf : x+u ∈ children M (x+q)) (last : u = t+1)
    (jump : upg M (a+t) = some k) (hp : par M 1 (a+t) = some p) : p ≤ a+z' := by
  have path := anc_between (anc0_of_child leaf) (x+t) (by omega) (by omega)
  have peer := (gap.anc (by omega : t < u) (by omega : q ≤ t)).mp path
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := gap.depth _ old
  have := gap.last
  have depth : entry M 0 k ≤ entry M 0 (a+q)+1 := by
    by_cases e : k = a+t+1
    · rw [show k = a+u by omega];omega
    have lt := upg_climb_e0 jump e
    rw [show a+t+1 = a+u by omega] at lt;omega
  obtain ⟨b',hb,_,col',_⟩ := upg_spec jump
  rw [hp] at hb
  cases hb
  have := e0_of_col col'
  have sub := anc0_of_par _ _ _ _ hp
  have parent := anc0_total sub peer
  have ne : p ≠ a+q := by
    rintro rfl
    exact par1_e2_ne_one X.loc.2.1 hp ((gap.bot _ old).trans top)
  have up := parent.resolve_right (fun h => by have := anc0_e0_lt h ne.symm;omega)
  exact (anc0_par up ne (mem_children_iff.mp pc).2).le


theorem leaf (hs : standard M) (old : q < u)
    (top : entry M 2 (x+q) = 1) (size : x+u < M.length) (path' : Anc0 M (x+q) (x+u))
    (row : MatchedRow M x b a u q e A D F)
    (off : ¬ Anc0 M (x+e) (x+u)) :
    x+u ∈ children M (x+q) ∧ entry M 2 (x+u) = 0 := by
  obtain ⟨lc,ll,zl⟩ := old_zero hs top (show x+e ∈ CL (M.take (x+u)) (x+q) by simp [row.old])
  obtain ⟨j,hj,sub⟩ := child_toward path' (by omega) (by omega)
  have le : x+e ≤ j := le_of_not_gt fun lt =>
    not_anc_sib hj lc lt.ne (anc_between sub _ lt.le (by omega))
  have bot := zero_after hs top lc zl hj le
  obtain rfl : j = x+u := by
    refine sub.le.eq_or_lt.resolve_right ?_
    intro lt
    obtain ⟨B,eb⟩ := last_on_path (zero_take hj bot lt) sub
    have ex : j = x+e := by simpa using congrArg List.getLast? (eb.symm.trans row.old)
    exact off (ex ▸ sub)
  exact ⟨hj,bot⟩

theorem edge (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m)
    (old : q < u) (top' : entry M 2 (a+q) = 1)
    (row : MatchedRow M x b a u q e A D F)
    (lose : ¬ Outrun (kids (M.take b) (x+q)) (kids M (a+q)))
    (hj : x+u ∈ children M (x+q)) (bot : entry M 2 (x+u) = 0)
    (eq : (valuation (M.take b)).o (x+e) = (valuation M).o (a+e)) :
    ∃ k, a+u ∈ children M (a+q) ∧ k ∈ CL M (a+q) ∧ a+u ≤ k ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o k := by
  have := f.len
  obtain ⟨S,es⟩ := short_cl hs hv (by omega : x+u+1 ≤ b) f.size.le (x+q)
  rw [cl_snoc hs hv hj (zero_take hj bot (by omega)),row.old,List.append_assoc,
    List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] at es
  have ed' := (List.cons.inj (List.append_cancel_left (row.left.symm.trans es))).2
  subst D
  have lost := row.cancel lose
  rw [eq,List.map_cons] at lost
  cases F with
  | nil => exact (lost (.inl ⟨_,_,rfl⟩)).elim
  | cons k R =>
    have mem : k ∈ CL M (a+q) := by simp [row.right]
    have child := cl_mem_children mem
    have late : a+u ≤ k := by
      by_contra! early
      have zero := nonbump_zero hs top' child
        (show Counted M (a+q) k from of_decide_eq_true (List.mem_filter.mp mem).2).1
      have old := zero_take child zero early
      rw [row.peer] at old
      have ord := cl_sorted M (a+q)
      rw [row.right,← List.singleton_append (x:=a+e),← List.append_assoc] at ord
      exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)
    have path := anc_between (anc0_of_child child) (a+u) (by omega) late
    have dr := (f.gap.slice old).direct_drop hs
      (by rw [show x+q+(u-q)=x+u by omega];exact hj)
      (by rw [show a+q+(u-q)=a+u by omega];exact path)
    rw [show a+q+(u-q)=a+u by omega] at dr
    exact ⟨k,dr.1,mem,late,
      head_le (fun win => lost (win.cons _))⟩




end Layered


namespace Layered

theorem grand_par (hs : standard M) (ch : q ∈ children M x) (top : entry M 2 q = 1)
    (leaf : l ∈ children M q) (hp : par M 1 l = some j) : TRIO.le1 M j x := by
  have g := le1_par1_up (le1_self (par_lt _ _ _ _ hp |>.trans (mem_children leaf).2)) hp (mem_children leaf).2
  apply guard_below ch (guard_below leaf g (par_lt _ _ _ _ hp).ne)
  rintro rfl
  exact par1_e2_ne_one (sInvXJ_std hs.1 hs.2).1.loc.2.1 hp top

theorem edge_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk (rk true (a+q))) (sm : rk true (a+q) < rk true n)
    (bl : b < M.length) (len : x+u < b)
    (ch : a+u ∈ children M (a+q)) (mem : k ∈ CL M (a+q)) (late : a+u ≤ k)
    (bound : (valuation (M.take b)).o (x+u) ≤ (valuation M).o k)
    (guard : ∃ j, TRIO.le1 M j (a+q) ∧ entry M 1 j < entry M 1 (a+q) ∧
      entry M 1 (a+u) ≤ entry M 1 j ∧ (valuation M).v j < (valuation (M.take b)).v (x+u)) :
    False := by
  obtain ⟨j,sub,hi,lo,gt⟩ := guard
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have rk' := rank_at_child h mem
  have le := (child_mid H.std ch child late).trans lo
  have upper := child_ceiling H h hh prior sub child ((h.rank _ kl).1.trans rk') sm (le.trans_lt hi) le
  have st' := Sibling.take (i:=b) H.std
  apply bound.not_gt
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st'.1 st'.2) (hv _ bl).1.1
      (by rw [List.length_take];omega : x+u < (M.take b).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (upper.trans_lt gt))

theorem Core.on_path (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (row : MatchedRow M x b a u m l A D F) :
    Anc0 M (x+l) (x+u) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  by_contra off
  have top := (f.source.high _ f.left (by omega)).2
  have pc := cl_mem_children f.right
  obtain ⟨mid,top'⟩ := f.target.high _ pc (by omega)
  obtain ⟨ch,len,zero⟩ := old_zero H.std top
    (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [row.old])
  have := (mem_children ch).1
  obtain ⟨direct,bot⟩ := leaf H.std f.inside top (by omega) c.active row off
  rcases (head_le (row.cancel f.second)).lt_or_eq with lt|eq
  · have pt : PastNode M x u m l := by
      refine ⟨anc0_of_child ch,by omega,off,?_⟩
      intro j _ e
      have bad : entry (M.take (x+u)) 2 (x+l) = 1 := e2_of_col e
      rw [entry_take M 2 len,zero] at bad
      contradiction
    have sm := PastNode.rank H.std hv h.rank pt f.gap.toLayer f.right zero
    obtain ⟨q,pt',bot',diff,rank,stop⟩ := PastNode.seek H hv h hh f c.bound pt c.small
      le_rfl (by
        intro q lo old _ ha
        have := (anc0_par ha (by omega) (mem_children_iff.mp direct).2).le
        omega) (mode:=true) lt sm
    have := pt'.old
    have := pt'.path.le
    have end' := stop.resolve_right (fun bad => bad (anc_between c.active _ (by omega) (by omega)))
    apply c.terminal H hv ht h hh pt' bot' diff rank end'
    exact fun _ _ jump hp => leaf_parent H.std f.gap f.inside (z':=0) pc top direct end' jump hp
  obtain ⟨j,ch',mem,late,bound⟩ := edge H.std hv f f.inside top' row f.second direct bot eq
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp direct).2
  have := X.r0p _ _ (mem_children_iff.mp ch').2
  have := f.gap.depth _ f.inside
  obtain ⟨g,gd,lo,gt⟩ := c.guard bot (fun _ => grand_par H.std f.left top direct) (by omega)
  have rank := rank_at_child h f.right
  apply edge_loss H hv h hh (fun nn sm => c.prior nn (sm.trans rank)) (rank.trans c.small)
    f.size f.len ch' mem late bound
  have := guard_mid_le gd
  exact ⟨g,le1_par1_up gd (par1_of_child (mem_children_iff.mp pc).2 (by omega)) (mem_children pc).2,
    by omega,lo,gt⟩

end Layered

#print axioms Layered.Core.on_path
#print axioms Layered.leaf_parent
#print axioms Layered.edge
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
