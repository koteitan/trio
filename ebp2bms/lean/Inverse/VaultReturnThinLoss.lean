import Inverse.VaultReturnAboveLoss

/-! # Successor-level reversals are impossible along a thin return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem Broad.Stage.extra_above (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true)
    (loss : AboveLoss ((valuation M).v (j+s)) (kids (M.take (d+t+1)) (d+s)) (kids M (j+s))) :
    Fresh M d j t s ∧ ∃ k R, CL M (j+s) = CL (M.take (j+t)) (j+s) ++ k::R ∧
      (valuation M).v (j+s) < lev ((valuation M).o k) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have ht : Prior (M.take (d+t+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  obtain ⟨L,el⟩ := cl_extend (Sibling.take g.std) ht
    (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length) (d+s)
  rw [List.take_take,min_eq_left (by omega)] at el
  obtain ⟨R,er⟩ := cl_extend g.std hv g.size.le (j+s)
  have ec := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at ec
  have right := earlier_row h hh (by omega : j+s < M.length) ctx.small
  unfold Divergence.kids at right loss
  rw [er,List.map_append] at right
  rw [el,er,ec,List.map_append,List.map_append,List.map_map] at loss
  obtain ⟨common,tail⟩ := loss.strip (by
    intro c hc
    have hm : shk d (j-d) c ∈ CL M (j+s) := by
      rw [er,ec];exact List.mem_append_left _ (List.mem_map_of_mem hc)
    obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
    rw [List.length_take] at hl
    have hr := rank_at_child h hm
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
    simp only [Function.comp_apply,show shk d (j-d) (d+v) = j+v by rw [shk,if_pos (by omega)];omega] at hr ⊢
    exact ctx.inside true _ (by omega) hr)
  obtain ⟨x,r,eq,hi⟩ := tail.head (row_append (a:=z) right).1
  cases R with
  | nil => cases eq
  | cons k R =>
    cases eq
    refine ⟨⟨(CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o,L.map (valuation (M.take (d+t+1))).o,(k::R).map (valuation M).o,
      ?_,?_,?_,List.cons_ne_nil _ _⟩,k,R,er,hi⟩
    · rw [List.length_map,g.cl_length ctx.within]
    · rw [Divergence.kids,el,List.map_append]
    · rw [Divergence.kids,er,ec,List.map_append,List.map_map,common]

theorem Broad.Stage.no_thin_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (sharp : Broad.Sharp M rk (rk true (j+s)))
    (left : Thin M (d+s)) (right : Thin M (j+s)) :
    ¬ AboveLoss ((valuation M).v (j+s)) (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  intro loss
  obtain ⟨fresh,k,R,er,big⟩ := ctx.extra_above hv h hh loss
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have mem : k ∈ CL M (j+s) := by simp [er]
  have child := cl_mem_children mem
  have late : j+t ≤ k := by
    by_contra! h'
    have old := zero_take child (right.2 _ child) h'
    have ord := cl_sorted M (j+s)
    rw [er] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)
  have path := anc_between (anc0_of_child child) (j+t) (by omega) late
  have on := g.left_path H.std ctx.within path
  obtain ⟨c,hc,ha⟩ := child_toward on (by omega) (by omega)
  have bot := left.2 _ hc
  rcases ha.le.lt_or_eq with lt|rfl
  · obtain ⟨A,ea⟩ := last_on_path (zero_take hc bot lt) ha
    exact (ctx.strict_slot H hv h hh sharp ea ha).1.ne
      (Broad.Chain.fresh_agree H.std hv g ctx.within fresh ea)
  rw [(output h hh (mem_children child).2 ((rank_at_child h mem).trans ctx.small)).1,lev_psi] at big
  apply big.not_ge
  apply ctx.lower_tail H h hh right.1 mem
  have peer := ctx.direct_at H hc path
  have := child_mid H.std peer child late
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp peer).2
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  have := X.r1s _ _ (mem_children_iff.mp hc).2
  have := g.offset H.std
  have := g.same s ctx.within
  have dr := g.drop
  rw [entry_col M (j+t)] at dr
  simp only [TRIO.collt] at dr
  omega

theorem Immediate.no_thin_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (thin : Thin M i) (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (f : Immediate M i a) (hi : rk true i ≤ r) (ha : rk true a < rk true i) (hr : r < rk true n) :
    ¬ AboveLoss ((valuation M).v a) (kids M i) (kids M a) := by
  intro bad
  obtain ⟨ia,al⟩ := mem_children f.child
  have sm := hi.trans_lt hr
  rcases f.compare H.std with full|⟨t,g⟩
  · have loss := bad.cut H hv h hh sm (ha.trans sm) al (by omega : i+(M.length-a) < M.length)
    rw [f.full_row H.std hv (by omega) full] at loss
    exact AboveLoss.irrefl loss
  have chain : Broad.Chain M i a t := ⟨g,H.std,.direct f g,f.synced H.std hv g.size.le g.same⟩
  have ctx : Broad.Stage M p n rk i a t 0 true := by
    refine ⟨chain,g.pos,ha.trans sm,?_,?_⟩
    · intro _ _ _ nn lt
      exact prior nn (lt.trans (ha.trans_le hi))
    intro _ _ _ win mode u hu lt
    exact lower win mode u hu (lt.trans (ha.trans_le hi))
  apply ctx.no_thin_loss H hv h hh (fun win hu lt => sharp win hu (lt.trans (ha.trans_le hi))) thin (thin.descend H.std f.child f.mid.le)
  exact bad.cut H hv h hh sm (ha.trans sm) al (by have := g.size;omega)



#print axioms Immediate.no_thin_loss
#print axioms Broad.Stage.no_thin_loss
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
