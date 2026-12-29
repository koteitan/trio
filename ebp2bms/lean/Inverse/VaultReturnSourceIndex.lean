import Inverse.VaultReturnShallowCopy

/-! # The lower bound on the source index for either shallow difference -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T} {z' : Nat} {V U : T}

theorem Broad.LowFrame.lower_source (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (f : Broad.LowFrame M p n rk x b a r u m)
    (before : x < i) (il : i+u < M.length)
    (map : BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (bal : BumpBalance M x b a u m)
    (ch : i+m ∈ children M i) (high : HighBranch M i (i+u-1))
    (sm : rk false (i+m) < rk true n)
    (base : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (le : ∀ c ∈ children (M.take (x+u)) (x+m), ∀ k ∈ children (M.take (x+u)) c,
      (valuation (M.take b)).o k ≤ (valuation M).o (k+(i-x))) :
    (valuation (M.take b)).v (x+m) ≤ (valuation M).v (i+m) := by
  have := f.inside
  have := f.len
  have := f.size
  obtain ⟨hm,zr⟩ := high.high _ ch (by omega)
  obtain ⟨lh,zl⟩ := f.source.high _ f.left (by omega)
  have pos : entry M 1 (i+m) ≠ 0 := by omega
  have bot : entry M 2 (i+m) ≠ 0 := by omega
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have ri := (mem_children ch).2
  have st := Sibling.take (i:=b) H.std
  have lv := (hv _ f.size).1.1
  have hl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent st.1 st.2) lv (mem_children hm).2)
  have rank := (h.rank _ ri).2.2 pos
  have ot := h.sub _ (by omega : i < M.length) ((rank.1 _ hp).trans sm)
  have right : Pieces (RowsAt M (i+m)) :=
    pieces_iff.mpr (fun c hc hb k hk =>
      ⟨h.out _ (mem_children hk).2 ((rank.2.2 bot _ hc hb _ hk).trans sm),o_psi_form h.cons (mem_children hk).2⟩)
  rw [subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) (i:=x)
    (by rw [par_take _ _ _ (by omega)];exact par1_of_child (mem_children_iff.mp f.left).2 (by omega))
    (lv.ot_v _ ((mem_children f.left).1.trans hl)) left,
    subscript h.cons ri pos bot hp ot right]
  exact (add_le_add_right _ ot left.ot base).trans
    (add_le_add_left _ (f.source_weight before il map H hv h bal pos bot sm le))

set_option maxHeartbeats 850000 in
theorem balanced_source (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (f : Broad.LowFrame M p n rk (d+s) (d+t+1) a (r+1) u z')
    (le : m ≤ z')
    (ch : i+z' ∈ children M i) (sm : rk false (i+z') < rk true n) :
    (valuation (M.take (d+t+1))).v (d+s+z') ≤ (valuation M).v (i+z') := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.len
  have := v.long
  have := f.inside
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have il : i+u < M.length := by omega
  have pre : d+s < i := by omega
  have rank := (last.path.move last.toVisit).rank
  have hr := rank.trans_lt ctx.small
  have prior : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le rank)
  have bal := balance_bumps H hv h hh ctx rise eq last v hz gap slot sharp f le
  have shape := f.shallow H hv h hh slot le hr (fun g' lt sm => sharp g' lt ((sm.trans f.small).trans_le rank)) bal
  have depth := shape.depth H.std f.left v.finish.depth gap
  have up := (f.source.high _ f.left (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp f.left).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+z' < d+s+u) (mem_children f.left).1 (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← (read_prefix H.std hv (by omega : d+s+z' < d+t+1) (mem_children f.left).1 f.size.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))),← eq] at root
  obtain ⟨_,q,hq,map⟩ := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path v.start il.le v.long root
  rw [show q = i-(d+s) by omega] at map
  apply f.lower_source H hv h pre il map bal ch v.source sm
    (eq.symm.trans_le (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1)
  intro e he j' hj
  have := (mem_children he).1
  have := (mem_children hj).1
  have := (mem_children hj).2
  rw [List.length_take] at this
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ j')
  obtain ⟨under,mem⟩ := f.source_child pre il map H.std hv he hj
  have ⟨high,top⟩ := v.source.high _ ch (by omega)
  have sub := (((h.rank _ (mem_children ch).2).2.2 (by omega)).2.2 (by omega)
    _ under.1 under.2 _ mem).trans sm
  rw [show d+s+l+(i-(d+s)) = i+l by omega] at sub ⊢
  have rev := ((bal.closed _ he).2 _ hj).symm
  have old := prior_le H.std hv (by omega : d+s+l < d+s+u) f.len.le f.size
  rcases old.lt_or_eq with lt|same
  · have span := f.span_of H hv h slot le he hj (lt.trans_eq rev) rev.le
    have closed := span.closed H hv h ctx rise eq last v hz gap slot sharp
    rw [rev,show d+s+l+(a-(d+s)) = a+l by omega]
    exact closed.shallow_le H hv h hh last v gap depth sub hr prior
  have ng : ¬ TRIO.le1 (M.take (d+s+u)) (d+s) (d+s+l) := by
    have low := (f.under H.std hv he).1
    rw [children_take,List.mem_filter] at hj
    rw [take_guard (by omega) (by omega)]
    exact unguarded (by omega) ((front_of H.std low.1 low.2 hj.1).2.trans f.ceiling) (.refl _)
  have e' := (map.low _ (by omega) (by rw [List.length_take];omega) ng).1
  rw [show d+s+l+(i-(d+s)) = i+l by omega,same] at e'
  have := H.len
  exact e'.symm.trans_le ((prior_le H.std hv (by omega : i+l < i+u) (by omega : i+u ≤ p) (by omega)).trans
    ((grow H h hh (by omega : i+l < p)).1 sub))


#print axioms Broad.LowFrame.lower_source
#print axioms balanced_source
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
