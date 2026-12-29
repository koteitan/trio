import Inverse.VaultReturnCopyRow

/-! # A direct difference forces a strict gain at the last old slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P B R : List T} {V w E : T}

theorem HighLoss.cancel (h : HighLoss V (B ++ L) (B ++ R)) : HighLoss V L R := by
  induction B with
  | nil => exact h
  | cons x B ih =>
    simp only [List.cons_append] at h
    cases h with
    | greater _ lt => exact (lt_irrefl _ lt).elim
    | skip tail => exact ih tail

theorem OldSlot.direct_gain (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (last : LastRise M rk y (kids (M.take b) x) i k a L P w)
    (v : FinalReplay M x y b i a r u P)
    (gap : HeartGap M x a (r+1) u) (slot : OldSlot M x b i k a u m E)
    (child : x+u ∈ children M x) (hl : b < M.length)
    (br : HighBranch M x (b-1))
    (sm : rk true a < rk true n) (prev : Before M p rk (rk true a)) :
    (valuation M).o (i+m) < (valuation M).o (a+m) := by
  have := v.len
  have := v.long
  have := gap.size
  have := last.heart.before
  obtain ⟨D,ed⟩ := slot.source
  obtain ⟨C,ec⟩ := slot.right
  obtain ⟨S,es,_,_⟩ := extend H.std hv (by omega : i+u ≤ M.length) ed
  obtain ⟨T',et,_,_⟩ := extend H.std hv gap.size.le ec
  have len := congrArg List.length (v.prior u (by omega) le_rfl)
  have len' := congrArg List.length (v.finish.rows u (by omega) le_rfl)
  simp only [Divergence.kids,ed,ec,List.length_map,List.length_append,List.length_singleton] at len len'
  have count : D.length = C.length := by omega
  have bound := v.bound
  rw [Divergence.kids,List.length_map] at bound
  have le : C.length ≤ P.length := by omega
  have fro := v.finish.frozen H.std hv (by omega : 0 < u) le_rfl v.len.le hl.le
    (by rw [Divergence.kids,List.length_map];omega : C.length < (kids (M.take (x+u)) x).length)
  obtain ⟨Q,full⟩ := (last.path.move last.toVisit).sublist
  have fix := congrArg (List.take C.length) v.fixed
  rw [← List.map_take] at fix
  rw [full,List.append_assoc,List.take_append_of_le_length le,fix,Divergence.kids,et,
    ← List.map_take,List.take_left] at fro
  obtain ⟨z',R,drop,_⟩ := last.drop
  have old := congrArg (List.take D.length) drop
  rw [Divergence.kids,es,← List.map_take,List.take_left,count,List.take_append_of_le_length le] at old
  have loss := last.toCrossing.loss last.lost
  rw [Divergence.kids,Divergence.kids,es,et,List.map_append,List.map_append,old,fro] at loss
  have rest := loss.cancel
  rw [List.map_cons,List.map_cons] at rest
  by_contra! ge
  have eq := (slot.sub.trans slot.high).antisymm ge
  rw [eq] at rest
  have tail : HighLoss ((valuation M).v a) (S.map (valuation M).o) (T'.map (valuation M).o) := by
    cases rest with
    | greater _ gt => exact (lt_irrefl _ gt).elim
    | skip h => exact h
  have row := earlier_row h hh (by omega : a < M.length) sm
  rw [Divergence.kids,et,List.map_append,List.map_cons] at row
  obtain ⟨e,F,head,big⟩ := tail.head (row_append (a:=z) (row_append (a:=z) row).1
    (P:=[(valuation M).o (a+m)]) (R:=T'.map (valuation M).o)).1
  cases T' with
  | nil => simp at head
  | cons j J =>
    have mem : j ∈ CL M a := by simp [et]
    have fresh : j ∉ CL (M.take (a+u)) a := by
      have ord := cl_sorted M a
      rw [et,← List.singleton_append (x:=a+m),← List.append_assoc,← ec] at ord
      exact fun h' => lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ h' _ List.mem_cons_self)
    rw [List.map_cons] at head
    rw [← (List.cons.inj head).1] at big
    obtain ⟨d,hd,lt,ha,_⟩ := new_deep H hv h hh prev sm last.heart.bottom
      v.finish.toFit gap br (by omega) mem fresh big
    exact not_anc_sib hd child lt.ne ha



variable {D F : List Nat} {l : Nat}

theorem StableTail.closed_eq (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (f : StableFrame M x b a r u m)
    (tail : StableTail M x b a u m l [] [])
    (sub : (valuation M).v (a+m) = (valuation (M.take b)).v (x+m))
    (eq' : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) :
    (valuation M).o (a+m) = (valuation (M.take b)).o (x+m) := by
  have := f.inside
  have := f.before
  have := f.len
  have := f.size
  have al := f.gap.size
  have xm := (mem_children f.left).1
  obtain ⟨A,eq,map,ed,ef⟩ := tail.old
  have sizes (i) (hi : i ∈ CL (M.take (x+u)) (x+m)) : x+m < i ∧ i < x+u := by
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children hi)
    rw [List.length_take] at le
    omega

  have sd := (extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left f.len.le,eq] : CL ((M.take b).take (x+u)) (x+m) = A ++ [x+l])).choose_spec.2.1
  rw [List.take_take,min_eq_left f.len.le] at sd
  have sf' := (extend H.std hv al.le map).choose_spec.2.1
  have first := f.first
  rw [Divergence.kids,Divergence.kids,map,ed,List.map_append,List.map_append,
    List.map_singleton,List.map_cons,sd,List.map_map] at first
  have va := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have vx := (hv _ f.size).1.1.ot_v _ (by rw [List.length_take];omega : x < (M.take b).length)
  have same := map_cancel (le:=first) (by
    intro j hj
    obtain ⟨lt,le⟩ := sizes j (by rw [eq];exact List.mem_append_left _ hj)
    have hl : j < (M.take (x+u)).length := by rw [List.length_take];omega
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 (M.take (x+u)) x j
    · rw [(f.link.high _ (by omega) hl g).1]
      exact le_sh vx va f.lt.le ((hv _ (by omega : x+u < M.length)).1.1.ot_o _ hl)
    exact (f.link.low _ (by omega) hl g).1.ge)

  have st := Sibling.take (i:=b) H.std
  rw [(output h hh (by omega) ((rank_at_child h f.right).trans hr)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    x+m < (M.take b).length),sub,t2B,ef,ed,List.map_append,List.map_append,sf',sd,
    List.map_map,same,List.map_singleton,List.map_singleton,eq']


set_option maxHeartbeats 900000 in
theorem CountedSpan.not_closed (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (z' : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (closed : ClosedSpan M rk (d+s) (d+t+1) a u l) : False := by
  obtain ⟨rfl,rfl⟩ := z'.exhaust H hv ht h hh ctx rise eq last v hz gap slot closed
  have f := z'.frame
  have tail := z'.tail
  have st := z'.stable
  have child := tail.direct H.std f closed rfl
  have path := last.path.move last.toVisit
  have sm := path.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le path.rank)
  have tie := (closed.equal H hv h hh gap f.before (anc0_of_child child) v.len f.size sm.le prev).1
  have lt := slot.direct_gain H hv h hh last v gap child f.size f.source sm prev
  rw [tail.closed_eq H hv h hh sm f st.target tie] at lt
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.len
  have := v.long
  have := slot.inside
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have := closed.late
  have := closed.old
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have hi : i < M.length := by omega
  have start := f.left
  have up := (f.source.high _ start (by omega)).1
  have root := high_read H.std hv (by omega : d+s+u ≤ M.length) v.long
    (first_child rise.child) (by have := (f.source.high _ (first_child rise.child) (by omega)).1;omega)
  rw [← (read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children start).1 f.size.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp start).2 (by omega)))),← eq] at root
  obtain ⟨_,q,hq,map⟩ := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path v.start il.le v.long root
  rw [show q = i-(d+s) by omega] at map
  obtain ⟨A,ea,_,ed,_⟩ := tail.old
  obtain ⟨mid,bot⟩ := v.source.high _ (cl_mem_children slot.first) (by omega)
  have low : entry M 1 (i+l) ≤ entry M 1 i := by
    have ng := unguarded (by omega : d+s < d+s+l) closed.low (.refl _)
    have e := v.start.middle closed.old
    rw [if_neg ng] at e
    have := v.start.base (by omega) (by omega)
    have := closed.low
    omega
  have sub := (rank_at_child h slot.first).trans hr
  have prior : Before M p rk (rk true (i+m)) := fun nn lt =>
    ctx.prior nn ((lt.trans (rank_at_child h slot.first)).trans_le last.path.rank)
  have hy : j+s < M.length := by omega
  apply lt.ne
  apply source_row H hv ht h hh prior sub (by omega) il v.len f.size (cl_mem_children slot.first)
    mid bot low ea ed map (h.sub _ hy ((h.rank _ hy).1.trans ctx.small))
    (h.sub _ hi ((h.rank _ hi).1.trans hr))
    (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1 st.source lt.le
  intro mem
  exact tie.trans_le (closed.source_le H hv h hh last v gap child ((rank_at_child h mem).trans sub) sm prev)

#print axioms CountedSpan.not_closed
#print axioms StableTail.closed_eq
#print axioms OldSlot.direct_gain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
