import Inverse.VaultReturnNextTerm

/-! # Rule out every change of the subscript, including runs of upgrades -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T}
theorem IndexTrail.triple (tr : IndexTrail M x b i a m j) (lt : m < j) :
    Triple M (a+m) := by
  cases tr with
  | last => omega
  | more _ _ _ f _ => exact f

theorem OldSlot.opened (hs : standard M) (hv : Prior M)
    (slot : OldSlot M x b i k a u m E) (lt : m < j)
    (f : FirstZero M x (x+j) (x+u)) : Opened M x (x+j) (x+u) := by
  refine ⟨f.child,f.old,f.high,f.bot,?_,?_⟩
  · obtain ⟨A,ea⟩ := slot.left
    have ord := cl_sorted (M.take (x+u)) x
    rw [ea] at ord ⊢
    intro mem
    have he := (List.mem_append.mp mem).resolve_right (by simp;omega)
    have := (List.pairwise_append.mp ord).2.2 _ he _ List.mem_cons_self
    omega
  rw [leaf_slot hs hv f.child f.high f.leaf.1 f.leaf.2.1]
  simp

set_option maxHeartbeats 950000 in
theorem OldSlot.no_index (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (empty : CL (M.take (a+u)) (a+m) = []) : False := by
  obtain ⟨l,le,f⟩ := index_trail H hv ht h hh ctx rise eq last v hz gap slot sharp empty
  have leaf := f.leaf H hv h hh ctx last v gap slot empty
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  apply VisiblePair.impossible H hv ht h hh ctx rise eq last v hz gap (m:=l)
  have visible := f.visible H hv h hh hr leaf
  rcases le.eq_or_lt with rfl|lt
  · exact visible slot.second (slot.term.symm.trans_le slot.high)
  have frame := f.frame
  have := gap.size
  have := frame.inside
  have := last.heart.before
  have triple := f.trail.triple lt
  have same : (valuation M).o (i+m) = (valuation M).o (a+m) := by
    apply (slot.sub.trans slot.high).antisymm
    by_contra! gain
    rw [(output h hh (by omega) ((rank_at_child h slot.first).trans (last.path.rank.trans_lt ctx.small))).1,
      (output h hh (by omega) ((rank_at_child h slot.second).trans hr)).1,triple.empty H.std,
      ← f.trail.bound.eq] at gain
    rcases psi_lt_psi_z_iff.mp gain with low|⟨_,low⟩
    · exact low.not_ge f.trail.bound.le
    exact (z_le _).not_gt low
  have opening := slot.opened H.std hv lt (f.zero_left H.std hv leaf)
  obtain ⟨e,T',he,big,ord⟩ := slot.next_large H hv last v gap frame.size opening same
  have mem : e ∈ CL M a := by simp [he]
  have prev : Before M p rk (rk true a) := fun nn h' => ctx.prior nn (h'.trans_le path.rank)
  obtain ⟨high,top⟩ := large_shape H h hh prev hr last.size last.heart.bottom mem big
  obtain ⟨child,hidden⟩ := v.finish.hidden H.std hv opening
  have late := first_new H.std hv child (by omega : a+l < a+u) gap.size.le le_rfl
    (by rw [List.take_length];exact he : CL (M.take M.length) a = CL (M.take (a+u)) a ++ e::T')
  have ch := cl_mem_children mem
  have col' := t_child_col (sInvXJ_std H.std.1 H.std.2).1 (mem_children_iff.mp ch).2
    (mem_children ch).2 top high child late
  have mid := (frame.target.high _ child (by omega)).1
  have sub := frame.toIndexSlot.equal H.std hv h hr frame.source frame.target frame.len frame.size
    gap.size frame.base f.balance
  have above := (opening.above H.std hv v.len frame.size).trans_le ord
  rw [sub] at above
  have ident := first_at_full H hv h hh hr ctx.lower path.rank child mid (by omega) gap.size hidden
    (frame.small.trans hr) he col' above
  subst e
  exact visible mem ord

def HighCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 → False

theorem complete_of_high_cases (remaining : HighCases) : Complete := by
  apply Broad.complete_of_old_term
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v old
  obtain ⟨m,E,slot⟩ := Broad.OldTerm.align H hv h hh ctx eq last v old
  have gap := old.gap
  by_cases empty : CL (M.take (a+u)) (a+m) = []
  · exact slot.no_index H hv ht h hh ctx rise eq last v hz gap sharp empty
  have st := Broad.OldSlot.stable H hv h hh ctx rise eq last v hz gap slot empty
  have frame := Broad.StableSlot.frame H hv ht h hh ctx rise eq last v hz gap slot st
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨l,D,F,tail⟩ := frame.tail H hv h hr slot.inc hh
  have change := Broad.StableSlot.active H hv ht h hh ctx rise eq last v hz gap slot st frame tail
  have cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F := ⟨st,frame,tail,change⟩
  by_cases low : entry M 1 (d+s+l) ≤ entry M 1 (d+s)
  · have span := tail.span H hv h frame slot low change
    exact cnt.not_closed H hv ht h hh ctx rise eq last v hz gap slot
      (span.closed H hv h ctx rise eq last v hz gap slot sharp)
  apply remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt
  obtain ⟨A,ea,_⟩ := tail.old
  have := slot.inside
  have := v.len
  obtain ⟨mid,top⟩ := frame.source.high _ frame.left (by omega)
  obtain ⟨child,_,_⟩ := old_zero H.std top
    (show d+s+l ∈ CL (M.take (d+s+u)) (d+s+m) by simp [ea])
  have := H.inv.z1c _ _ top child
  omega

#print axioms OldSlot.no_index
#print axioms complete_of_high_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
