import Inverse.VaultReturnInnerTarget

/-! # Exclude a fresh term at any guarded inner cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem Chase.open_before (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (long : 1 < u) (old : u < t)
    (path : Chase M rk y B i L)
    (replay : y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v)
    (op : Opened M y (y+m) (y+u))
    (mid : entry M 1 (y+u) = entry M 1 y + 1)
    (eq : (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m))
    (lt : (valuation M).v i < (valuation (M.take b)).v (x+m)) :
    Opened M i (i+m) (i+u) ∧ entry M 1 (i+u) = entry M 1 i+1 ∧ i+u < M.length ∧
    (CL (M.take (i+u)) i).length = (CL (M.take (x+u)) x).length ∧
    (valuation (M.take b)).v (x+m) ≤ (valuation (M.take (i+u))).v (i+m) := by
  have := start.before
  have := start.rightLen
  have key := (start.rows u long old.le).keys x le_rfl (by omega)
  rw [show x+(y-x)=y by omega] at key
  have count := congrArg List.length key
  rw [List.length_map] at count
  rcases replay with rfl|⟨r,v,f,le⟩
  · exact ⟨op,mid,by omega,count,eq.ge⟩
  obtain ⟨hit,shift⟩ := f.match_open hs hv op le mid
  have := f.size
  have := (mem_children op.child).1
  have := op.high
  have := op.old
  have len := congrArg List.length (f.rows u (by omega) le.le)
  simp only [Divergence.kids,List.length_map] at len
  refine ⟨hit,shift,by omega,len.trans count,?_⟩
  have hi : i < M.length := by omega
  have hy : y < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans (path.rank.trans_lt small))
  have base := h.sub _ hy ((h.rank _ hy).1.trans small)
  obtain ⟨_,δ,ed,map⟩ := path.root_map hs hv h (by omega) small (r:=r)
    (fun _ h' => f.same _ (lt_trans h' le)) (by omega) long (start.root hs hv long old.le)
  have guard := le1_par1_up (le1_self hy)
    (par1_of_child (mem_children_iff.mp op.child).2 (by omega)) (mem_children op.child).2
  have copy := (map.high (y+m) (by omega) (by rw [List.length_take];omega)
    ((take_guard (by omega) (by omega)).mpr guard)).2
  rw [show y+m+δ=i+m by omega,eq] at copy
  have := start.len
  have valid := (hv _ start.size).1.1.ot_v (x+m) (by rw [List.length_take];omega)
  rw [copy]
  exact le_shf_self base ot f.ge valid (f.ge.trans lt.le)

set_option maxHeartbeats 900000 in
theorem InnerNew.impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : GuardedEnd M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (lower : Broad.BelowRank M rk (rk true y))
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    {s : Nat} (rep : InnerReplay M y i a r s) (cut : u = min t s) (nw : InnerNew M a u P w) : False := by
  have len : u ≤ t := by omega
  have gap : LayerGap M x a u := by
    rw [cut]
    exact start.gap.fit rep.final.toFit (by rw [← cut];exact nw.size)
  have := start.before
  have := start.rightLen
  have := start.len
  have := start.size
  have hy : y < M.length := by omega
  obtain ⟨c,m,o⟩ := nw.opened H hv h hh prev small start len front last v gap
  obtain ⟨_,f⟩ := o.pair H hv h hh prev small start len front last v lower nw.size nw.win
  obtain ⟨_,peer,_⟩ := o.index H hv h hh prev small start len front last v nw.win
  obtain ⟨S,_,same⟩ := o.slot
  obtain ⟨old,us,op,mid,up,dep⟩ := f.inner_drop H hv h hh prev small start end' last rep cut v.long gap same
  have all := last.path.move last.toVisit
  have prior : Before M p rk (rk true a) := fun nn lt => prev nn (lt.trans_le all.rank)
  have hr := all.rank.trans_lt small
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨leaf,bot,_⟩ := op.leaf H.std (by omega)
  have left : entry M 0 (y+u) = entry M 0 y + 2 := by
    rw [X.r0p _ _ (mem_children_iff.mp leaf).2,X.r0p _ _ (mem_children_iff.mp op.child).2]
  have fit : Fit M y a (r+1) u := by rw [us];exact rep.final.toFit
  obtain ⟨i',k',a',q,D',P',w',path,step,tail,replay,bound⟩ :=
    all.inner_origin H.std hv h hy small left mid bot fit nw.size dep up
  have sm := path.rank.trans_lt small
  have sm' := step.smaller.trans sm
  have before : Before M p rk (rk true i') := fun nn h' => prev nn (h'.trans_le path.rank)
  have pre : Before M p rk (rk true a') := fun nn h' => before nn (h'.trans step.smaller)
  obtain ⟨e,he,em,ev⟩ := tail.guard_from (le1_self step.size)
  have le := (f.layer_bound H hv h hh prior hr gap (by omega) start.size same he
    (bound.trans_eq em.symm)).trans_eq ev
  have sub := (tail.absorbs H h hh pre sm' step.next.bottom).2.1.trans_lt f.bound
  obtain ⟨e',R',er⟩ := o.prefix H.std hv h small start last v nw.win
  obtain ⟨U,eu⟩ := tail.sublist
  rw [er,List.append_assoc,List.cons_append] at eu
  obtain ⟨A,ea⟩ := (path.move step).sublist
  have tall := high w' (by rw [ea];simp)
  obtain ⟨W,eq,ge⟩ := tall
  have strong : succ ((valuation (M.take b)).v x) < lev w' := by
    rw [start.same,eq,← add_one_eq_succ (h.sub _ hy ((h.rank _ hy).1.trans small))]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le ge)
  have mid' : entry M 1 (x+u) = entry M 1 x+1 := by
    have := start.layer.weak 0 u old (anc_between start.active (x+u) (by omega) (by omega))
    simp only [Nat.add_zero] at this
    have := (f.left.leaf H.std (by omega)).2.2
    have := f.left.high
    omega
  rw [ea,List.append_assoc] at front
  obtain ⟨head,target⟩ := f.left.inner_target H hv ht start.zero mid'
    (anc_between start.active _ (by omega) (by omega)) safe start.mem (by omega) start.size
    le sub front strong (step.tall _ (by simp : w' ∈ P' ++ [w'])).2.above eu
  obtain ⟨opening,shift,room,count,base⟩ := path.open_before H.std hv h small start v.long old
    replay op mid peer (step.ge.trans_lt sub)
  exact step.conflict H hv ht h hh before sm opening room shift
    (by rw [head,Divergence.kids,List.length_map,count]) sub le target base



def InnerAlternatives (M : Mat) (x b y i k a u : Nat) (P : List T) (w : T) : Prop :=
  BeforeCut M i k a u P w ∨
    LayerGap M x a u ∧ InnerOld M a u P w ∧
      ∃ m E, InnerSlot M x b y i k a u m E ∧
        (CL (M.take (a+u)) (a+m) = [] ∨
          StableSlot M x b i k a u m ∧
          (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m))

theorem InnerEnd.alternatives (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : GuardedEnd M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (lower : Broad.BelowRank M rk (rk true y))
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    {s : Nat} (rep : InnerReplay M y i a r s) (cut : u = min t s) (alt : InnerCut M i k a u P w) :
    InnerAlternatives M x b y i k a u P w := by
  rcases alt with before|nw|old
  · exact .inl before
  · exact (nw.impossible H hv ht safe h hh prev small start end' front high lower last v rep cut).elim
  have len : u ≤ t := by omega
  obtain ⟨m,e,slot⟩ := old.align H hv h hh small start.toInnerWindow len front last v
  have gap : LayerGap M x a u := by
    rw [cut]
    exact start.gap.fit rep.final.toFit (by rw [← cut];exact old.size)
  refine .inr ⟨gap,old,m,e,slot,?_⟩
  by_cases nil : CL (M.take (a+u)) (a+m) = []
  · exact .inl nil
  exact .inr (slot.stable H hv h hh prev small start.toInnerWindow len last v old.size nil)

def InnerSlotCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ x b y t, Before M p rk (rk true y) → rk true y < rk true n →
    Broad.BelowRank M rk (rk true y) → Broad.Sharp M rk (rk true y) →
    StrictWindow M x b y t → GuardedEnd M x b y t →
  ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e → succ ((valuation M).v y) < lev e →
  ∀ i k a L P w, LastRise M rk y (Q ++ [e]) i k a L P w →
  ∀ r s, InnerReplay M y i a r s → ∀ u, u = min t s → InnerEnd M y i a r u P →
    InnerAlternatives M x b y i k a u P w → False

theorem complete_of_inner_slots (solve : InnerSlotCases) : Complete := by
  apply complete_of_inner_cut
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur stop win Q e pivot gt init i' k' a' L' P' w' next r' t' rep h' cut final alt
  have path := last.path.move last.toVisit
  have prev := cur.smaller.trans_le path.rank
  have prior : Before M p rk (rk true (a+z')) := fun nn sm => ctx.prior nn (sm.trans prev)
  have lower : Broad.BelowRank M rk (rk true (a+z')) := by
    intro d j t g out s hs hr
    exact ctx.lower g out s hs (hr.trans prev)
  have strict : Broad.Sharp M rk (rk true (a+z')) := by
    intro d j t s g hs hr
    exact sharp g hs (hr.trans prev)
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have copies := cnt.copies H hv h ctx rise eq last
  have ab := (path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at ab
  have start := cur.strict_window H.std hv cnt bound copies ab init
  have guard := cur.end_guard H hv ht h hh ctx rise eq last v gap slot cnt
  obtain ⟨R,front⟩ := pivot.front
  have sm := prev.trans ctx.small
  exact solve M p H hv ht safe rk n h hh _ _ _ _ prior sm lower strict start guard Q e pivot gt
    i' k' a' L' P' w' next r' t' rep h' cut final
    (final.alternatives H hv ht safe h hh prior sm start guard front pivot.high lower next rep cut alt)

#print axioms complete_of_inner_slots
#print axioms InnerEnd.alternatives
#print axioms InnerNew.impossible
#print axioms Chase.open_before
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
