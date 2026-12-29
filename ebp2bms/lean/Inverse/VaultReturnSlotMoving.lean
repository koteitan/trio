import Inverse.VaultReturnSlotFloor

/-! # A root reference cannot move past the target at a stable counted slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


set_option maxHeartbeats 900000 in
theorem CountedSpan.no_moving (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (ex : BranchExit (M.take (d+s+u)) (d+s) (d+s+m) (d+s+q))
    (move : shf ((valuation (M.take (d+t+1))).v (d+s)) ((valuation M).v a)
      ((valuation (M.take (d+s+u))).v (d+s+q)) ≠ (valuation (M.take (d+s+u))).v (d+s+q))
    (big : (valuation (M.take (d+t+1))).v (d+s+q) ≤
      shf ((valuation (M.take (d+t+1))).v (d+s)) ((valuation M).v a)
        ((valuation (M.take (d+s+u))).v (d+s+q))) : False := by
  obtain ⟨mq,qu,path,par,bot,_⟩ := ex.span
  have pt : ExitPoint M (d+s) (d+s+m) (d+s+q) := ⟨slot.left_child,path,par,bot⟩
  have f := cnt.frame
  have st := cnt.stable
  have g := ctx.window
  have := v.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pt.path.le
  have := (mem_children pt.child).1
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have sm := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have old : q < u := by omega
  have oi := h.sub _ (last.heart.before.trans last.size) ((h.rank _ (last.heart.before.trans last.size)).1.trans hr)
  have oa := h.sub _ last.size ((h.rank _ last.size).1.trans sm)
  have all := last.path.move last.toVisit
  have abs := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  have ab := (all.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at ab
  have floor := cnt.source_floor H hv ht h hh ctx last v gap slot pt old
  have hi : (valuation M).v a < (valuation (M.take (d+t+1))).v (d+s+q) := by
    by_contra! le
    rcases slot.split H.std hv last v f.size with small|⟨e,he,late,gt⟩
    · obtain ⟨ch,jump⟩ := pt.exit H.std hv zero f.source (by omega) f.size (le.trans_lt st.above)
      exact (cnt.exit_strict H hv h hh ctx rise eq last v gap slot pt old small ch jump).not_ge (le.trans floor)
    exact gt.not_ge ((pt.later H hv ht zero f.source (by omega) f.size (le.trans_lt st.above) he late).trans le)
  have moving : MovingExit M (d+s) (d+t+1) (d+s+u) (d+s+m) (d+s+q) ((valuation M).v a) :=
    ⟨ex,hi,move,big⟩
  rcases slot.split H.std hv last v f.size with small|⟨e,he,late,gt⟩
  case inr => exact moving.impossible H hv ht zero f.source v.len f.size oa f.lt ab he late gt
  obtain ⟨tr,ch,jump⟩ := moving.step H.std hv zero f.source v.len f.size oa f.lt ab
  have := tr.size
  rw [List.length_take] at this
  have before : q+1 < u := by omega
  have low := cnt.exit_strict H hv h hh ctx rise eq last v gap slot pt old small ch jump
  have other := pt.copy H.std v.start old (by omega) il.le
  have peer := (v.start.child_iff H.std (by omega) il.le before).mp ch
  obtain ⟨mid,top⟩ := v.source.high _ peer (by omega)
  have jmp := other.forward H.std last.heart.zero peer mid top
  have ru := other.rank H.std hv h.rank (by omega) slot.first
  have pos : entry M 1 (i+q) ≠ 0 := by have := par1_entry_lt other.par;omega
  have hl : i+q < M.length := by omega
  have smaller := (((h.rank _ hl).2.2 pos).2.1 other.bot _ jmp).trans ru
  have ck : i+q+1 ≤ k := by
    by_contra! le
    exact not_anc_sib other.child (cl_mem_children last.child) st.before.ne
      (anc_between other.path k st.before.le (by omega))
  have gd := le1_par1_up (le1_self (by omega)) par (by omega : d+s+q < M.length)
  have oldSt := Sibling.take (i:=d+s+u) H.std
  have valid := (hv _ (by omega : d+s+u < M.length)).1.1
  have upper := guard_high oldSt valid ((take_guard (by omega) qu).mpr gd) (by omega)
  have md := (f.source.high _ pt.child (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp pt.child).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children pt.child).1 (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children pt.child).1 f.size.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp)),← eq] at root
  rw [root] at upper
  have := g.before
  have := g.size
  have hy : j+s < M.length := by omega
  have ov := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have bound : (valuation (M.take (d+t+1))).v (d+s+q) ≤
      shf ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+q)) := by
    rw [Broad.Chase.index H.std hv h g rise ctx.small last.path v.start il.le v.long old gd upper.le,
      join_shf ov oi abs.2.1 (valid.ot_v _ ex.size),eq]
    exact big
  rw [upgraded h hl (ru.trans hr) pos other.bot jmp] at low
  rw [left_jump H.std hv il (by omega : i+q+1 < i+u) jmp] at bound
  rw [left_jump H.std hv f.size (by omega : d+s+q+1 < d+t+1) jump] at low hi bound
  have run : TripleRun M rk (d+s) (d+t+1) i k a u (q+1) :=
    ⟨ch,peer,before,fun e => e.before_counted H.std last.child ck jmp hl,smaller,low,hi,bound⟩
  rw [eq] at abs
  exact run.impossible H hv ht h hh (fun nn lt => ctx.prior nn (lt.trans_le last.path.rank))
    hr last v f.source zero f.size abs.2.1 abs.2.2 ab


#print axioms CountedSpan.no_moving
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
