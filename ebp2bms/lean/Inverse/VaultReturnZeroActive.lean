import Inverse.VaultReturnPastGuard

/-! # Every node of the bottom-zero comparison path contains the first differing column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroTrack.suffix (pt : ZeroTrack M rk x b i a u m z')
    (gap : HeartGap M x a r u) (on : Anc0 M (x+m) (x+u)) (le : z' ≤ q) (old : q < u) :
    Anc0 M (x+z') (x+q) ∧ Anc0 M (a+z') (a+q) := by
  have := pt.path.le
  have sub := (gap.same.ancestor old.le (by omega : m ≤ q) (gap.same.depth old)).mp
    (anc_between on _ (by omega) (by omega))
  have path := pt.suffixPath _ (by omega) (by omega) sub
  exact ⟨(gap.same.ancestor old.le le (gap.same.depth old)).mpr path,path⟩

theorem PastNode.terminal (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (on : Anc0 M (d+s+m) (d+s+u))
    (pt : PastNode M (d+s) u m q) (bot : entry M 2 (d+s+q) = 0)
    (lt : PastStrict M (d+s) (d+t+1) a q false)
    (rank : rk false (a+q) < rk true a) (end' : u = q+1)
    (guard : ∀ e p', upg M (a+q) = some e → par M 1 (a+q) = some p' → p' ≤ a) :
    False := by
  have f := cnt.frame
  have := pt.old
  have := pt.path.le
  have := slot.pos
  have := f.len
  have := f.size
  have := gap.size
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have zero : entry M 2 (a+q) = 0 := (e2_of_col (gap.same _ pt.old)).trans bot
  have growth := pt.growth f bound (rank.trans hr) lt
  have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := growth.gain
  cases jump : upg M (a+q) with
  | none => exact gain.ne (plain H.std hv gap.size.le (by omega) zero jump).symm
  | some e =>
    obtain ⟨p',hp,_⟩ := upg_spec jump
    rcases (guard _ _ jump hp).lt_or_eq with below|equal
    · obtain ⟨low,strict⟩ := pt.low_strict H hv h hh f bound hr end' bot lt
        (f.external_low (by omega) pt.old hp below)
      exact strict.ne (low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp pt.path).tie
    subst p'
    have ex : ExitPoint M (d+s) (d+s+m) (d+s+q) := ⟨f.left,pt.path,
      gap.same.pull_parent H.std pt.old (by omega) gap.size.le (m:=0) hp,bot⟩
    obtain ⟨mid,top⟩ := f.source.high _ f.left (by omega)
    have base := (ctx.window.same s ctx.within).2.2.trans rise.bottom
    have read := left_jump H.std hv f.size (by omega)
      (ex.jump H.std base mid top (by omega) (by rw [end'] at on;exact on))
    have other := ex.copy H.std gap.same pt.old (by omega) gap.size.le
    have prev : Before M p rk (rk true a) := fun nn sm => ctx.prior nn (sm.trans_le path.rank)
    have hi := other.upper H hv ht h hh prev hr last.heart.bottom f.right
      (f.target.high _ other.child (by omega)).1 (by omega)
      (pt.rank H.std hv h.rank gap.same gap.size.le f.right bot)
    exact (show (valuation (M.take (d+t+1))).v (d+s+q) < (valuation M).v (a+q) from lt).not_ge
      (hi.trans_eq (cnt.stable.target.trans read.symm))


set_option maxHeartbeats 800000 in
theorem ZeroNode.active (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z') :
    Anc0 M (d+s+z') (d+s+u) := by
  by_contra off
  have f := cnt.frame
  have := cur.old
  have := f.len
  have := f.size
  have := gap.size
  have := slot.pos
  have := cur.path.le
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have start : PastNode M (d+s) u m z' := by
    refine ⟨cur.path,cur.old,off,?_⟩
    intro j _ e
    have top : entry (M.take (d+s+u)) 2 (d+s+z') = 1 := e2_of_col e
    rw [entry_take M 2 (by omega),cur.left.here] at top
    contradiction
  have diff : PastStrict M (d+s) (d+t+1) a z' true := cur.high.lt_of_ne (fun eq =>
    cur.fail ⟨off,eq,fun neg => (neg on).elim⟩)
  obtain ⟨q,pt,bot,lt,rank,end'⟩ := start.seek H hv h hh f bound hr le_rfl (by
    intro q le old _ ha
    exact off ((cur.toZeroTrack.suffix gap on le old).1.trans ha)) diff cur.smaller
  have := pt.old
  have := pt.path.le
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have sub := (cur.toZeroTrack.suffix gap on (by omega : z' ≤ q) pt.old).2
  have no : ¬ Anc0 M (a+z') (a+q+1) := by
    intro bad
    apply off
    apply high_ancestor gap cur.old
    rwa [end']
  exact pt.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
    (fun _ _ jump hp => cur.right.end_parent H.std sub no (by omega) jump hp)


#print axioms ZeroNode.active
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
