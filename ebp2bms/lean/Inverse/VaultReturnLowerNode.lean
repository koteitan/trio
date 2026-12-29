import Inverse.VaultReturnLowerChoice

/-! # Resume the zero descent after a decrease in the middle entry -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

theorem parent_of_path (path : Anc0 M i j) (lt : i < j) (hl : j < M.length) :
    ∃ k, j ∈ children M k := by
  cases path with
  | refl => omega
  | step hp _ => exact ⟨_,mem_children_iff.mpr ⟨hl,hp⟩⟩

set_option maxHeartbeats 1200000 in
theorem AllRaised.lower_node (H : Data M p) (hv : Prior M)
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
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (step : LowerChoice M (d+s) (d+t+1) i a u z' e) :
    ZeroNode M rk (d+s) (d+t+1) i a u m l e := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := f.before
  have := slot.pos
  have := cur.path.le
  have := step.late
  have := step.old
  have path := cur.path.trans step.left.path
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have nb : TNB (M.take (d+s+u)) (d+s+e) := by
    intro j _ eq'
    have top : entry (M.take (d+s+u)) 2 (d+s+e) = 1 := e2_of_col eq'
    rw [entry_take M 2 (by omega),step.bot] at top;contradiction
  have low := (bound _ path (by omega) nb).1.upper
  rw [show d+s+e+(a-(d+s))=a+e by omega] at low
  have rbot := (e2_of_col (gap.same e step.old)).trans step.bot
  have ibot := (e2_of_col (v.start e step.old)).trans step.bot
  have small := bottom_rank H.std hv h.rank slot.second
    ((gap.same.ancestor step.old.le (by omega : m ≤ e) (gap.same.depth step.old)).mp path)
    step.right.size rbot
  have rank := bottom_rank H.std hv h.rank slot.first
    ((v.start.ancestor step.old.le (by omega : m ≤ e) (v.start.depth step.old)).mp path)
    step.source.size ibot
  have motion := step.motion.imp_right (fun strict => low.trans_lt strict)
  have suf : ∀ j, a+e ≤ j → j < a+u → Anc0 M (a+e) j := by
    rcases motion with ha|gain
    · intro j lo hi
      rw [show j=a+(j-a) by omega]
      exact (gap.same.ancestor (by omega) (by omega : e ≤ j-a)
        (gap.same.depth (by omega : j-a < u))).mp (anc_between ha _ (by omega) (by omega))
    exact step.suffix gain
  have fail : ¬ LevelEnd M rk (d+s) (d+t+1) i a u m e := by
    intro end'
    exact (step.motion.resolve_left end'.off).ne end'.tie
  by_cases le : entry M 1 (d+s+e) ≤ entry M 1 (d+s)
  · have span : LowSpan M rk (d+s) (d+t+1) a u e :=
      ⟨by omega,step.old,suf _ (by omega) (by omega),le,rbot,small,motion,step.rev⟩
    exact (fail (span.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp path)).elim
  have up := lt_of_not_ge le
  have left := step.left.zero cur.left step.bot up
  have ma := gap.same.middle step.old
  have mi := v.start.middle step.old
  rw [if_pos left.guard] at ma mi
  have := gap.same.base gap.pos (by omega)
  have := v.start.base gap.pos (by omega)
  obtain ⟨z,hz'⟩ := parent_of_path step.left.path (by omega) step.left.size
  obtain ⟨z'',hz''⟩ := parent_of_path step.right.path (by omega) step.right.size
  refine ⟨⟨path,step.old,small,rank,fun j lo hi _ => suf j lo hi,low,step.rev,motion,left,
    step.right.zero cur.right rbot (by omega),step.source.zero cur.source ibot (by omega),
    ⟨_,zero_take hz' step.bot (by omega)⟩,⟨_,zero_take hz'' rbot (by omega)⟩⟩,
    cur.under.trans step.left.path,?_,fail⟩
  intro deep
  exact ⟨cur.target.lower H.std step.left step.right step.bot rbot deep (by omega) (by omega) f.size,
    cur.origin.lower H.std step.left step.source step.bot ibot deep (by omega) (by omega) f.size⟩


#print axioms AllRaised.lower_node
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
