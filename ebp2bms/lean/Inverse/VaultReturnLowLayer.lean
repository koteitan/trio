import Inverse.VaultReturnLowMany

/-! # A lower link depends only on internal middle parents -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem lower_guard (path : Anc0 M i k) (size : k < M.length)
    (lt : entry M 1 i < entry M 1 k) :
    ∃ j, i ≤ j ∧ j < k ∧ TRIO.le1 M j k := by
  suffices ∀ n, k-i = n → ∃ j, i ≤ j ∧ j < k ∧ TRIO.le1 M j k from this _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro e
    by_cases g : TRIO.le1 M i k
    · exact ⟨i,le_rfl,path.le.lt_of_ne (by rintro rfl;omega),g⟩
    rw [le1_window size path] at g
    push Not at g
    obtain ⟨j,a,b,ne,lo⟩ := g
    have := a.le
    have := b.le
    obtain ⟨q,l,h,f⟩ := ih (k-j) (by omega) b (by omega) rfl
    exact ⟨q,by omega,h,f⟩

theorem lower_iff (path : Anc0 M i k) (size : k < M.length) :
    LowerLink M i k ↔ ∀ j, i ≤ j → j < k → ¬TRIO.le1 M j k := by
  constructor
  · intro f j ij jk gd
    have := (row_one (f.down gd jk.ne)).le
    have := (le1_window size (row_one gd)).mp gd _ (row_one gd) (.refl _) jk.ne'
    have := f.low
    obtain rfl : i = j := by omega
    omega
  intro stop
  have low {j} (a : Anc0 M i j) (b : Anc0 M j k) : entry M 1 k ≤ entry M 1 j := by
    by_contra! lt
    obtain ⟨e,ge,l,g⟩ := lower_guard b size lt
    exact stop _ (a.le.trans ge) l g
  refine ⟨path,size,low (.refl _) path,?_,?_⟩
  · intro q g lt
    apply (le1_window size ((row_one g).trans path)).mpr
    intro j a b ne
    rcases anc0_total path b with f|f
    · exact lt.trans_le (low f b)
    exact (le1_window g.2.1 (row_one g)).mp g _ a f ne
  intro q g ne
  have qk := (row_one g).le.lt_of_ne ne
  have qi := lt_of_not_ge (fun h => stop q h qk g)
  have sub := earlier_path path (row_one g) qi.le
  exact (le1_window (path.le.trans_lt size) sub).mpr
    (fun j a b n => (le1_window size (row_one g)).mp g _ a (b.trans path) n)

theorem Layer.lower (f : Layer M x y t) (old : j < t) (lo : i ≤ j) :
    LowerLink M (x+i) (x+j) ↔ LowerLink M (y+i) (y+j) := by
  have := f.before
  have := f.size
  by_cases path : Anc0 M (x+i) (x+j)
  case neg =>
    exact ⟨fun w => (path w.path).elim,fun w => (path ((f.anc old lo).mpr w.path)).elim⟩
  rw [lower_iff path (by omega),lower_iff ((f.anc old lo).mp path) (by omega)]
  constructor
  · intro stop k a b g
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ k)
    exact stop _ (by omega) (by omega) ((f.guard old (by omega : z ≤ j)).mpr g)
  intro stop k a b g
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  exact stop _ (by omega) (by omega) ((f.guard old (by omega : z ≤ j)).mp g)

def LowBound (M : Mat) (x b y t : Nat) :=
  ∀ l, 0 < l → l < t → LowerLink M x (x+l) → entry M 2 (x+l) = 0 →
    Anc0 M (y+l) (y+t-1) →
    (valuation M).o (y+l) ≤ (valuation (M.take b)).o (x+l) ∧
      (Anc0 M (x+l) (x+t) → (valuation M).o (y+l) < (valuation (M.take b)).o (x+l))



namespace ActivePath

theorem ZeroNode.low_bound (H : Data M p) (hv : Prior M)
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
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z')
    (stop : ∀ e, z' < e → ¬ ZeroNode M rk (d+s) (d+t+1) i a u m l e) :
    LowBound M (d+s+z') (d+t+1) (a+z') (u-z') := by
  intro q pos len left bot suf
  have := cur.old
  have := v.finish.before
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have := ctx.window.before
  rw [Nat.add_assoc (d+s) z' q] at left bot
  rw [Nat.add_assoc,show a+z'+(u-z')=a+u by omega] at suf
  have old : z'+q < u := by omega
  have right := ((gap.same.layer (by omega) (by omega)).lower old
    (show z' ≤ z'+q by omega)).mp left
  have source := ((v.start.layer (by omega) (by omega)).lower old
    (show z' ≤ z'+q by omega)).mp left
  rw [Nat.add_assoc (d+s) z' q,Nat.add_assoc a z' q,show d+s+z'+(u-z')=d+s+u by omega]
  have no : ¬ LowerChoice M (d+s) (d+t+1) i a u z' (z'+q) :=
    fun choice => stop _ choice.late
      (cur.lower_step H hv ht h hh ctx rise eq last v hz gap slot cnt sharp choice)
  have rest : ∀ j, a+(z'+q) ≤ j → j < a+u → Anc0 M (a+(z'+q)) j :=
    fun j l h => anc_between suf _ l (by omega)
  exact ⟨le_of_not_gt fun lt => no ⟨by omega,old,left,right,source,bot,lt.le,.inr lt,fun _ => rest⟩,
    fun on => lt_of_not_ge fun le => no ⟨by omega,old,left,right,source,bot,le,.inl on,fun _ => rest⟩⟩

end ActivePath


theorem bottom_descendant (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (path : Anc0 M c j) (lt : c < j) (size : j < M.length) (bot : entry M 2 j = 0) :
    rk true j < rk true c := by
  have st := Sibling.take (i:=j+1) hs
  have past : EndAt (M.take (j+1)) c j := by
    refine ⟨path.le,fun k lo hi => anc0_to_take (anc_between path _ lo hi) (by omega),?_⟩
    exact not_anc_out (by rw [List.length_take];omega)
      (by have := path.le;rw [List.length_take];omega)
  have zero : entry (M.take (j+1)) 2 j = 0 := by rw [entry_take _ _ (by omega),bot]
  rcases colReach_of_endAt (sInvXJ_std st.1 st.2).1 past (by rw [List.length_take];omega)
    with h|⟨_,_,_,eq,_⟩
  · have step := bottom_path h zero
    have rk' := prefix_rk hs hv hr size
    cases step with
    | refl => exact (lt.ne rfl).elim
    | tail prev e => exact (decreases rk' e).trans_le (path_rank rk' prev)
  have := e2_of_col eq
  omega

variable {V U : T}

theorem Chase.low_limit (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ch : Chase M rk i B a L)
    (fit : Fit M i a r s) (zero : entry M 2 i = 0) (bottom : entry M 2 a = 0)
    (sm : rk true i < rk true n) (prev : Before M p rk (rk true i))
    (sharp : Broad.Sharp M rk (rk true i))

    (late : 0 < l) (old : l < s) (link : LowerLink M i (i+l))
    (bot : entry M 2 (i+l) = 0)
    (maps : ∀ t, 1 < t → t ≤ s → BranchStep M i a t V U) :
    (valuation M).o (a+l) ≤ (valuation (M.take (i+s+1))).o (i+l) ∧
    (a+s < M.length → Anc0 M (i+l) (i+s) →
      (valuation M).o (a+l) < (valuation (M.take (i+s+1))).o (i+l)) ∧
    (valuation M).o (a+l) ≤ (valuation M).o (i+l) := by
  have := fit.before
  have := fit.size
  have layer := fit.same.layer fit.before.le fit.size
  have right := (layer.lower old (Nat.zero_le l)).mp link
  have bz := (layer.bot l old).trans bot
  have sub := (bottom_descendant H.std hv h.rank right.path (by omega) right.size bz).trans_le ch.rank
  have lr := (bottom_descendant H.std hv h.rank link.path (by omega) link.size bot).trans sm
  obtain ⟨q,lo,le,end',weak,strict⟩ := ch.low_prefix H hv h hh fit zero bottom sm prev sharp
    right sub lr late old link.low bz maps
  have w := weak.trans (rank_prefix_le H hv h hh lr (by omega) (by omega : i+q+1 ≤ i+s+1) (by omega))
  refine ⟨w,?_,?_⟩
  · intro size act
    have eq := end' (anc_between act _ (by omega) (by omega))
    subst q
    exact strict size act
  have endle := rank_prefix_le H hv h hh lr (by omega : i+l < i+s+1) (by omega : i+s+1 ≤ M.length) le_rfl
  rw [List.take_length] at endle
  exact w.trans endle


set_option maxHeartbeats 600000 in
theorem LowBound.follow (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (sm : rk true y < rk true n)
    (prev : Before M p rk (rk true y)) (sharp : Broad.Sharp M rk (rk true y))
    (start : StrictWindow M x b y t) (low : LowBound M x b y t)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s) (size : a+u < M.length) :
    LowBound M x b a u := by
  intro l pos old left bot suf
  have := start.before
  have := start.rightLen
  have := start.long
  have fit := rep.final.toFit
  have := fit.before
  have := fit.size
  have ch := last.path.move last.toVisit
  have first := last.path.first_child_of_move last.child
  have mid := (start.right.high _ first (by omega)).1
  have right := (start.layer.lower (by omega : l < t) (Nat.zero_le l)).mp left
  have bz := (start.layer.bot _ (by omega : l < t)).trans bot
  have maps (q) (hq : 1 < q) (le : q ≤ s) :
      BranchStep M y a q ((valuation M).v y) ((valuation M).v a) :=
    ch.root_map H.std hv h (by omega) sm (r:=r+1) (fun _ l => fit.same _ (l.trans_le le))
      (by omega) hq (high_read H.std hv (by omega) hq first (by omega))
  obtain ⟨short,strict,all⟩ := ch.low_limit H hv h hh fit start.bot last.heart.bottom sm prev sharp
    pos (by omega) right bz maps
  by_cases le : t ≤ s
  · have eq : u = t := by omega
    clear cut;subst u
    rw [show a+t-1=a+(t-1) by omega] at suf
    have ys := (fit.same.ancestor (by omega) (by omega) (fit.same.depth (by omega : t-1 < s))).mpr suf
    have pr := low _ pos old left bot (by rw [show y+t-1=y+(t-1) by omega];exact ys)
    exact ⟨all.trans pr.1,fun act => all.trans_lt (pr.2 act)⟩
  have eq : u = s := by omega
  clear cut;subst u
  have nb : TNB (M.take (x+(s+1))) (x+l) := by
    intro j _ eq
    have top : entry (M.take (x+(s+1))) 2 (x+l) = 1 := e2_of_col eq
    rw [entry_take M 2 (by omega),bot] at top
    contradiction
  have val := (start.strict (s+1) (by omega) (by omega) _ left.path (by omega) nb).1.upper
  rw [show x+l+(y-x)=y+l by omega,← Nat.add_assoc] at val
  exact ⟨short.trans val,fun act =>
    (strict size ((start.layer.anc (by omega : s < t) old.le).mp act)).trans_le val⟩


def SourceBound (M : Mat) (i a u : Nat) :=
  ∀ l, 0 < l → l < u → LowerLink M i (i+l) → entry M 2 (i+l) = 0 →
    (valuation M).o (a+l) ≤ (valuation M).o (i+l)

theorem LastRise.source_bound (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (sm : rk true y < rk true n)
    (prev : Before M p rk (rk true y)) (sharp : Broad.Sharp M rk (rk true y))
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P) :
    SourceBound M i a u := by
  intro l pos old left bot
  have ch : Chase M rk i L a (P ++ [w]) := .move .start last.toVisit
  obtain ⟨q,fit⟩ := last.next.fit H.std
  have := fit.maximal v.link v.size
  have rank := last.path.rank
  have small := rank.trans_lt sm
  have prior : Before M p rk (rk true i) := fun nn lt => prev nn (lt.trans_le rank)
  have strict : Broad.Sharp M rk (rk true i) := by
    intro d j t s g hs hr
    exact sharp g hs (hr.trans_le rank)
  have maps (t) (hq : 1 < t) (le : t ≤ q) :
      BranchStep M i a t ((valuation M).v i) ((valuation M).v a) := by
    have heart := last.heart
    have := fit.size
    obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le heart.before.le
    exact heart.branchStep H.std hv h ((h.rank _ last.size).1.trans (last.smaller.trans small)) (by decide)
      (fun _ h' => fit.same _ (by omega)) (by omega) hq
  exact (ch.low_limit H hv h hh fit last.heart.zero last.heart.bottom small prior strict pos
    (by omega) left bot maps).2.2

def LowerSlotCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ x b y t, Before M p rk (rk true y) → rk true y < rk true n →
    Broad.BelowRank M rk (rk true y) → Broad.Sharp M rk (rk true y) →
    StrictWindow M x b y t → GuardedEnd M x b y t → LowBound M x b y t →
  ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e → succ ((valuation M).v y) < lev e →
  ∀ i k a L P w, LastRise M rk y (Q ++ [e]) i k a L P w →
  ∀ r s, InnerReplay M y i a r s → ∀ u, u = min t s → InnerEnd M y i a r u P →
    LayerGap M x a u → InnerOld M a u P w → LowBound M x b a u → SourceBound M i a u →
  ∀ m E, InnerSlot M x b y i k a u m E →
    (CL (M.take (a+u)) (a+m) = [] ∨
      StableSlot M x b i k a u m ∧
      (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m)) → False

theorem complete_of_lower_slots (solve : LowerSlotCases) : Complete := by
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
  have low := cur.low_bound H hv ht h hh ctx rise eq last v hz gap slot cnt sharp stop
  rcases final.alternatives H hv ht safe h hh prior sm start guard front pivot.high lower next rep cut alt
    with before|⟨gap',old,m',E',slot',cases⟩
  · exact before.inner_impossible H hv ht h hh prior sm start (by omega) next final front
  exact solve M p H hv ht safe rk n h hh _ _ _ _ prior sm lower strict start guard low Q e pivot gt
    i' k' a' L' P' w' next r' t' rep h' cut final gap' old
    (low.follow H hv h hh sm prior strict start next rep cut old.size)
    (next.source_bound H hv h hh sm prior strict final) m' E' slot' cases

#print axioms LastRise.source_bound
#print axioms complete_of_lower_slots
#print axioms LowBound.follow
#print axioms bottom_descendant
#print axioms Chase.low_limit
#print axioms ActivePath.ZeroNode.low_bound
#print axioms Layer.lower
#print axioms lower_iff
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
