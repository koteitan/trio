import Inverse.VaultReturnLayerIndex

/-! # Guards for an arbitrary final column with no internal middle parent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

def PathGuard (M : Mat) (x b y t : Nat) :=
  entry M 2 (x+t) = 0 →
  (∀ e, par M 1 (x+t) = some e → TRIO.le1 M e x) →
  entry M 0 (y+t) + entry M 0 x = entry M 0 (x+t) + entry M 0 y →
  ∃ k, TRIO.le1 M k y ∧ entry M 1 (y+t) ≤ entry M 1 k ∧
    (valuation M).v k < (valuation (M.take b)).v (x+t)

theorem PathGuard.zero_end (hs : standard M) (g : PathGuard M x b y t) :
    ZeroEnd M x b y t := by
  intro m f eq
  obtain ⟨leaf,bot,_⟩ := f.leaf
  apply g bot _ eq
  intro e hp
  exact guard_below f.child (guard_below leaf
    (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2)) hp
      (mem_children leaf).2) (par_lt _ _ _ _ hp).ne)
    (by rintro rfl;exact par1_e2_ne_one (sInvXJ_std hs.1 hs.2).1.loc.2.1 hp f.bot)

namespace ActivePath
set_option maxHeartbeats 850000 in
theorem CountedSpan.path_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (path : Anc0 M (d+s+m) (d+s+z'))
    (above : Anc0 M (d+s+z') (d+s+u))
    (inside : z' < u)
    (bot : entry M 2 (d+s+u) = 0)
    (parent : ∀ e, par M 1 (d+s+u) = some e → TRIO.le1 M e (d+s+z'))
    (depth : entry M 0 (a+u) + entry M 0 (d+s+z') = entry M 0 (d+s+u) + entry M 0 (a+z')) :
    ∃ b, TRIO.le1 M b (a+z') ∧ b ≤ a+z' ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) := by
  have f := cnt.frame
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := slot.pos
  have := path.le
  have := f.before
  have := f.len
  have := f.size
  have := gap.size
  have := v.finish.depth
  have gd := pt.left.guard
  have := pt.offset
  have := pt.right.high
  have lt : a < a+z' := by omega
  have := gap.same.depth inside
  have := gap.same.base gap.pos (by omega)
  have := anc0_e0_lt (row_one gd) (by omega)
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  by_cases inner : entry M 1 (d+s)+1 < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have ll := (show d+s+u < M.length by omega)
    have lq := par_lt _ _ _ _ hp
    have gq := parent _ hp
    obtain ⟨b,gb,eb,eqb⟩ := pt.copy q gq (by omega)
    have := (row_one gb).le
    rw [read_prefix H.std hv f.len lq f.size.le (.inl (by rw [par_take M 1 _ f.len,hp]))] at eqb
    exact ⟨b,gb,this,by split at dr <;> omega,
      eqb.symm.trans_lt (strict_ancestor H.std hv f.len f.size hp)⟩
  suffices ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) by
    obtain ⟨b,g,mid,gt⟩ := this
    exact ⟨b,guard_comp g pt.right.guard,(row_one g).le.trans lt.le,mid,gt⟩
  by_cases less : entry M 1 (a+u) < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+u) hp
    have qm := row_one (parent _ hp)
    have qx := earlier_of_guard gd qm (by omega)
    have big := strict_ancestor H.std hv f.len f.size hp
    have ll := (show d+s+u < M.length by omega)
    have hw := (le1_window ll hq).mp
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
    have src := (le1_window (by omega : d+s < M.length) qx).mpr
      (fun _ hq' h' ne => hw _ hq' (h'.trans ((row_one gd).trans above)) ne)
    obtain ⟨b,guard,mid,ev⟩ := f.guard _ src
    exact ⟨b,guard,by omega,ev.trans_lt big⟩
  have guard : TRIO.le1 M (d+s) (d+s+u) := by
    by_contra ng
    rw [if_neg ng] at dr
    omega
  have gt := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
  have par := par_of_window H.std (show d+s+u < M.length by omega) guard (by omega)
  have ex : ExitPoint M (d+s) (d+s+m) (d+s+u) := ⟨f.left,path.trans above,par,bot⟩
  have := anc0_e0_lt (row_one guard) (by omega)
  apply cnt.guard_at_exit H hv ht h hh ctx rise eq last v gap slot
    (depth:=entry M 0 (d+s+u)-entry M 0 (d+s)) (by omega) (by omega) ex (by omega)







theorem ZeroNode.path_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l z') :
    PathGuard M (d+s+z') (d+t+1) (a+z') (u-z') := by
  intro bot parent dep
  have := cur.old
  rw [show d+s+z'+(u-z')=d+s+u by omega] at bot parent dep ⊢
  rw [show a+z'+(u-z')=a+u by omega] at dep ⊢
  obtain ⟨b,gd,_,high,lt⟩ := ActivePath.CountedSpan.path_guard H hv ht h hh ctx rise eq last v gap slot cnt
    cur.bridge cur.path cur.active cur.old bot parent dep
  exact ⟨b,gd,high,lt⟩

end ActivePath



def AtRise (M : Mat) (x b y t a u : Nat) :=
  u < t → entry M 2 (x+u) = 0 → par M 1 (x+u) = some x →
    entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a →
    entry M 1 y < entry M 1 (a+u) →
    ∃ k, TRIO.le1 M k a ∧ entry M 1 (a+u) ≤ entry M 1 k ∧
      (valuation M).v k < (valuation (M.take b)).v (x+u)

set_option maxHeartbeats 600000 in
theorem PathGuard.follow (hs : standard M) (hv : Prior M)
    (start : StrictWindow M x b y t) (initial : PathGuard M x b y t)
    (ch : Chase M rk y B a L) (fit : Fit M y a r s) (cut : u = min t s)
    (room : a+u < M.length) (high : AtRise M x b y t a u) :
    PathGuard M x b a u := by
  intro bot parent dep
  have X := (sInvXJ_std hs.1 hs.2).1
  have := start.before
  have := start.rightLen
  have := fit.pos
  have := fit.depth
  have := start.long
  have guard (k) (g : TRIO.le1 M k y) (mid : entry M 1 (a+u) ≤ entry M 1 k)
      (lt : (valuation M).v k < (valuation (M.take b)).v (x+u)) :
      ∃ e, TRIO.le1 M e a ∧ entry M 1 (a+u) ≤ entry M 1 e ∧
        (valuation M).v e < (valuation (M.take b)).v (x+u) := by
    obtain ⟨e,gd,eq,ev⟩ := ch.guard_from g
    exact ⟨_,gd,mid.trans_eq eq.symm,ev.trans_lt lt⟩
  obtain ⟨d,mid⟩ := fit.next_col (by omega) room
  rcases lt_or_eq_of_le (by omega : u ≤ t) with old|eq
  case inr =>
    subst t
    have := start.gap.last
    have ed : entry M 0 (y+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 y := by omega
    obtain ⟨k,gd,ge,lt⟩ := initial bot parent ed
    apply guard _ gd _ lt
    have low : entry M 1 (x+u) ≤ entry M 1 x+1 := by
      by_contra! large
      obtain ⟨p,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (x+u))
      have := guard_mid_le (parent _ hp)
      have := T0H10Core.par1_row_eq_succ X.r1s hp
      omega
    have drop := start.gap.drop ed 0 (by omega) start.active
    simp only [Nat.add_zero] at drop
    have ng : ¬ TRIO.le1 M y (y+u) := by
      intro g
      have := (le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) (by omega)
      omega
    have z := mid (by omega)
    rw [if_neg ng,Nat.add_zero] at z
    exact z.trans ge
  have e := start.layer.depth _ old
  have ys : u = s := by omega
  have gap := fit.stop.resolve_left (by omega)
  rw [← ys] at gap
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [TRIO.collt,heartCol] at drop
  have := (start.layer.bot _ old).trans bot
  have path := (start.layer.anc old (Nat.zero_le u)).mp
    (anc_between start.active _ (by omega) (by omega))
  have yp (p) (hp : par M 1 (y+u) = some p) : TRIO.le1 M p y := by
    rcases lt_or_ge p y with lt|ge
    · exact ActivePath.prior_guard path (by omega) hp lt
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le ge
    have := (row_one (parent _ ((start.layer.parent_iff hs old).mpr hp))).le
    rw [show y+q=y by omega]
    exact le1_self (by omega)
  by_cases lt : entry M 1 (a+u) < entry M 1 (y+u)
  · obtain ⟨p,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (y+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    apply guard _ (yp _ hp) (by omega)
    have nb : TNB M (x+u) := by
      intro j _ he
      have : entry M 2 (x+u) = 1 := e2_of_col he
      omega
    have le := (start.bound _ start.long le_rfl (x+u) (by omega) (by omega) nb).2.2.2
    rw [show x+u+(y-x)=y+u by omega] at le
    exact (strict_ancestor hs hv (by omega : y+u < y+t) start.rightLen hp).trans_le le
  have gd : TRIO.le1 M y (y+u) := by
    by_contra ng
    rw [if_neg ng] at drop
    omega
  have gt := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega)
  obtain ⟨p,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (y+u))
  have := guard_mid_le (yp _ hp)
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have pp : par M 1 (y+u) = some y := par_of_window hs (by omega) gd (by omega)
  exact high old bot ((start.layer.parent_iff hs old (k:=0)).mpr pp) dep (by omega)

def NoGuardedPivot (M : Mat) (rk : Bool → Nat → Nat) (R : Nat) :=
  ∀ x b y t, rk true y < R → StrictWindow M x b y t → PathGuard M x b y t →
    LowBound M x b y t → ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e →
      succ ((valuation M).v y) < lev e → False

def GuardedDescent := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ x b y t, Before M p rk (rk true y) → rk true y < rk true n →
    Broad.BelowRank M rk (rk true y) → Broad.Sharp M rk (rk true y) →
    NoGuardedPivot M rk (rk true y) →
    StrictWindow M x b y t → PathGuard M x b y t → LowBound M x b y t →
  ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e → succ ((valuation M).v y) < lev e →
  ∀ i k a L P w, LastRise M rk y (Q ++ [e]) i k a L P w →
  ∀ r s, InnerReplay M y i a r s → ∀ u, u = min t s → InnerEnd M y i a r u P →
    LayerGap M x a u → InnerOld M a u P w → LowBound M x b a u → SourceBound M i a u →
  ∀ m E, InnerSlot M x b y i k a u m E →
    (IndexSlot M rk x b a u m ∨
      StableSlot M x b i k a u m ∧
      (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m)) → False

theorem guarded_descent (solve : GuardedDescent)
    (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : r ≤ rk true n) (prev : Before M p rk r)
    (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r) :
    NoGuardedPivot M rk r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro x b y t small start end' low Q e pivot gt
    have prior : Before M p rk (rk true y) := fun nn lt => prev nn (lt.trans small)
    have below : Broad.BelowRank M rk (rk true y) := by
      intro d j t g out s hs hr
      exact lower g out s hs (hr.trans small)
    have strict : Broad.Sharp M rk (rk true y) := by
      intro d j t s g hs hr
      exact sharp g hs (hr.trans small)
    have hr := small.trans_le sm
    have rec' := ih _ small hr.le prior below strict
    obtain ⟨i,k,a,L,P,w,last⟩ := pivot.chase
    have := start.rightLen
    obtain ⟨q,s,rep⟩ := last.inner_replay H.std hv h (by omega) hr
    obtain ⟨long,_⟩ := last.inner_long H h hh prior hr rep
    obtain ⟨R,front⟩ := pivot.front
    have v := start.cut H hv ht safe h hh prior hr front pivot.high last rep long
    have guard := (end'.zero_end H.std).guarded H.std (start.len.trans start.size)
    have alt := v.cases_at H hv h hh prior hr start.bot last
    rcases v.alternatives H hv ht safe h hh prior hr start guard front pivot.high below last rep rfl alt
      with before|⟨gap,old,m,E,slot,cases⟩
    · exact before.inner_impossible H hv ht h hh prior hr start (min_le_left _ _) last v front
    apply solve M p H hv ht safe rk n h hh x b y t prior hr below strict rec' start end' low Q e pivot gt
      i k a L P w last q s rep _ rfl v gap old (low.follow H hv h hh hr prior strict start last rep rfl old.size)
      (last.source_bound H hv h hh hr prior strict v) m E slot
    rcases cases with nil|stable
    · have sub := (last.path.move last.toVisit).rank.trans_lt hr
      exact .inl (slot.index_slot H hv h hh sub gap ((Nat.add_le_add_left (min_le_left t s) x).trans_lt start.len)
        start.size (slot.no_visible H hv ht safe h hh prior hr start (end'.zero_end H.std) front pivot.high last v rep rfl gap nil))
    exact .inr stable

theorem complete_of_guarded_descent (solve : GuardedDescent) : Complete := by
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
  have guard := cur.path_guard H hv ht h hh ctx rise eq last v gap slot cnt
  obtain ⟨R,front⟩ := pivot.front
  have sm := prev.trans ctx.small
  have low := cur.low_bound H hv ht h hh ctx rise eq last v hz gap slot cnt sharp stop
  exact guarded_descent solve H hv ht safe h hh ctx.small.le ctx.prior ctx.lower sharp
    _ _ _ _ prev start guard low Q e pivot gt


#print axioms complete_of_guarded_descent
#print axioms guarded_descent
#print axioms PathGuard.follow
#print axioms ActivePath.ZeroNode.path_guard
#print axioms PathGuard.zero_end
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
