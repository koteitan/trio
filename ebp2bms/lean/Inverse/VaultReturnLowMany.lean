import Inverse.VaultReturnNestedAlign

/-! # Transport low branches through a whole chase -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {V U : T}

theorem Chase.inside (ch : Chase M rk i B k L) (hik : i < k) (he : HeartMatch M i k r t) :
    Anc0 M i (i+t) := by
  apply path_of_depth (by omega)
  have hd := anc0_e0_lt ch.road.1 hik.ne
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hxt
    by_cases h : x ≤ k
    · exact anc0_interval ch.road.1 _ hx h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ x by omega)
    have := ih (i+r) (by omega) (by omega) (by omega)
    have := he.depth (by omega : r < t)
    omega

theorem LowCopy.trace_many (hs : standard M) (hv : Prior M)
    (ch : Chase M rk i B a L) (before : i < a)
    (zero : entry M 2 i = 0) (bottom : entry M 2 a = 0)
    (size : a+u < M.length) (link : HeartMatch M i a r u)
    (map : BranchMap (M.take (i+u)) (M.take (a+u)) i (a-i) V U)
    (f : LowCopy M i a u l) : Traceable M (i+l) (a+l) (u-l) := by
  intro x y c hx hy cand
  have := before
  have := f.late
  have := f.old
  let z' := u-1
  have ku : z'+1 = u := by unfold z';omega
  obtain rfl : x = i+z' := by omega
  obtain rfl : y = a+z' := by omega
  rw [show i+l+(u-l) = i+u by omega,show a+l+(u-l) = a+u by omega]
  rw [show i+z'+1 = i+u by omega,show entry M 0 (a+l) - entry M 0 (i+l) =
    entry M 0 a - entry M 0 i by rw [link.depth f.old];omega] at cand
  have ng := unguarded (by omega : i < i+l) f.low (f.paths link (by omega) (by omega : z' < u)).1
  have low := mt (link.guarded (by omega : z' < u) (by omega) (by omega)).mpr ng
  have pa : Anc0 M i (i+z') := path_of_depth (by omega)
    (fun j h h' => anc0_interval (ch.inside before link) j h (by omega))
  by_cases ac : a ≤ c
  · exact link.internal_target hs hv before size map ku
      ((link.ancestor (by omega) (Nat.zero_le _) (link.depth (by omega : z' < u))).mp pa)
      bottom low ac cand
  have base : HeartMatch M i i 0 u := by
    intro j _
    simp [heartCol,col_eq_entries]
  obtain ⟨lt,hc⟩ := ch.root_candidate hs base link le_rfl size ku pa zero low (by omega) cand
  have hd := anc0_interval (ch.inside before link) (i+u) (by omega) le_rfl
  obtain ⟨val,op⟩ := (hc.enlarge (by rw [Nat.add_assoc,ku];omega :
    entry M 0 i + 1 ≤ entry M 0 (i+z'+1))).realize hs hv (by omega)
  rw [Nat.add_assoc i z' 1,ku] at val op
  exact ⟨val,still_open hs (by omega) (by omega) op⟩

theorem LowCopy.seal_many (f : LowCopy M x a u l) (link : HeartMatch M x a r u)
    (before : x < a) (size : a+u < M.length)
    (sync : Synced M (x+l) (a+l) (u-l)) (guard : StrictTransfer M (x+l) (a+l) (u-l))
    (trace : Traceable M (x+l) (a+l) (u-l))
    (dep : entry M 0 (a+u) ≤ entry M 0 (x+u) + (entry M 0 a - entry M 0 x))
    (anchor : ∀ {y m c}, y+1 = a+u → Anchor M y m c →
      entry M 0 c < entry M 0 (x+u) + (entry M 0 a - entry M 0 x)) :
    Sealed.Chain M (x+l) (a+l) (u-l) := by
  have same := f.aligned link
  have := f.old
  have := f.late
  have ze := f.zero
  have zl : entry M 2 (x+l) = 0 := (same 0 (by omega)).2.2.trans ze
  have off : entry M 0 (a+l) - entry M 0 (x+l) = entry M 0 a - entry M 0 x := by
    rw [link.depth f.old];omega
  refine ⟨⟨by omega,by omega,by omega,same⟩,sync,?_,guard,trace,?_,?_⟩
  · refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),ze],?_⟩,
        ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),zl],?_⟩,?_,?_,?_⟩
    · intro j hj
      rw [Nat.add_assoc a l j]
      exact anc0_to_take (f.paths link (by omega) (by omega : l+j < u)).2 (by omega)
    · intro j hj
      rw [Nat.add_assoc x l j]
      exact anc0_to_take (f.paths link (by omega) (by omega : l+j < u)).1 (by omega)
    · intro j hj
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
        entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact (same j hj).1.symm
    · intro j hj
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact (same j hj).2.1.symm
    · intro j hj
      rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
      exact (same j hj).2.2.symm
  · rw [show a+l+(u-l) = a+u by omega,show x+l+(u-l) = x+u by omega,off]
    exact dep
  intro y m c hy hc
  rw [show x+l+(u-l) = x+u by omega,off]
  exact anchor (by omega) hc



theorem LowCopy.active_gap (f : LowCopy M x a u l) (before : x < a) (gap : HeartGap M x a r u) (path : Anc0 M (x+l) (x+u)) :
    ReturnGap M (x+l) (a+l) (u-l) := by
  have := f.late
  have := f.old
  refine ⟨by omega,by omega,by have := gap.size;omega,f.aligned gap.same,?_⟩
  have ng := unguarded (by omega : x < x+l) f.low path
  have hd := gap.drop
  rw [heartCol,if_neg ng,Nat.add_zero] at hd
  rw [translateCol,show x+l+(u-l) = x+u by omega,show a+l+(u-l) = a+u by omega,
    show entry M 0 (a+l) - entry M 0 (x+l) = entry M 0 a - entry M 0 x by
      rw [gap.same.depth f.old];omega]
  exact hd




set_option maxHeartbeats 800000 in
theorem LowCopy.compare_chain (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ch : Chase M rk i B a L)
    (fit : Fit M i a r s) (zero : entry M 2 i = 0) (bottom : entry M 2 a = 0)
    (sm : rk true i < rk true n) (prev : Before M p rk (rk true i))
    (sharp : Broad.Sharp M rk (rk true i))
    (link : LowerLink M a (a+l)) (sub : rk true (a+l) < rk true i)
    (f : LowCopy M i a u l) (le : u ≤ s) (size : a+u < M.length)
    (maps : ∀ t, 1 < t → t ≤ u → BranchStep M i a t V U)
    (end' : Anc0 M (i+l) (i+u) → u = s) :
    (valuation M).o (a+l) ≤ (valuation (M.take (i+u+1))).o (i+l) ∧
    (Anc0 M (i+l) (i+u) →
      (valuation M).o (a+l) < (valuation (M.take (i+u+1))).o (i+l)) := by
  have before := fit.before
  have := f.late
  have := f.old
  have match' : HeartMatch M i a r u := fun _ h' => fit.same _ (by omega)
  have path := ch.inside before match'
  obtain ⟨_,q,qa,map⟩ := maps u (by omega) le_rfl
  rw [show q = a-i by omega] at map
  have guard : StrictTransfer M (i+l) (a+l) (u-l) := f.transfer H.std hv match' before path size (fun _ g => ch.guard_from g) map
  have sync := f.synced match' (by omega) maps
  have trace : Traceable M (i+l) (a+l) (u-l) := f.trace_many H.std hv ch before zero bottom size match' map
  by_cases live : Anc0 M (i+l) (i+u)
  · obtain rfl := end' live
    have gap := fit.stop.resolve_left size.ne
    have cut := f.active_gap before gap live
    have bot := (cut.same 0 cut.pos).2.2.trans f.zero
    have start : Broad.Start M (i+l) (a+l) (u-l) := ⟨cut,bot,f.zero,by
      rw [show i+l+(u-l) = i+u by omega];exact live,
      by rw [match'.depth f.old];omega,sync,guard,trace⟩
    have chain : Broad.Chain M (i+l) (a+l) (u-l) := ⟨cut,H.std,.restart start,sync⟩
    have lt := sharp chain (by omega : 0 < u-l) sub f.zero start.path
    rw [show i+l+(u-l) = i+u by omega] at lt
    exact ⟨lt.le,fun _ => lt⟩
  have off : ¬Anc0 M (a+l) (a+u) := by
    rcases le.lt_or_eq with lt|rfl
    · exact mt (fit.same.ancestor lt.le f.old.le (fit.same.depth lt)).mpr live
    exact mt (high_ancestor (fit.stop.resolve_left size.ne) f.old) live
  have sealed' := f.seal_many match' before size sync guard trace (fit.next_col le size).1 (by
    intro e m c he hc
    have pa : Anc0 M (a+l) e := by rw [show e = a+u-1 by omega];exact f.path
    have pm := anc0_of_par M 1 _ _ hc.par
    have lt : m < a+l := by
      by_contra! ge
      apply off
      rw [← he]
      exact (earlier_path pm pa ge).trans (anc0_of_child hc.right)
    have ma := ActivePath.before_lower link pa (by omega) hc.par lt
    have := anc0_e0_lt (earlier_path (link.path.trans pa) pm ma.le) ma.ne
    have := anc0_e0_lt path (by omega)
    have : entry M 0 c = entry M 0 m + 1 := e0_of_col hc.shape
    omega)
  have paid := Sealed.compare H hv h hh sealed' (by
    rw [show a+l+(u-l) = a+u by omega];exact off) sm.le prev true 0 sealed'.pos sub
  change (valuation M).o (a+l) ≤ (valuation (M.take (i+l+(u-l)+1))).o (i+l) at paid
  rw [show i+l+(u-l) = i+u by omega] at paid
  exact ⟨paid,fun h' => (live h').elim⟩


theorem first_close (hl : l < u) (i : Nat) (M : Mat) :
    ∃ q, l < q ∧ q ≤ u ∧ Anc0 M (i+l) (i+q-1) ∧ (Anc0 M (i+l) (i+q) → q = u) := by
  induction u, hl using Nat.le_induction with
  | base =>
    exact ⟨_,by omega,le_rfl,by rw [show i+(l+1)-1=i+l by omega];exact .refl _,fun _ => rfl⟩
  | succ u hl ih =>
    by_cases a : Anc0 M (i+l) (i+u)
    · exact ⟨u+1,by omega,le_rfl,by rwa [show i+(u+1)-1=i+u by omega],fun _ => rfl⟩
    obtain ⟨q,lo,le,pa,e⟩ := ih
    exact ⟨q,lo,by omega,pa,fun h => (a (e h ▸ h)).elim⟩

theorem rank_prefix_le (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (sub : rk true i < rk true n)
    (lo : i < u) (le : u ≤ t) (size : t ≤ M.length) :
    (valuation (M.take u)).o i ≤ (valuation (M.take t)).o i := by
  rcases size.lt_or_eq with lt|rfl'
  · exact prior_le H.std hv lo le lt
  subst t
  rw [List.take_length]
  rcases le.lt_or_eq with lt|eq
  · have := H.len
    exact (prior_le H.std hv lo (by omega : u ≤ p) (by omega)).trans
      ((grow H h hh (by omega : i < p)).1 sub)
  rw [eq,List.take_length]

set_option maxHeartbeats 800000 in
theorem Chase.low_prefix (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ch : Chase M rk i B a L)
    (fit : Fit M i a r s) (zero : entry M 2 i = 0) (bottom : entry M 2 a = 0)
    (sm : rk true i < rk true n) (prev : Before M p rk (rk true i))
    (sharp : Broad.Sharp M rk (rk true i))
    (link : LowerLink M a (a+l)) (sub : rk true (a+l) < rk true i)
    (lr : rk true (i+l) < rk true n)
    (late : 0 < l) (old : l < s) (low : entry M 1 (i+l) ≤ entry M 1 i)
    (bot : entry M 2 (a+l) = 0)
    (maps : ∀ t, 1 < t → t ≤ s → BranchStep M i a t V U) :
    ∃ q, l < q ∧ q ≤ s ∧ (Anc0 M (i+l) (i+q) → q = s) ∧
      (valuation M).o (a+l) ≤ (valuation (M.take (i+q+1))).o (i+l) ∧
      (a+s < M.length → Anc0 M (i+l) (i+q) →
        (valuation M).o (a+l) < (valuation (M.take (i+q+1))).o (i+l)) := by
  obtain ⟨q,lo,le,pa,e⟩ := first_close old i M
  have := fit.size
  have := fit.before
  have hx : i+q < M.length := by omega
  have prev' : Anc0 M (a+l) (a+q-1) := by
    rw [show i+q-1=i+(q-1) by omega] at pa
    rw [show a+q-1=a+(q-1) by omega]
    exact (fit.same.ancestor (by omega) (by omega) (fit.same.depth (by omega : q-1 < s))).mp pa
  refine ⟨q,lo,le,e,?_⟩
  rcases lt_or_eq_of_le (by omega : a+q ≤ M.length) with size|eq
  · have f : LowCopy M i a q l := ⟨late,lo,prev',low,bot⟩
    have lem := f.compare_chain H hv h hh ch fit zero bottom sm prev sharp link sub le size
      (fun _ pos len => maps _ pos (len.trans le)) e
    exact ⟨lem.1,fun _ => lem.2⟩
  obtain ⟨_,d,de,map⟩ := maps q (by omega) le
  have ng := unguarded (by omega : i < i+l) low (.refl _)
  have eq' := (map.low (i+l) (by omega) (by rw [List.length_take];omega)
    (by rw [take_guard (by omega) (by omega)];exact ng)).1
  rw [eq,List.take_length,show i+l+d=a+l by omega] at eq'
  refine ⟨?_,by omega⟩
  rw [eq']
  exact rank_prefix_le H hv h hh lr (by omega) (by omega) (by omega)

#print axioms Chase.low_prefix
#print axioms LowCopy.compare_chain
#print axioms Chase.inside
#print axioms LowCopy.trace_many
#print axioms LowCopy.seal_many
#print axioms LowCopy.active_gap
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
