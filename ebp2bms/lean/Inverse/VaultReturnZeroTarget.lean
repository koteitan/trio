import Inverse.VaultReturnZeroEnd

/-! # Target of the earlier visit when the last argument becomes nonempty -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem FirstZero.sole (hs : standard M) (hv : Prior M) (f : FirstZero M i c u)
    (child : u+1 ∈ children M i) (hl : b < M.length) (l : u+1 < b) :
    (valuation (M.take b)).o c =
      psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  have st := Sibling.take (i:=b) hs
  have hg := (hv _ hl).1.1
  have cons := consistent st.1 st.2
  have := f.old
  have hu : u < (M.take b).length := by rw [List.length_take];omega
  have em : CL (M.take b) u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm := cl_mem_children hk
    rw [children_take,List.mem_filter] at hm
    have := (mem_children hm.1).1
    have inside := (anc0_of_child (f.leaf).1).trans (anc0_of_child hm.1)
    exact not_anc_sib f.child child (by omega) (anc_between inside _ (by omega) (by omega))
  obtain ⟨leaf,zero,_⟩ := f.leaf
  have row : CL (M.take b) c = [u] := by
    have mem := zero_take leaf zero (by omega : u < b)
    obtain ⟨L,R,eq⟩ := List.append_of_mem mem
    have ord := sib_order (cl_sorted _ _) eq
    have both (k) (hk : k ∈ CL (M.take b) c) : k = u := by
      have ch := cl_mem_children hk
      rw [children_take,List.mem_filter] at ch
      have := sib_before_lt (mem_children_iff.mp child).2 f.child (by omega) ch.1
      by_contra ne
      have late := f.old
      have h : k ∈ children (M.take u) c := by
        rw [children_take,List.mem_filter];exact ⟨ch.1,decide_eq_true (by omega)⟩
      have e := bump_of_topped (Sibling.take hs) h f.top
      rw [col_take M (by omega),bump_take M late] at e
      exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp hk).2).1
        (by rwa [col_take M (by omega),bump_take M (by omega)])
    have lnil : L = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun k hk => (ord.1 k hk).ne (both k (by rw [eq];simp [hk])))
    have rnil : R = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun k hk => (ord.2 k hk).ne' (both k (by rw [eq];simp [hk])))
    rwa [lnil,rnil,List.nil_append] at eq
  rw [o_cl_eq cons hg (by rw [List.length_take];omega : c < (M.take b).length),
    row,List.map_singleton,o_cl_eq cons hg hu,em]
  change psi _ (spArg _ z (sumN [Om ((valuation (M.take b)).v u)])) z = _
  unfold Om
  rw [sumN_single (isOT_psi_zz (hg.ot_v _ hu))]
  simp [spArg,step,show Ytosk.lt z z = false from rfl]


theorem FirstZero.later_high (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : FirstZero M i c u)
    (l : u+1 < b) (hl : b < M.length) (child : u+1 ∈ children M i)
    (jump : upg M u = some (u+1)) (high : entry M 1 i < entry M 1 k) (top : entry M 2 k = 1)
    (hk : k ∈ CL (M.take b) i) (ck : c < k) :
    (valuation (M.take b)).v k ≤ (valuation (M.take b)).v u := by
  have := H.len
  have := f.old
  have := (mem_children f.child).1
  have mem := cl_mem_children hk
  rw [children_take,List.mem_filter] at mem
  have kb : k < b := of_decide_eq_true mem.2
  have uk : u+1 ≤ k := by
    by_contra! bad
    have ha := anc0_of_child (f.leaf).1
    exact not_anc_sib f.child mem.1 ck.ne (anc_between ha _ ck.le (by omega))
  rw [left_jump H.std hv hl l jump]
  rcases uk.lt_or_eq with lt'|e
  · have stable : (valuation (M.take b)).v (u+1) = (valuation (M.take p)).v (u+1) := by
      apply stable_jump H.std hv child (by simpa) l (by omega) (by omega)
      intro e he le
      obtain ⟨A,B,eq⟩ := List.append_of_mem hk
      have ord := cl_sorted (M.take b) i
      rw [eq] at he ord
      have ea := (List.mem_append.mp he).resolve_right (fun hm => by
        rcases List.mem_cons.mp hm with rfl|hm
        · omega
        have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hm
        omega)
      have loc : CL ((M.take p).take b) i = A ++ k::B := by
        rw [List.take_take,min_eq_left (by omega)];exact eq
      obtain ⟨_,_,same,_⟩ := extend (Sibling.take H.std) (prior_part hv p)
        (by rw [List.length_take];omega) loc
      rw [List.take_take,min_eq_left (by omega)] at same
      obtain ⟨D,E,rfl⟩ := List.append_of_mem ea
      rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at same
      exact (prefix_slot same (by simp)).2.le
    have st := Sibling.take (i:=p) H.std
    have X := (sInvXJ_std st.1 st.2).1
    have := (sInvXJ_std H.std.1 H.std.2).1.r1s _ _ (mem_children_iff.mp mem.1).2
    rw [stable]
    apply (prior_v_le H.std hv kb (by omega : b ≤ p) (by omega)).trans
    exact twins_le X ht (by rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩)
      (by rw [children_take,List.mem_filter];exact ⟨mem.1,decide_eq_true (by omega)⟩) lt'
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top])
  rw [e]


variable {U w : T} {P D : List T} {A : List Nat}
theorem FirstZero.inner_target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : FirstZero M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (active : Anc0 M i (u+1)) (safe : PriorSafe M) (rootMem : ∃ j, i ∈ CL (M.take b) j) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (strong : succ ((valuation (M.take b)).v i) < lev w) (tall : U < lev w)
    (eq : CL (M.take u) i = A ++ [c]) (len : A.length ≤ P.length) :
    A.length = P.length ∧ w = psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  have small := le.trans_lt lt
  obtain ⟨leaf,bot,_⟩ := f.leaf
  have := f.high
  obtain jump|⟨child,go⟩ := same_row_next H.std hz f.child f.high f.bot leaf (by omega) bot (by omega) active
  · exact (small.ne (left_jump H.std hv hl l jump)).elim
  obtain ⟨R,er⟩ := short_cl H.std hv (by omega : u ≤ b) hl.le i
  rw [eq,List.append_assoc,List.singleton_append] at er
  rw [Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at total
  have same : A.length = P.length := by
    by_contra h
    have late := congrArg (List.drop (A.length+1)) total
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    have mem : w ∈ R.map (valuation (M.take b)).o := by rw [late];simp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have ck := (sib_order (cl_sorted _ _) er).2 k hk
    have col : k ∈ CL (M.take b) i := by simp [er,hk]
    obtain ⟨j,hj⟩ := rootMem
    obtain ⟨high,top,_⟩ := high_in_prefix H.std hv safe hl hj hz col strong
    have ch := cl_mem_children col
    rw [children_take,List.mem_filter] at ch
    have uk : u+1 ≤ k := by
      by_contra! bad
      exact not_anc_sib f.child ch.1 ck.ne (anc_between (anc0_of_child leaf) _ ck.le (by omega))
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have colEq := t_child_col X (mem_children_iff.mp ch.1).2 (mem_children ch.1).2 top high child uk
    have := X.r1s _ _ (mem_children_iff.mp ch.1).2
    have jump := go ((e1_of_col colEq).trans (show entry M 1 k = entry M 1 i+1 by omega)) ((e2_of_col colEq).trans top)
    have st := Sibling.take (i:=b) H.std
    rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    exact tall.not_ge ((f.later_high H hv ht l hl child jump high top col ck).trans le)
  exact ⟨same,(prefix_slot total (by simp [same])).2.symm.trans
    (f.sole H.std hv child hl l)⟩




section

variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem Chase.zero_before (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (long : 1 < u) (old : u < t)
    (path : Chase M rk y B i L)
    (replay : y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v)
    {C : List Nat} (row : CL (M.take (y+u)) y = C ++ [y+m])
    (op : FirstZero M y (y+m) (y+u))
    (mid : entry M 1 (y+u) = entry M 1 y + 1)
    (eq : (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m))
    (lt : (valuation M).v i < (valuation (M.take b)).v (x+m)) :
    FirstZero M i (i+m) (i+u) ∧ entry M 1 (i+u) = entry M 1 i+1 ∧ i+u < M.length ∧
    (∃ A, CL (M.take (i+u)) i = A ++ [i+m] ∧ A.length = C.length) ∧
    (valuation (M.take b)).v (x+m) ≤ (valuation (M.take (i+u))).v (i+m) := by
  have := start.before
  have := start.rightLen
  rcases replay with rfl|⟨r,v,f,le⟩
  · exact ⟨op,mid,by omega,⟨C,row,rfl⟩,eq.ge⟩
  obtain ⟨A,eA,lenA,hit,shift⟩ := f.visible_source hs hv op le mid row
  have := f.size
  have := (mem_children op.child).1
  have := op.high
  have := op.old
  have len := congrArg List.length (f.rows u (by omega) le.le)
  simp only [Divergence.kids,List.length_map] at len
  refine ⟨hit,shift,by omega,⟨A,eA,lenA⟩,?_⟩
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



end

section

variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

set_option maxHeartbeats 900000 in
theorem InnerSlot.no_visible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : ZeroEnd M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    {s : Nat} (rep : InnerReplay M y i a r s) (cut : u = min t s) (gap : LayerGap M x a u)
    (slot : InnerSlot M x b y i k a u m E)
    (empty : CL (M.take (a+u)) (a+m) = [])
    (fixed : (valuation (M.take (a+u))).v (a+m) = (valuation M).v (a+m)) : False := by
  have len : u ≤ t := by omega
  have := start.before
  have := start.rightLen
  have := start.len
  have := start.size
  have hy : y < M.length := by omega
  obtain ⟨f,peer⟩ := slot.visible H hv h hh prev small start len last v gap empty fixed
  obtain ⟨old,us,op,mid,up,dep⟩ := f.inner_drop H hv h hh prev small start end' last rep cut v.long gap
  have all := last.path.move last.toVisit
  have prior : Before M p rk (rk true a) := fun nn lt => prev nn (lt.trans_le all.rank)
  have hr := all.rank.trans_lt small
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨leaf,bot,_⟩ := op.leaf
  have left : entry M 0 (y+u) = entry M 0 y + 2 := by
    rw [X.r0p _ _ (mem_children_iff.mp leaf).2,X.r0p _ _ (mem_children_iff.mp op.child).2]
  have fit : Fit M y a (r+1) u := by rw [us];exact rep.final.toFit
  obtain ⟨i',k',a',q,D',P',w',path,step,tail,replay,bound⟩ :=
    all.inner_origin H.std hv h hy small left mid bot fit gap.room dep up
  have sm := path.rank.trans_lt small
  have sm' := step.smaller.trans sm
  have before : Before M p rk (rk true i') := fun nn h' => prev nn (h'.trans_le path.rank)
  have pre : Before M p rk (rk true a') := fun nn h' => before nn (h'.trans step.smaller)
  obtain ⟨e,he,em,ev⟩ := tail.guard_from (le1_self step.size)
  have le := (f.layer_bound H hv h hh prior hr gap (by omega) start.size he
    (bound.trans_eq em.symm)).trans_eq ev
  have sub := (tail.absorbs H h hh pre sm' step.next.bottom).2.1.trans_lt f.bound
  obtain ⟨D,row⟩ := slot.left
  have := v.long
  have key := (start.rows u v.long len).keys x le_rfl (by omega)
  rw [show x+(y-x) = y by omega,row,List.map_append,List.map_singleton,
    show x+m+(y-x)=y+m by omega] at key
  have short := v.bound
  rw [Divergence.kids,key,List.length_map,List.length_append,List.length_map,List.length_singleton] at short
  obtain ⟨Z,ez⟩ := tail.sublist
  have count := congrArg List.length ez
  simp only [List.length_append,List.length_singleton] at count
  obtain ⟨A,ea⟩ := (path.move step).sublist
  have tall := high w' (by rw [ea];simp)
  obtain ⟨W,eq,ge⟩ := tall
  have strong : succ ((valuation (M.take b)).v x) < lev w' := by
    rw [start.same,eq,← add_one_eq_succ (h.sub _ hy ((h.rank _ hy).1.trans small))]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le ge)
  have mid' : entry M 1 (x+u) = entry M 1 x+1 := by
    have := start.layer.weak 0 u old (anc_between start.active (x+u) (by omega) (by omega))
    simp only [Nat.add_zero] at this
    have := (f.left.leaf).2.2
    have := f.left.high
    omega
  rw [ea,List.append_assoc] at front
  obtain ⟨head,target⟩ := f.left.inner_target H hv ht start.zero mid'
    (anc_between start.active _ (by omega) (by omega)) safe start.mem (by omega) start.size
    le sub front strong (step.tall _ (by simp : w' ∈ P' ++ [w'])).2.above row (by omega)
  obtain ⟨opening,shift,room,⟨C,ec,eqc⟩,base⟩ := path.zero_before H.std hv h small start v.long old
    replay key op mid peer (step.ge.trans_lt sub)
  exact step.visible_conflict H hv ht h hh before sm opening room shift
    ec (by rw [eqc,List.length_map,head]) sub le target base




end


theorem ZeroEnd.guarded (hs : standard M) (f : ZeroEnd M x b y t)
    (len : x+t < M.length) : GuardedEnd M x b y t := by
  intro m g dep
  exact f m ⟨g.child,g.old,g.high,g.bot,(g.change hs len).1,g.leaf hs len⟩ dep

def NoPivotBelow (M : Mat) (rk : Bool → Nat → Nat) (R : Nat) :=
  ∀ x b y t, rk true y < R → StrictWindow M x b y t → ZeroEnd M x b y t →
    LowBound M x b y t → ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e →
      succ ((valuation M).v y) < lev e → False

def NestedDescent := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ x b y t, Before M p rk (rk true y) → rk true y < rk true n →
    Broad.BelowRank M rk (rk true y) → Broad.Sharp M rk (rk true y) →
    NoPivotBelow M rk (rk true y) →
    StrictWindow M x b y t → ZeroEnd M x b y t → LowBound M x b y t →
  ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e → succ ((valuation M).v y) < lev e →
  ∀ i k a L P w, LastRise M rk y (Q ++ [e]) i k a L P w →
  ∀ r s, InnerReplay M y i a r s → ∀ u, u = min t s → InnerEnd M y i a r u P →
    LayerGap M x a u → InnerOld M a u P w → LowBound M x b a u → SourceBound M i a u →
  ∀ m E, InnerSlot M x b y i k a u m E →
    (IndexSlot M rk x b a u m ∨
      StableSlot M x b i k a u m ∧
      (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m)) → False

theorem nested_descent (solve : NestedDescent)
    (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : r ≤ rk true n) (prev : Before M p rk r)
    (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r) :
    NoPivotBelow M rk r := by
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
    have guard := end'.guarded H.std (start.len.trans start.size)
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
        start.size (slot.no_visible H hv ht safe h hh prior hr start end' front pivot.high last v rep rfl gap nil))
    exact .inr stable

theorem complete_of_nested_descent (solve : NestedDescent) : Complete := by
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
  have guard := cur.zero_end H hv ht h hh ctx rise eq last v gap slot cnt
  obtain ⟨R,front⟩ := pivot.front
  have sm := prev.trans ctx.small
  have low := cur.low_bound H hv ht h hh ctx rise eq last v hz gap slot cnt sharp stop
  exact nested_descent solve H hv ht safe h hh ctx.small.le ctx.prior ctx.lower sharp
    _ _ _ _ prev start guard low Q e pivot gt

#print axioms complete_of_nested_descent
#print axioms nested_descent
#print axioms InnerSlot.no_visible
#print axioms Chase.zero_before
#print axioms FirstZero.inner_target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
