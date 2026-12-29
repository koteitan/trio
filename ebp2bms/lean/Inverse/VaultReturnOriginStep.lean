import Inverse.VaultReturnInnerLoss

/-! # Reading the source at the column after the cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


section
variable {U w : T} {P D : List T} {A : List Nat}
theorem FirstZero.last_target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : FirstZero M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (active : Anc0 M i (u+1)) (safe : PriorSafe M) (rootMem : ∃ j, i ∈ CL (M.take b) j) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (strong : succ ((valuation (M.take b)).v i) < lev w) (tall : U < lev w)
    (eq : CL (M.take (u+1)) i = A ++ [c]) (len : A.length ≤ P.length) :
    A.length = P.length ∧ w = psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  have small := le.trans_lt lt
  obtain ⟨leaf,bot,_⟩ := f.leaf
  have := f.high
  obtain jump|⟨child,go⟩ := same_row_next H.std hz f.child f.high f.bot leaf (by omega) bot (by omega) active
  · exact (small.ne (left_jump H.std hv hl l jump)).elim
  obtain ⟨R,er⟩ := short_cl H.std hv (by omega : u+1 ≤ b) hl.le i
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





end
variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem InnerStart.visit_bound (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (start : InnerStart M x b y t)
    (sm : rk true y < rk true n) (ge : (valuation M).v y ≤ (valuation M).v i)
    (front : kids (M.take b) x = B ++ R)
    (path : Chase M rk y B i L) (last : Visit M rk i k a q L P w)
    (le : u ≤ t) (pos : 0 < u) (il : i+u ≤ M.length)
    (copy : kids (M.take (i+u)) i = (kids (M.take (y+u)) y).map (sh ((valuation M).v y) ((valuation M).v i))) :
    (kids (M.take (y+u)) y).length ≤ P.length+1 := by
  by_contra! lt
  have := start.rightLen
  have sl := path.rank.trans_lt sm
  have ol := h.sub _ (by omega : y < M.length) ((h.rank _ (by omega)).1.trans sm)
  have or' := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sl)
  have rw' := copy
  have li : P.length+1 < (kids (M.take (i+u)) i).length := by rw [rw',List.length_map];exact lt
  have eq := kept_rows hs hv (by omega) li
  rw [rw',← List.map_take,← start.prefix hs hv le lt] at eq
  obtain ⟨S,es⟩ := (path.move last).sublist
  obtain ⟨e,U,er,small,_⟩ := last.drop
  rw [er,front,es,List.append_assoc,List.append_assoc,List.singleton_append,
    take_slot (by omega),take_slot (by omega),List.map_append,List.map_cons] at eq
  have ez := (prefix_slot eq (by rw [List.length_map])).2
  exact small.not_ge ((le_sh ol or' ge (last.sorted.1 w (by simp)).1).trans_eq ez.symm)



theorem Chase.origin_copy (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (old : u < t)
    (path : Chase M rk y B i L)
    (replay : y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v) :
    i+u+1 ≤ M.length ∧
    ∃ r, HeartMatch M y i r (u+1) ∧
      kids (M.take (i+(u+1))) i = (kids (M.take (y+(u+1))) y).map
        (sh ((valuation M).v y) ((valuation M).v i)) := by
  have := start.rightLen
  have := path.road.1.le
  have sl := path.rank.trans_lt small
  rcases replay with rfl|⟨r,v,f,lt⟩
  · refine ⟨by omega,0,fun j _ => ?_,?_⟩
    · simp [heartCol,col_eq_entries]
    have good := short_row hs hv (by omega : 0 < u+1) (by omega : y+(u+1) < M.length)
    have ot := h.sub _ (by omega : y < M.length) ((h.rank _ (by omega)).1.trans small)
    symm
    refine Eq.trans ?_ (List.map_id _)
    exact List.map_congr_left (fun _ he => same_sh ot (good.1 _ he).1)
  have := f.size
  exact ⟨by omega,
    r,fun _ he => f.same _ (by omega),f.rows _ (by omega) lt⟩



theorem Layer.high_leaf (hs : standard M) (g : Layer M x i (u+1))
    (f : FirstZero M x (x+m) (x+u)) (mid : entry M 1 (x+u) = entry M 1 x+1) :
    HighLeaf M i (i+m) (i+u) ∧ entry M 1 (i+u) = entry M 1 i+1 := by
  have := f.old
  have := f.high
  have := g.size
  have := (mem_children f.child).1
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨leaf,bot,_⟩ := f.leaf
  have hp := par1_of_child (mem_children_iff.mp f.child).2 (by omega)
  have hq := par1_same_of_eq (mem_children leaf).2 (mem_children_iff.mp leaf).2 (by omega) hp
  have e := T0H10Core.par1_row_eq_succ X.r1s ((g.parent_iff hs (by omega : m < u+1) (k:=0)).mp hp)
  have e' := T0H10Core.par1_row_eq_succ X.r1s ((g.parent_iff hs (by omega : u < u+1) (k:=0)).mp hq)
  simp only [Nat.add_zero] at e e'
  have sub : i+u ∈ children M (i+m) := by
    have anc := (g.anc (by omega : u < u+1) (by omega : m ≤ u)).mp (anc0_of_child leaf)
    obtain ⟨j,ch,pa⟩ := child_toward anc (by omega) (by omega)
    have := g.depth m (by omega)
    have := g.depth u (by omega)
    have := X.r0p _ _ (mem_children_iff.mp leaf).2
    have := X.r0p _ _ (mem_children_iff.mp ch).2
    obtain rfl : j = i+u := by by_contra ne;have := anc0_e0_lt pa ne;omega
    exact ch
  exact ⟨⟨(g.child_iff hs (by omega : m < u+1)).mp f.child,by omega,e,
    (g.bot _ (by omega)).trans f.bot,sub,(g.bot _ (by omega)).trans bot,by omega⟩,e'⟩

theorem Chase.origin_index (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (old : u < t)
    (path : Chase M rk y B i L)
    (same : HeartMatch M y i r (u+1)) (il : i+u+1 ≤ M.length)
    (late : 0 < m) (early : m < u)
    (gd : TRIO.le1 M x (x+m)) (nb : TNB M (x+m))
    (stable : (valuation (M.take (x+u+1))).v (x+m) = (valuation (M.take b)).v (x+m))
    (ge : (valuation M).v y ≤ (valuation M).v i)
    (lt : (valuation M).v i < (valuation (M.take b)).v (x+m)) :
    (valuation (M.take b)).v (x+m) ≤ (valuation (M.take (i+u+1))).v (i+m) := by
  have := start.before
  have := start.rightLen
  have := start.len
  have bound := (start.bound (u+1) (by omega) old (x+m) (by omega) (by omega) nb).2.2
  rw [show x+m+(y-x)=y+m by omega,← Nat.add_assoc x u,stable] at bound
  have peer := bound.2.antisymm bound.1
  obtain ⟨_,map⟩ := (path.root_map hs hv h (by omega) small same (by omega)
    (by omega) (start.root hs hv (by omega) old)).explicit
  have guard := (start.layer.guard (by omega : m < t) (Nat.zero_le m)).mp gd
  have e := (map.high (y+m) (by omega) (by rw [List.length_take];omega)
    ((take_guard (by omega) (by omega)).mpr guard)).2
  have := path.road.1.le
  rw [show y+m+(i-y)=i+m by omega,peer,← Nat.add_assoc i u] at e
  have ot := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans (path.rank.trans_lt small))
  have base := h.sub _ (by omega : y < M.length) ((h.rank _ (by omega)).1.trans small)
  have valid := (hv _ start.size).1.1.ot_v (x+m) (by rw [List.length_take];omega)
  rw [e]
  exact le_shf_self base ot ge valid (ge.trans lt.le)


set_option maxHeartbeats 1100000 in
theorem VisiblePair.inner_impossible (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : PathGuard M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s)
    (v : InnerEnd M y i a r u P) (gap : LayerGap M x a u)
    (f : VisiblePair M x a b u m) : False := by
  have := start.before
  have := start.rightLen
  have := start.len
  have := start.size
  have hy : y < M.length := by omega
  obtain ⟨old,us,op,mid,up,dep⟩ := f.inner_drop H hv h hh prev small start (end'.zero_end H.std) last rep cut v.long gap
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
  obtain ⟨il,r',same,copy⟩ := path.origin_copy H.std hv h small start old replay
  have ge := (path.absorbs H h hh prev small start.bot).2.1
  have len := start.visit_bound H.std hv h small ge front path step
    old (by omega : 0 < u+1) (by omega) copy
  have := v.long
  have row := leaf_slot H.std hv f.left.child f.left.high f.left.leaf.1 f.left.leaf.2.1
  have key := (start.rows (u+1) (by omega) old).keys x le_rfl (by omega)
  rw [show x+(y-x)=y by omega,← Nat.add_assoc x u,row] at key
  have length := congrArg List.length copy
  simp only [Divergence.kids,key,List.length_map,List.length_append,List.length_singleton] at length len
  obtain ⟨A,ea⟩ := (path.move step).sublist
  have tall := high w' (by rw [ea];simp)
  obtain ⟨W,eq,ge'⟩ := tall
  have strong : succ ((valuation (M.take b)).v x) < lev w' := by
    rw [start.same,eq,← add_one_eq_succ (h.sub _ hy ((h.rank _ hy).1.trans small))]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le ge')
  have mid' : entry M 1 (x+u) = entry M 1 x+1 := by
    have := start.layer.weak 0 u old (anc_between start.active (x+u) (by omega) (by omega))
    simp only [Nat.add_zero] at this
    have := (f.left.leaf).2.2
    have := f.left.high
    omega
  rw [ea,List.append_assoc] at front
  obtain ⟨head,target⟩ := f.left.last_target H hv ht start.zero mid'
    (anc_between start.active _ (by omega) (by omega)) safe start.mem (by omega) start.size
    le sub front strong (step.tall _ (by simp : w' ∈ P' ++ [w'])).2.above row (by omega)
  have layer := start.origin_layer old replay
  obtain ⟨hit,shift⟩ := layer.high_leaf H.std f.left mid'
  have ed := leaf_slot H.std hv hit.child hit.high hit.leaf.1 hit.leaf.2.1
  rw [← Nat.add_assoc i' u,ed,List.length_append,List.length_singleton] at length
  apply step.after_conflict H hv ht h hh before sm hit (by omega) shift ed (by omega) sub le target
  have := f.left.high
  have := f.left.old
  have := (mem_children f.left.child).1
  have stable : (valuation (M.take (x+u+1))).v (x+m) = (valuation (M.take (b))).v (x+m) := by
    have mem := zero_take f.left.leaf.1 f.left.leaf.2.1 (by omega : x+u < x+u+1)
    have ht' := index_fixed (Sibling.take (i:=b) H.std) (prior_part hv _)
      (by rw [List.length_take];omega : x+u+1 ≤ (M.take (b)).length) (c:=x+m)
      (by rw [List.take_take,min_eq_left (show x+u < b by omega)];exact List.ne_nil_of_mem mem)
    rw [List.take_take,min_eq_left (show x+u < b by omega)] at ht'
    exact ht'.symm
  have guard := le1_par1_up (le1_self (by omega : x < M.length))
    (par1_of_child (mem_children_iff.mp f.left.child).2 (by omega)) (mem_children f.left.child).2
  have nb : TNB M (x+m) := by
    intro j hp he
    rw [(mem_children_iff.mp f.left.child).2] at hp
    cases hp
    have := bump_e1 he
    omega
  exact path.origin_index H.std hv h small start old same il (by omega) (by omega) guard nb
    stable ge (step.ge.trans_lt sub)


def NestedStable := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
    (StableSlot M x b i k a u m ∧
      (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m)) → False
theorem complete_of_nested_stable (solve : NestedStable) : Complete := by
  apply complete_of_guarded_descent
  intro M p H hv ht safe rk n h hh x b y t prev small lower sharp ih start end' low Q e pivot gt i k a L P w last r s rep u cut v gap old lows src m E slot cases
  rcases cases with run|st
  · obtain ⟨R,front⟩ := pivot.front
    obtain ⟨l,f⟩ := slot.visible_at H hv ht safe h hh prev small start end' front pivot.high last rep cut v gap lower sharp lows src run
    exact f.inner_impossible H hv ht safe h hh prev small start end' front pivot.high last rep cut v gap
  exact solve M p H hv ht safe rk n h hh x b y t prev small lower sharp ih start end' low Q e pivot gt i k a L P w last r s rep u cut v gap old lows src m E slot st

#print axioms complete_of_nested_stable
#print axioms VisiblePair.inner_impossible
#print axioms Layer.high_leaf
#print axioms Chase.origin_index
#print axioms FirstZero.last_target
#print axioms InnerStart.visit_bound
#print axioms Chase.origin_copy
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
