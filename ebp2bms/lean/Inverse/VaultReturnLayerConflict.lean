import Inverse.VaultReturnLayerSource

/-! # A visit copying a high exit cannot lower its summand -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


set_option maxHeartbeats 850000 in
theorem ExitPoint.layer_order (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (start : StrictWindow M x b y t) (before : q < t)
    (f : ExitPoint M x (x+m) (x+q)) (next : x+q+1 ∈ children M x)
    (sync : BranchStep M y i (q+1) ((valuation M).v y) ((valuation M).v i))
    (layer : Layer M x i (q+1)) (il : i+q+1 < M.length)
    (ge : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (lo : (valuation M).v i < (valuation (M.take b)).v (x+m))
    (order : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (i+q))
    (hn : CL (M.take b) (x+m) ≠ []) (nb' : TNB M (x+m))
    (count : x+m ∈ CL (M.take b) x)
    (sm : rk true (i+m) < rk true n) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := f.path.le
  have := (mem_children f.child).1
  have := sync.explicit.1
  have pos : 1 < q+1 := by omega
  have structural := start.structural pos before sync
  have oi := (hv _ il).1.1.ot_v _ (by rw [List.length_take];omega : i < (M.take (i+q+1)).length)
  rw [Nat.add_assoc i q,sync.1] at oi
  by_contra deny
  apply deny
  have br : HighBranch M x (x+q+1) := by
    cases e : upg M (x+q) with
    | none =>
      have keep := quiet_good (Sibling.take (i:=b) hs) (prior_part hv _) (hv _ start.size).1.1
        (show x+q+1 ∈ children (M.take b) x by rw [children_take,List.mem_filter];exact ⟨next,decide_eq_true (by omega)⟩)
        (by rw [Nat.add_sub_cancel,upg_take M (by omega),e]) count (by omega)
      rw [List.take_take,min_eq_left (by omega),Nat.add_assoc x q] at keep
      have lower := (start.floor hs hv before pos sync oi (by rwa [← start.same])
        (by omega : x < x+m) (by omega) ((nb_cut (by omega)).mpr nb')).1
      rw [keep,show x+m+(i-x)=i+m by omega] at lower
      have := H.len
      exact False.elim (by
        apply deny
        exact lower.trans ((prior_le hs hv (by omega : i+m < i+q+1) (by omega : i+q+1 ≤ p) (by omega)).trans
          ((grow H h hh (by omega : i+m < p)).1 sm)))
    | some j =>
      obtain ⟨p',h',par,col',_⟩ := upg_spec e
      rw [f.par] at h'
      cases h'
      have X := (sInvXJ_std hs.1 hs.2).1
      obtain rfl : j = x+q+1 := by
        by_contra ne
        have := upg_climb_e0 e ne
        have := e0_of_col col'
        have := X.r0p _ _ (mem_children_iff.mp next).2
        omega
      refine ⟨anc0_of_child next,?_⟩
      intro c hc l
      rcases l.eq_or_lt with rfl|l
      · exact ⟨T0H10Core.par1_row_eq_succ X.r1s par,(e2_of_col col').trans (by rw [start.zero])⟩
      exact start.left.high _ hc (by omega)
  have st := Sibling.take (i:=b) hs
  have good := (hv b start.size).1.1
  have prior := prior_part hv b
  have left : Structural.BranchExit (M.take b) x (x+m) (x+q) := by
    refine ⟨?_,anc0_to_take f.path (by omega),?_⟩ <;> rw [children_take,List.mem_filter]
    · exact ⟨f.child,decide_eq_true (by omega)⟩
    exact ⟨next,decide_eq_true (by omega)⟩
  have lt' : x+q+1 < (M.take b).length := by rw [List.length_take];omega
  have eq : (M.take b).take (x+q+1) = M.take (x+(q+1)) := by
    rw [List.take_take,min_eq_left (by omega)];rfl
  have root : (valuation ((M.take b).take (x+q+1))).v x = (valuation (M.take b)).v x :=
    read_prefix st prior (by omega : x+q < x+q+1) (by omega) lt'.le (.inl (by
      rw [par_take _ 1 _ (by omega),par_take M 1 _ (by omega),f.par]))
  have sz : i+(q+1) < M.length := by omega
  have shift : x+(i-x)=i := by omega
  have guard : TRIO.le1 M x (x+(q+1)-1) := by
    rw [← Nat.add_assoc,Nat.add_sub_cancel]
    exact le1_par1_up (le1_self (by omega)) f.par (by omega)
  have link : Structural.BranchBound (M.take b) M x (x+m) (x+q) (i-x) := by
    refine ⟨st,prior,good,hs,hv,left,lt',by omega,?_,root,by rwa [shift],?_,?_,?_⟩
    · rw [eq,show x+q+1+(i-x)=i+(q+1) by omega,shift,start.same]
      exact structural
    · rwa [show x+q+(i-x)=i+q by omega]
    · intro j path' nb
      have jl := left.bounded lt' path'
      have := path'.le
      have localMap := start.same_shift pos before guard sync (by omega : x < j) (by omega)
        ((nb_cut (by omega)).mp nb)
      rw [show x+q+1+(i-x)=i+(q+1) by omega]
      exact left.aligned lt' st prior good (br.take (by omega : x+q+1 < b)) le_rfl
        (by rw [entry_take M 2 (by omega),start.zero]) oi ge ab lo hn (by rw [eq];exact localMap) path' nb
    intro j k path' lt le hp gt
    exact layer.rise_child hs (by omega) ((Nat.le_add_right _ _).trans path'.le) lt (by omega) hp gt
  have nb : TNB (M.take b) (x+m) := by
    intro j hp e
    rw [(mem_children_iff.mp left.child).2] at hp;cases hp
    obtain ⟨mid,_⟩ := (br.take (by omega : x+q+1 < b)).high _ left.child (by omega)
    have := bump_e1 e
    omega
  have dec := sm
  rw [← show x+m+(i-x)=i+m by omega] at dec
  have result := link.compare H h hh hn nb dec
  rw [show x+m+(i-x)=i+m by omega] at result
  exact result


theorem Chase.origin_row (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (old : u < t)
    (path : Chase M rk y B i L) (replay : y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v)
    (pos : 0 < q) (le : q ≤ u) :
    kids (M.take (i+q)) i = (kids (M.take (y+q)) y).map
      (sh ((valuation M).v y) ((valuation M).v i)) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have r' : y = i ∨ ∃ r v, Replay M y y i r v ∧ p < v := by
    rcases replay with e|⟨r,v,f,l⟩
    · exact .inl e
    exact .inr ⟨r,v,f,by omega⟩
  exact (path.origin_copy hs hv h small start (by omega) r').2.choose_spec.2

set_option maxHeartbeats 1250000 in
theorem Visit.layer_conflict (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (old : u < t)
    (path : Chase M rk y B i L) (step : Visit M rk i k a q L P w)
    (replay : y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v)
    (pt : ExitPoint M x (x+m) (x+u)) (inside : m < u)
    (eq : CL (M.take (x+u)) x = D ++ [x+m])
    (seen : CL (M.take (x+u)) (x+m) ≠ [])
    (lt : (valuation M).v a < (valuation (M.take b)).v (x+m))
    (low : (valuation (M.take b)).v (x+u) ≤ (valuation M).v a) : False := by
  have hs := H.std
  have := start.before
  have := start.len
  have := start.rightLen
  have bl := start.size
  have xm := (mem_children pt.child).1
  have long : 1 < u := by omega
  have hr := path.rank.trans_lt small
  have prior : Before M p rk (rk true i) := fun nn l => prev nn (l.trans_le path.rank)
  have ge := (path.absorbs H h hh prev small start.bot).2.1
  have ab := (path.absorbs H h hh prev small start.bot).2.2
  obtain ⟨il,r',same,_⟩ := path.origin_copy hs hv h small start old replay
  have layer := start.origin_layer old replay
  have hi : y < M.length := by omega
  have sync := path.root_map hs hv h (by omega) small same (by omega) (by omega)
    (start.root hs hv (by omega) old)
  obtain ⟨hm,top⟩ := start.left.high _ pt.child (by omega)
  have next : x+u+1 ∈ children M x := by
    apply branch_boundary pt.child pt.path (anc_between start.active _ (by omega) (by omega)) (by omega)
    intro deep
    have jump := pt.jump hs start.zero hm top (by omega) deep
    exact (low.trans_lt lt).ne (left_jump hs hv bl (by omega) jump)
  have copy := path.origin_row hs hv h small start old replay (by omega : 0 < u) le_rfl
  have len := start.visit_bound hs hv h small ge front path step old.le (by omega) (by omega) copy
  have keys := (start.rows u long old.le).keys x le_rfl (by omega)
  rw [show x+(y-x)=y by omega,eq,List.map_append,List.map_singleton,show x+m+(y-x)=y+m by omega] at keys
  have sizes (j) (pos : 0 < j) (le : j ≤ u) :
      (CL (M.take (i+j)) i).length = (CL (M.take (y+j)) y).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length
      (path.origin_row hs hv h small start old replay pos le)
  have size := sizes u (by omega) le_rfl
  simp only [Divergence.kids,keys,List.length_map,List.length_append,List.length_singleton] at size len
  rcases nil_or_snoc (CL (M.take (i+u)) i) with nil|⟨F,c,ec⟩
  · simp [nil] at size
  have sub : HeartMatch M y i r' u := fun _ he => same _ (by omega)
  obtain ⟨m',_,_,em,ee⟩ := sub.last_slot hs hv (by omega) (by omega) sizes keys ec
  rw [show c=i+m by omega] at ec
  rw [ec,List.length_append,List.length_singleton] at size
  obtain ⟨R,er⟩ := short_cl hs hv (by omega : x+u ≤ b) bl.le x
  rw [eq,List.append_assoc,List.singleton_append] at er
  obtain ⟨S,full⟩ := (path.move step).sublist
  have tall := (step.tall w (by simp)).2.above
  have tall' := high w (by rw [full];simp)
  have es := front
  rw [full,List.append_assoc,Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at es
  have dl : D.length = P.length := by
    by_contra ne
    have late := congrArg (List.drop (D.length+1)) es
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (show w ∈ R.map (valuation (M.take b)).o by rw [late];simp)
    have col : e ∈ CL (M.take b) x := by simp [er,he]
    obtain ⟨j,hj⟩ := start.mem
    obtain ⟨mid,bot,_⟩ := high_in_prefix hs hv safe bl hj start.zero col (by
      obtain ⟨W,ew,hw⟩ := tall'
      rw [start.same,ew,← add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans small))]
      exact add_lt_add_left _ ((by decide : one < omega one).trans_le hw))
    have st := Sibling.take (i:=b) hs
    rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    have late' : LateHigh M x b a e := ⟨col,mid,bot,tall⟩
    obtain ⟨_,jump,above⟩ := late'.jump H hv ht bl start.zero pt
      ((sib_order (cl_sorted _ _) er).2 _ he) next
    exact above.not_ge ((left_jump hs hv bl (by omega) jump).symm.trans_le low)
  obtain ⟨J,ej,_⟩ := extend hs hv (by omega : i+u ≤ M.length) ec
  have mem : i+m ∈ CL M i := by simp [ej]
  have sm := (rank_at_child h mem).trans hr
  have := H.len
  have guard := le1_par1_up (le1_self (by omega))
    (par1_of_child (mem_children_iff.mp pt.child).2 (by omega)) (mem_children pt.child).2
  have nb : TNB M (x+m) := by
    intro j hp he
    rw [(mem_children_iff.mp pt.child).2] at hp
    cases hp
    have := bump_e1 he
    omega
  have stable : (valuation (M.take (x+u+1))).v (x+m) = (valuation (M.take b)).v (x+m) := by
    have test (j) (l : x+u ≤ j) (jl : j ≤ M.length) :
        (valuation M).v (x+m) = (valuation (M.take j)).v (x+m) := by
      obtain ⟨R',er'⟩ := short_cl hs hv l jl (x+m)
      exact index_fixed hs hv jl (by simp [er',seen])
    exact (test _ (by omega) (by omega)).symm.trans (test _ (by omega) bl.le)
  have sub' := path.origin_index hs hv h small start old same il (by omega) inside guard nb stable ge
    (step.ge.trans_lt lt)
  have gt : (valuation M).v a < (valuation M).v (i+m) := by
    apply (lt.trans_le sub').trans_le
    rcases il.lt_or_eq with l|e
    · exact (prior_v_le hs hv (by omega : i+m < i+u+1)
        (by omega : i+u+1 ≤ p) (by omega)).trans ((grow H h hh (by omega : i+m < p)).2
          ((h.rank _ (by omega)).1.trans sm))
    rw [e,List.take_length]
  have early := lt_of_le_of_ne (step.after h hh hr ej (by omega))
    (by intro e;rw [e,step.value] at gt;exact lt_irrefl _ gt)
  have other := layer.exit_point hs pt (by omega)
  have room : i+u < k := by
    by_contra! le
    exact not_anc_sib other.child (cl_mem_children step.child) early.ne (anc_between other.path k early.le le)
  have := (mem_children (cl_mem_children step.child)).2
  have md := layer.along 0 m (by omega) guard
  simp only [Nat.add_zero] at md
  have ceiling := step.exit_floor H hv ht h hh prior hr other (by omega)
    ((layer.bot _ (by omega)).trans top) (by omega)
    (other.rank hs hv h.rank (by omega) mem) early gt
  obtain ⟨e,T',drop,strict,_⟩ := step.drop
  rw [Divergence.kids,ej,List.map_append,List.map_cons] at drop
  have bad := ((prefix_slot drop (by simp;omega)).2.trans_lt strict).trans_eq (prefix_slot es (by simp;omega)).2.symm
  apply bad.not_ge
  obtain ⟨R',er'⟩ := short_cl hs hv (by omega : x+u ≤ b) bl.le (x+m)
  rw [← start.same] at ge ab
  exact pt.layer_order H hv h hh start old next sync layer (by omega) ge ab (step.ge.trans_lt lt)
    (low.trans ceiling) (by simp [er',seen]) nb (by simp [er]) sm


theorem InnerSlot.guard (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : PathGuard M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (st : StableSlot M x b i k a u m)
    (active : Anc0 M (x+m) (x+u)) : PathGuard M x b a u := by
  have all := last.path.move last.toVisit
  apply end'.follow H.std hv start all rep.final.toFit cut gap.room
  intro old bot par dep up
  have pt : ExitPoint M x (x+m) (x+u) := ⟨slot.children.1,active,par,bot⟩
  have hp := (start.layer.parent_iff H.std old (k:=0)).mp par
  have mid := T0H10Core.par1_row_eq_succ (sInvXJ_std H.std.1 H.std.2).1.r1s hp
  have := slot.inside
  have := slot.pos
  have := start.rightLen
  have := start.layer.depth u old
  have path := (start.layer.anc old (Nat.zero_le u)).mp ((anc0_of_child pt.child).trans active)
  have := anc0_e0_lt path (by omega)
  simp only [Nat.add_zero] at this mid
  have fit : Fit M y a (r+1) u := by rw [show u=s by omega];exact rep.final.toFit
  obtain ⟨i',k',a',q,D',P',w',path',step,tail,replay,bound⟩ :=
    all.inner_origin H.std hv h (by omega) small
      (by omega : entry M 0 (y+u) = entry M 0 y + (entry M 0 (y+u) - entry M 0 y))
      mid ((start.layer.bot _ old).trans bot) fit gap.room (by omega) up
  obtain ⟨e,he,em,ev⟩ := tail.guard_from (le1_self step.size)
  refine ⟨e,he,bound.trans_eq em.symm,?_⟩
  rw [ev]
  by_contra! low
  have sm := step.smaller.trans (path'.rank.trans_lt small)
  have pre : Before M p rk (rk true a') := fun nn lt => prev nn ((lt.trans step.smaller).trans_le path'.rank)
  have lt := (tail.absorbs H h hh pre sm step.next.bottom).2.1.trans_lt st.above
  obtain ⟨A,eq⟩ := slot.left
  exact step.layer_conflict H hv ht safe h hh prev small start front high old path' replay pt slot.inside
    eq st.left lt low


structure Layered.Span (M : Mat) (x b i k a u m : Nat) : Prop where
  stable : StableSlot M x b i k a u m
  frame : Layered.StableFrame M x b a (entry M 1 a - entry M 1 x) u m
  bound : BranchBounds M x b a u m
  active : Anc0 M (x+m) (x+u)
  guard : PathGuard M x b a u
  shorter : ∀ q, q ≤ u → m < q → CL (M.take (x+q)) (x+m) ≠ [] →
    Anc0 M (x+m) (x+q) → BranchBounds M x b a q m

def NestedActive := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
    Layered.Span M x b i k a u m → False

theorem complete_of_layer_active (solve : NestedActive) : Complete := by
  apply complete_of_nested_stable
  intro M p H hv ht safe rk n h hh x b y t prev small lower sharp ih start end' low Q e pivot gt i k a L P w last r s rep u cut v gap old lows src m E slot cases
  obtain ⟨st,_⟩ := cases
  obtain ⟨R,front⟩ := pivot.front
  have len : u ≤ t := by omega
  have frame := slot.frame H hv ht h hh prev small start len last v gap st
  have bound := slot.bounds H hv ht safe h hh prev small start len front last v gap st
  have active := slot.active_branch H hv ht safe h hh prev small start end' front pivot.high
    last rep cut v gap lower sharp lows src st frame bound
  have guard := slot.guard H hv ht safe h hh prev small start end' front pivot.high last rep cut gap st active
  have span : Layered.Span M x b i k a u m :=
    ⟨st,frame,bound,active,guard,fun _ => slot.short_bounds H hv h hh prev small start len last v st⟩
  exact solve M p H hv ht safe rk n h hh x b y t prev small lower sharp ih start end' low Q e pivot gt i k a L P w last r s rep u cut v gap old lows src m E slot span

#print axioms complete_of_layer_active
#print axioms InnerSlot.guard
#print axioms Visit.layer_conflict
#print axioms ExitPoint.layer_order
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
