import Inverse.VaultReturnBumpSource

/-! # Cancellation at the final counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem InnerSlot.direct_gain (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ R)
    (last : LastRise M rk y B i k a L P w)
    (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (child : x+u ∈ Ytosk.children M x)
    (sm : rk true a < rk true n) (prev : Before M p rk (rk true a)) :
    (valuation M).o (i+m) < (valuation M).o (a+m) := by
  have xl := start.len
  have xu : x+u < b := by omega
  have := start.before
  have := start.rightLen
  have := v.long
  have := gap.room
  have := last.heart.before
  obtain ⟨D,ed⟩ := slot.source
  obtain ⟨C,ec⟩ := slot.right
  obtain ⟨S,es,_,_⟩ := extend H.std hv (by omega : i+u ≤ M.length) ed
  obtain ⟨T',et,_,_⟩ := extend H.std hv gap.room.le ec
  have len0 := congrArg List.length (v.prior u (by omega) le_rfl)
  have len' := congrArg List.length (v.rows u (by omega) le_rfl)
  simp only [Divergence.kids,ed,ec,List.length_map,List.length_append,List.length_singleton] at len0 len'
  have count : D.length = C.length := by omega
  have bound := v.bound
  rw [Divergence.kids,List.length_map] at bound
  have le : C.length ≤ P.length := by omega
  have fro := kept_rows H.std hv gap.room.le
    (by rw [Divergence.kids,ec,List.length_map,List.length_append,List.length_singleton];omega :
      C.length < (kids (M.take (a+u)) a).length)
  have head' := start.prefix H.std hv len
    (by rw [Divergence.kids,List.length_map];omega : C.length < (kids (M.take (y+u)) y).length)
  rw [v.rows _ (by omega) le_rfl,← List.map_take,← head'] at fro
  obtain ⟨Q,sublist⟩ := (last.path.move last.toVisit).sublist
  have full := front
  rw [sublist, List.append_assoc] at full
  have fix := congrArg (List.take C.length) v.fixed
  rw [← List.map_take] at fix
  rw [full,List.append_assoc,List.take_append_of_le_length le,fix,Divergence.kids,et,
    ← List.map_take,List.take_left] at fro
  obtain ⟨z',R,drop,_⟩ := last.drop
  have old := congrArg (List.take D.length) drop
  rw [Divergence.kids,es,← List.map_take,List.take_left,count,List.take_append_of_le_length le] at old
  have loss := last.toCrossing.loss last.lost
  rw [Divergence.kids,Divergence.kids,es,et,List.map_append,List.map_append,old,fro] at loss
  have rest := loss.cancel
  rw [List.map_cons,List.map_cons] at rest
  by_contra! ge
  have eq := (slot.sub.trans slot.high).antisymm ge
  rw [eq] at rest
  have tail : HighLoss ((valuation M).v a) (S.map (valuation M).o) (T'.map (valuation M).o) := by
    cases rest with
    | greater _ gt => exact (lt_irrefl _ gt).elim
    | skip h => exact h
  have row := earlier_row h hh (by omega : a < M.length) sm
  rw [Divergence.kids,et,List.map_append,List.map_cons] at row
  obtain ⟨e,F,head,big⟩ := tail.head (row_append (a:=z) (row_append (a:=z) row).1
    (P:=[(valuation M).o (a+m)]) (R:=T'.map (valuation M).o)).1
  cases T' with
  | nil => simp at head
  | cons j J =>
    have mem : j ∈ CL M a := by simp [et]
    have fresh : j ∉ CL (M.take (a+u)) a := by
      have ord := cl_sorted M a
      rw [et,← List.singleton_append (x:=a+m),← List.append_assoc,← ec] at ord
      exact fun h' => lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ h' _ List.mem_cons_self)
    rw [List.map_cons] at head
    rw [← (List.cons.inj head).1] at big
    have act := growing_list H.std hv (by omega : a < a+u) gap.room
      (by intro e;exact fresh (e ▸ mem))
    obtain ⟨ch,hn⟩ := gap.direct_drop H.std child act
    have late : a+u ≤ j := le_of_not_gt fun lt => fresh (cl_earlier ch mem lt)
    obtain ⟨high,top⟩ := large_shape H h hh prev sm last.size last.heart.bottom mem big
    have he := t_child_col (sInvXJ_std H.std.1 H.std.2).1 (mem_children_iff.mp (cl_mem_children mem)).2
      (mem_children (cl_mem_children mem)).2 top high ch late
    exact hn ⟨high.trans_eq (e1_of_col he).symm,(e2_of_col he).trans top⟩

set_option maxHeartbeats 800000 in
theorem InnerSlot.next_large (H : Data M p) (hv : Prior M)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ R)
    (last : LastRise M rk y B i k a L P w)
    (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)

    (hl : b < M.length) (opening : Opened M x (x+z') (x+u))
    (same : (valuation M).o (i+m) = (valuation M).o (a+m)) :
    ∃ j T', CL M a = CL (M.take (a+u)) a ++ j::T' ∧
      LargeAt ((valuation M).v a) ((valuation M).o j) ∧
      (valuation (M.take b)).o (x+z') ≤ (valuation M).o j := by
  have xl := start.len
  have xu : x+u < b := by omega
  have := start.before
  have := start.rightLen
  have := v.long
  have := gap.room
  have := last.heart.before
  obtain ⟨D,ed⟩ := slot.source
  obtain ⟨C,ec⟩ := slot.right
  obtain ⟨S,es,_,_⟩ := extend H.std hv (by omega : i+u ≤ M.length) ed
  obtain ⟨T',et,_,_⟩ := extend H.std hv gap.room.le ec
  have len0 := congrArg List.length (v.prior u (by omega) le_rfl)
  have len' := congrArg List.length (v.rows u (by omega) le_rfl)
  simp only [Divergence.kids,ed,ec,List.length_map,List.length_append,List.length_singleton] at len0 len'
  have count : D.length = C.length := by omega
  have bound := v.bound
  rw [Divergence.kids,List.length_map] at bound
  have le : C.length ≤ P.length := by omega
  have fro := kept_rows H.std hv gap.room.le
    (by rw [Divergence.kids,ec,List.length_map,List.length_append,List.length_singleton];omega :
      C.length < (kids (M.take (a+u)) a).length)
  have head' := start.prefix H.std hv len
    (by rw [Divergence.kids,List.length_map];omega : C.length < (kids (M.take (y+u)) y).length)
  rw [v.rows _ (by omega) le_rfl,← List.map_take,← head'] at fro
  obtain ⟨Q,sublist⟩ := (last.path.move last.toVisit).sublist
  have full := front
  rw [sublist, List.append_assoc] at full
  have fix := congrArg (List.take C.length) v.fixed
  rw [← List.map_take] at fix
  rw [full,List.append_assoc,List.take_append_of_le_length le,fix,Divergence.kids,et,
    ← List.map_take,List.take_left] at fro

  obtain ⟨A,ea⟩ := slot.left
  obtain ⟨J,ej⟩ := opening.cut H.std hv xu hl.le
  rw [ea,List.append_assoc,List.singleton_append] at ej
  have keys := (start.rows u v.long len).keys x le_rfl (by omega)
  rw [show x+(y-x)=y by omega,ea] at keys
  rw [keys,List.length_map,List.length_append,List.length_singleton] at len'
  have lc : (A.map (valuation (M.take b)).o).length = (D.map (valuation M).o).length := by
    simp only [List.length_map];omega
  have one := slot.sub.antisymm (slot.high.trans_eq same.symm)
  have two := slot.high.antisymm (same.ge.trans slot.sub)
  obtain ⟨W,R,drop,lt,_⟩ := last.drop
  have lost := last.lost
  rw [Divergence.kids,ej,List.map_append,List.map_cons,List.map_cons,← slot.term] at full
  rw [Divergence.kids,es,List.map_append,List.map_cons,one] at drop
  rw [Divergence.kids,et,List.map_append,List.map_cons,← two,fro,
    show C.length = (A.map (valuation (M.take b)).o).length by rw [lc,List.length_map,count]] at lost
  obtain ⟨mem,y',U,eu,large⟩ := next_term lc (by rw [lc,List.length_map,count];exact le) full drop lt lost
  cases T' with
  | nil => simp at eu
  | cons j T' =>
    rw [List.map_cons] at eu
    rw [← (List.cons.inj eu).1] at large
    exact ⟨j,T',by rw [et,ec,List.append_assoc,List.singleton_append],tall_large (last.tall _ mem).2 large,large⟩



theorem LayerEnd.zero_left (hs : standard M) (hv : Prior M)
    (f : LayerEnd M p n rk x b i a u m z')
    (leaf : x+u ∈ children M (x+z') ∧ entry M 2 (x+u) = 0) :
    FirstZero M x (x+z') (x+u) := by
  have frame := f.frame
  have := frame.inside
  have := frame.len
  obtain ⟨mid,top⟩ := frame.source.high _ frame.left (by omega)
  refine ⟨frame.left,by omega,mid,top,?_,leaf.1,leaf.2,(sInvXJ_std hs.1 hs.2).1.loc.2.1 _ _ top leaf.1⟩
  apply empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),top])
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have eq := BumpAt.mem_bumps.mp (show c ∈ BumpAt.bumps (M.take (x+u)) (x+z') by
    rw [(frame.common hs hv).1];exact cl_mem_children hc)
  exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp hc).2).1 eq.2

theorem LayerEnd.visible (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (f : LayerEnd M p n rk x b i a u m z')
    (leaf : x+u ∈ children M (x+z') ∧ entry M 2 (x+u) = 0)
    (mem : a+z' ∈ CL M a) (order : (valuation (M.take b)).o (x+z') ≤ (valuation M).o (a+z')) :
    VisiblePair M x a b u z' := by
  have frame := f.frame
  have := frame.inside
  have size := frame.gap.room
  obtain ⟨mid,top⟩ := frame.target.high _ frame.right (by omega)
  have empty : CL (M.take (a+u)) (a+z') = [] := by
    by_contra ne
    exact frame.inc.ne (index_fixed H.std hv size.le ne).symm
  have sm := (rank_at_child h mem).trans hr
  have left := f.zero_left H.std hv leaf
  have eq := frame.toIndexSlot.layer_equal H.std hv h hr frame.source frame.target frame.len frame.size
    size frame.base f.balance
  refine ⟨left,mid,top,frame.right,?_,empty,mem,eq.symm,frame.above,order⟩
  apply growing_list H.std hv (by omega) size
  intro e
  have above := (left.above H.std hv frame.len frame.size).trans_le order
  rw [(output h hh (by omega) sm).1,e,empty,eq] at above
  exact lt_irrefl _ above


theorem InnerSlot.opened (hs : standard M) (hv : Prior M)
    (slot : InnerSlot M x b y i k a u m E) (lt : m < j)
    (f : FirstZero M x (x+j) (x+u)) : Opened M x (x+j) (x+u) := by
  refine ⟨f.child,f.old,f.high,f.bot,?_,?_⟩
  · obtain ⟨A,ea⟩ := slot.left
    have ord := cl_sorted (M.take (x+u)) x
    rw [ea] at ord ⊢
    intro mem
    have he := (List.mem_append.mp mem).resolve_right (by simp;omega)
    have := (List.pairwise_append.mp ord).2.2 _ he _ List.mem_cons_self
    omega
  rw [leaf_slot hs hv f.child f.high f.leaf.1 f.leaf.2.1]
  simp

theorem LayerEnd.leaf (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ R)
    (last : LastRise M rk y B i k a L P w)
    (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (end' : LayerEnd M p n rk x b i a u m z')
    (empty : CL (M.take (a+u)) (a+m) = []) (small : rk true y < rk true n)
    (prev : Before M p rk (rk true y)) :
    x+u ∈ children M (x+z') ∧ entry M 2 (x+u) = 0 := by
  rcases end'.shape with child|leaf
  case inr => exact leaf
  have := slot.inside
  have := slot.pos
  have := gap.room
  have := last.heart.before
  have path := last.path.move last.toVisit
  have sm := path.rank.trans_lt small
  have prev : Before M p rk (rk true a) := fun nn lt => prev nn (lt.trans_le path.rank)
  have frame := end'.frame
  have gain := slot.direct_gain H hv h hh start len front last v gap child sm prev
  have nil : CL M (a+m) = [] := by
    by_contra ne
    have deep := growing_list H.std hv (by omega : a+m < a+u) gap.room
      (by rwa [empty] : CL M (a+m) ≠ CL (M.take (a+u)) (a+m))
    exact not_anc_sib slot.children.1 child (by omega) (gap.pull slot.inside deep)
  rw [(output h hh (by omega) ((rank_at_child h slot.first).trans (last.path.rank.trans_lt small))).1,
    (output h hh (by omega) ((rank_at_child h slot.second).trans sm)).1,nil,
    ← end'.trail.bound.eq] at gain
  rcases psi_lt_psi_z_iff.mp gain with lt|⟨_,lt⟩
  · exact (lt.not_ge end'.trail.bound.le).elim
  exact ((z_le _).not_gt lt).elim



theorem InnerSlot.visible_at (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : PathGuard M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (lower : Broad.BelowRank M rk (rk true y)) (sharp : Broad.Sharp M rk (rk true y))
    (low : LowBound M x b a u) (source : SourceBound M i a u)
    (run : IndexSlot M rk x b a u m) :
    ∃ l, VisiblePair M x a b u l := by
  have empty : CL (M.take (a+u)) (a+m) = [] :=
    of_not_not fun ne => run.inc.ne (index_fixed H.std hv gap.room.le ne).symm
  obtain ⟨l,le,f⟩ := layer_trail_from H hv ht safe h hh prev small start end' front high last rep cut
    v gap slot lower sharp low source le_rfl run (cl_mem_children slot.first)
    ((h.rank _ (mem_children (cl_mem_children slot.first)).2).1.trans (rank_at_child h slot.first))
  have leaf := f.leaf H hv h hh start (by omega) front last v gap slot empty small prev
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt small
  refine ⟨l,?_⟩
  have visible := f.visible H hv h hh hr leaf
  rcases le.eq_or_lt with rfl|lt
  · exact visible slot.second (slot.term.symm.trans_le slot.high)
  have frame := f.frame
  have := gap.room
  have := frame.inside
  have := last.heart.before
  have triple := f.trail.triple lt
  have same : (valuation M).o (i+m) = (valuation M).o (a+m) := by
    apply (slot.sub.trans slot.high).antisymm
    by_contra! gain
    rw [(output h hh (by omega) ((rank_at_child h slot.first).trans (last.path.rank.trans_lt small))).1,
      (output h hh (by omega) ((rank_at_child h slot.second).trans hr)).1,triple.empty H.std,
      ← f.trail.bound.eq] at gain
    rcases psi_lt_psi_z_iff.mp gain with low|⟨_,low⟩
    · exact low.not_ge f.trail.bound.le
    exact (z_le _).not_gt low
  have opening := slot.opened H.std hv lt (f.zero_left H.std hv leaf)
  obtain ⟨e,T',he,big,ord⟩ := slot.next_large H hv start (by omega) front last v gap frame.size opening same
  have mem : e ∈ CL M a := by simp [he]
  have prev : Before M p rk (rk true a) := fun nn h' => prev nn (h'.trans_le path.rank)
  obtain ⟨high,top⟩ := large_shape H h hh prev hr last.size last.heart.bottom mem big
  have child := frame.right
  have hidden : a+l ∉ CL (M.take (a+u)) a := by
    obtain ⟨C,eq⟩ := slot.right
    have ord := cl_sorted (M.take (a+u)) a
    rw [eq] at ord ⊢
    intro mem
    have mem' := (List.mem_append.mp mem).resolve_right (by simp;omega)
    have := (List.pairwise_append.mp ord).2.2 _ mem' _ List.mem_cons_self
    omega
  have late := first_new H.std hv child (by omega : a+l < a+u) gap.room.le le_rfl
    (by rw [List.take_length];exact he : CL (M.take M.length) a = CL (M.take (a+u)) a ++ e::T')
  have ch := cl_mem_children mem
  have col' := t_child_col (sInvXJ_std H.std.1 H.std.2).1 (mem_children_iff.mp ch).2
    (mem_children ch).2 top high child late
  have mid := (frame.target.high _ child (by omega)).1
  have sub := frame.toIndexSlot.layer_equal H.std hv h hr frame.source frame.target frame.len frame.size
    gap.room frame.base f.balance
  have above := (opening.above H.std hv frame.len frame.size).trans_le ord
  rw [sub] at above
  have ident := first_at_full H hv h hh hr lower path.rank child mid (by omega) gap.room hidden
    (frame.small.trans hr) he col' above
  subst e
  exact visible mem ord


#print axioms InnerSlot.visible_at
#print axioms LayerEnd.leaf
#print axioms LayerEnd.visible
#print axioms InnerSlot.direct_gain
#print axioms InnerSlot.next_large
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
