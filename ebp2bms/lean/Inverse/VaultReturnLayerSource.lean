import Inverse.VaultReturnLayerSeek

/-! # Lift an exit comparison through both intermediate evaluations -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


set_option maxHeartbeats 950000 in
theorem SharedRoot.source_le
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : SharedRoot M x b i k a u m)
    (bound : BranchBounds M x b a u m)
    (path : Anc0 M (x+m) (x+q)) (ql : q < u)
    (next : x+q+1 ∈ children M x)
    (order : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (i+q)) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := last.heart.before
  have := v.size
  have := v.long
  have := v.before
  have := f.inside
  have := f.pos
  have sm := last.path.rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have il : i+u < M.length := by omega
  have maps := v.maps hs hv h small start.toInnerStart len last v.long le_rfl
  have yi := maps.1.explicit.1

  have le := path.le
  have cl := (start.layer.prefix len).join (v.start.layer yi il.le)
  have child := (cl.child_iff hs f.inside).mpr (cl_mem_children f.counted)
  have pos : 1 < q+1 := by omega
  have pre : q+1 ≤ u := by omega
  have before := pre.trans len
  have sync := (v.maps hs hv h small start.toInnerStart len last pos pre).1
  have layer := (start.layer.prefix len).join (v.start.layer yi il.le)
  have structural := start.structural pos before sync
  have st := Sibling.take (i:=b) hs
  have good := (hv b start.size).1.1
  have prior := prior_part hv b
  have left : Structural.BranchExit (M.take b) x (x+m) (x+q) := by
    refine ⟨?_,anc0_to_take path (by omega),?_⟩ <;> rw [children_take,List.mem_filter]
    · exact ⟨child,decide_eq_true (by omega)⟩
    exact ⟨next,decide_eq_true (by omega)⟩
  have lt' : x+q+1 < (M.take b).length := by rw [List.length_take];omega
  have eq : (M.take b).take (x+q+1) = M.take (x+(q+1)) := by
    rw [List.take_take,min_eq_left (by omega)];rfl
  have root : (valuation ((M.take b).take (x+q+1))).v x = (valuation (M.take b)).v x :=
    by
      have := (start.left.high _ child (by omega)).1
      have hp := par1_of_child (mem_children_iff.mp child).2 (by omega)
      exact read_prefix st prior (by omega : x+m < x+q+1) (by omega) lt'.le (.inl (by
        rw [par_take _ 1 _ (by omega),par_take M 1 _ (by omega),hp]))
  have sz : i+(q+1) < M.length := by omega
  have shift : x+(i-x)=i := by omega
  have base := (last.path.absorbs H h hh prev small start.bot)
  obtain ⟨_,ge,ab⟩ := base
  have le' := ge
  rw [← start.same] at ge ab
  have oi := h.sub _ (last.heart.before.trans last.size)
    ((h.rank _ (last.heart.before.trans last.size)).1.trans sm)
  have lo := lt.trans f.above
  have open' := f.seen
  obtain ⟨R,row⟩ := short_cl hs hv (by omega : x+u ≤ b) start.size.le (x+m)
  have hn : CL (M.take b) (x+m) ≠ [] := by rw [row];simp [open']
  have mem := f.counted
  have link : Structural.BranchBound (M.take b) M x (x+m) (x+q) (i-x) := by
    refine ⟨st,prior,good,hs,hv,left,lt',by omega,?_,root,by rwa [shift],?_,?_,?_⟩
    · rw [eq,show x+q+1+(i-x)=i+(q+1) by omega,shift,start.same]
      exact structural
    · rwa [show x+q+(i-x)=i+q by omega]
    · intro j path' nb
      have jl := left.bounded lt' path'
      have := path'.le
      have sub := anc0_of_take path'
      have nb' := (nb_cut (by omega : j < b)).mp nb
      have lower := start.floor hs hv before pos sync oi le' (by omega : x < j) (by omega)
        ((nb_cut (by omega)).mpr nb')
      have upper := bound j sub (by omega) ((nb_cut (by omega)).mpr nb')
      have mid := v.link_step hs hv h small start.toInnerStart len last
      have ij : i < j+(i-x) := by omega
      have size : j+(i-x) < (M.take (i+u)).length := by rw [List.length_take];omega
      have copy :
          (valuation (M.take (i+u))).o (j+(i-x)) ≤ (valuation (M.take (a+u))).o (j+(a-x)) ∧
          (valuation (M.take (i+u))).v (j+(i-x)) ≤ (valuation (M.take (a+u))).v (j+(a-x)) := by
        rw [show j+(a-x)=j+(i-x)+(a-i) by omega]
        by_cases gd : TRIO.le1 (M.take (i+u)) i (j+(i-x))
        · obtain ⟨o,w⟩ := mid.explicit.2.high _ ij size gd
          have val := (hv _ il).1.1
          have above := guard_high (Sibling.take hs) val gd ij
          rw [maps.1.1] at above
          rw [o,w]
          exact ⟨le_sh oi vu lt.le (val.ot_o _ size),le_shf_self oi vu lt.le (val.ot_v _ size) above.le⟩
        obtain ⟨o,w⟩ := mid.explicit.2.low _ ij size gd
        exact ⟨o.ge,w.ge⟩
      rw [eq,show x+q+1+(i-x)=i+(q+1) by omega]
      have lens : j+(i-x) < i+(q+1) := by omega
      have len' : i+(q+1) ≤ i+u := by omega
      exact ⟨fun e => ((prior_le hs hv lens len' il).trans (copy.1.trans upper.1.upper)).antisymm
        (e.ge.trans lower.1),fun e => ((prior_v_le hs hv lens len' il).trans
          (copy.2.trans upper.2.upper)).antisymm (e.ge.trans lower.2.1)⟩
    intro j k path' lt le hp gt
    exact layer.rise_child hs (by omega) ((Nat.le_add_right _ _).trans path'.le) lt (by omega) hp gt
  have nb : TNB (M.take b) (x+m) := by
    intro j hp e
    rw [(mem_children_iff.mp left.child).2] at hp;cases hp
    have := (start.left.high _ child (by omega)).1
    have bad := bump_e1 e
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at bad
    omega
  have dec := (rank_at_child h mem).trans sm
  rw [← show x+m+(i-x)=i+m by omega] at dec
  have result := link.compare H h hh hn nb dec
  rw [show x+m+(i-x)=i+m by omega] at result
  exact result


theorem InnerSlot.after_exit (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : PathGuard M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (lower : Broad.BelowRank M rk (rk true y))
    (lt : m < l) (f : LayerEnd M p n rk x b i a u q l)
    (same : (valuation M).o (i+m) = (valuation M).o (a+m)) : False := by
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt small
  have prior : Before M p rk (rk true a) := fun nn h' => prev nn (h'.trans_le path.rank)
  have frame := f.frame
  have := gap.room
  have := frame.inside
  rcases f.shape with child|leaf
  · exact (slot.direct_gain H hv h hh start (by omega) front last v gap child hr prior).ne same
  apply VisiblePair.inner_impossible H hv ht safe h hh prev small start end' front high last rep cut v gap (m:=l)
  have visible := f.visible H hv h hh hr leaf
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

theorem Layer.exit_point (hs : standard M) (g : Layer M x i u)
    (ex : ExitPoint M x (x+m) (x+q)) (old : q < u) : ExitPoint M i (i+m) (i+q) := by
  have := ex.path.le
  exact ⟨(g.child_iff hs (by omega : m < u)).mp ex.child,
    (g.anc old (by omega : m ≤ q)).mp ex.path,(g.parent_iff hs old (k:=0)).mp ex.par,
    (g.bot q old).trans ex.bot⟩


set_option maxHeartbeats 950000 in
theorem InnerSlot.past_result (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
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
    (st : StableSlot M x b i k a u m)
    (frame : Layered.StableFrame M x b a d u m)
    (bound : BranchBounds M x b a u m)
    (off : ¬ Anc0 M (x+m) (x+u))
    (pt : PastNode M x u m q) (bot : entry M 2 (x+q) = 0)
    (growth : PastChange M rk x b a u q n false) (sub : rk false (a+q) < rk true a)
    (stop : u = q+1 ∨ ¬ Anc0 M (x+m) (x+q+1)) :
    (valuation (M.take b)).v (x+q) = (valuation M).v (a+q) ∧
    (valuation (M.take b)).o (x+m) < (valuation M).o (a+m) := by
  have := frame.len
  have := frame.size
  have := gap.room
  have := last.heart.before
  have := pt.old
  have := pt.path.le
  have := slot.pos
  have := frame.inside
  have len : u ≤ t := by omega
  have il : i+u < M.length := by omega
  have sm := last.path.rank.trans_lt small
  have all := last.path.move last.toVisit
  have hr := all.rank.trans_lt small
  have before := (v.maps H.std hv h small start.toInnerStart len last v.long le_rfl).1.explicit.1
  have sync := (start.layer.prefix len).join (v.start.layer before il.le)
  have left := Layered.PastNode.rank H.std hv h.rank pt sync slot.first bot
  have right := Layered.PastNode.rank H.std hv h.rank pt gap.toLayer slot.second bot
  have sh := slot.shared H hv h small start len last v st le_rfl slot.inside st.left
  have next := branch_boundary frame.left pt.path (anc_between frame.active _ (by omega) (by omega))
    (by omega) (stop.elim (fun e => by rw [show x+q+1=x+u by omega];exact off) id)
  have finish (le : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (i+q))
      (ne : (valuation M).o (i+m) ≠ (valuation M).o (a+m)) :
      (valuation (M.take b)).o (x+m) < (valuation M).o (a+m) :=
    (sh.source_le H hv h hh prev small start len last v bound pt.path pt.old next le).trans_lt
      ((slot.sub.trans slot.high).lt_of_ne ne)
  rcases lt_or_eq_of_le (show q+1 ≤ u by omega) with early|eq
  · obtain ⟨exit,jump,run⟩ := Layered.PastNode.outside H hv h frame bound pt growth bot sub early
      (stop.resolve_left early.ne')
    have src := sync.exit_point H.std exit pt.old
    have peer := (sync.child_iff H.std early).mp run.left
    obtain ⟨mid,top⟩ := v.source.high _ peer (by omega)
    have jump' := src.forward H.std last.heart.zero peer mid top
    obtain ⟨lt,val⟩ := src.rank_forward H.std h sm left jump' (by omega)
    obtain ⟨l,le,f⟩ := layer_trail_from H hv ht safe h hh prev small start end' front high last rep cut v gap slot lower sharp low source
      (by omega) run peer lt
    have eq := f.trail.bound
    have tgt := gap.toLayer.exit_point H.std exit pt.old
    obtain ⟨mid',top'⟩ := v.target.high _ run.right (by omega)
    have jump2 := tgt.forward H.std last.heart.bottom run.right mid' top'
    have tval := (tgt.rank_forward H.std h hr right jump2 (by omega)).2
    have lval := left_jump H.std hv frame.size (by omega) jump
    exact ⟨lval.trans (eq.eq.trans tval.symm),finish (lval.trans_le (eq.le.trans_eq val.symm))
      (slot.after_exit H hv ht safe h hh prev small start end' front high last rep cut v gap lower (by omega) f)⟩
  have direct : x+u ∈ Ytosk.children M x := by rw [← eq];exact next
  have ne := (slot.direct_gain H hv h hh start len front last v gap direct hr
    (fun nn lt => prev nn (lt.trans_le all.rank))).ne
  have rightZero := (gap.bot _ pt.old).trans bot
  have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := growth.gain
  have below : LowerLink M x (x+q) := by
    cases e : upg M (a+q) with
    | none => exact (gain.ne (plain H.std hv gap.room.le (by omega) rightZero e).symm).elim
    | some j =>
      have fs : Layered.StableFrame M x b a d (q+1) m := by rw [eq];exact frame
      exact fs.end_low H.std last.heart.bottom next e
  have low' := (low q (by omega) pt.old below bot (by rw [show a+u-1=a+q by omega];exact .refl _)).1
  have source' := source q (by omega) pt.old ((sync.lower pt.old (Nat.zero_le q)).mp below)
    ((sync.bot _ pt.old).trans bot)
  have a1 := lev_le_of_le low'
  have a2 := lev_le_of_le source'
  have lhs := Sibling.take (i:=b) H.std
  have lval := o_cl_eq (consistent lhs.1 lhs.2) (hv _ frame.size).1.1
    (by rw [List.length_take];omega : x+q < (M.take b).length)
  have tval := (output h hh (by omega : a+q < M.length) (right.trans hr)).1
  rw [lval,tval,lev_psi,lev_psi] at a1
  rw [tval,(output h hh (by omega) (left.trans sm)).1,lev_psi,lev_psi] at a2
  have le : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (a+q) := growth.le
  exact ⟨le.antisymm a1,finish (le.trans a2) ne⟩


theorem InnerSlot.active_branch (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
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
    (st : StableSlot M x b i k a u m)
    (frame : Layered.StableFrame M x b a d u m)
    (bound : BranchBounds M x b a u m) :
    Anc0 M (x+m) (x+u) := by
  by_contra off
  have := slot.inside
  have hr := (last.path.move last.toVisit).rank.trans_lt small
  have sm := rank_at_child h slot.second
  have node : PastNode M x u m m :=
    ⟨.refl _,slot.inside,off,(nb_cut (by omega)).mpr slot.children.2.2⟩
  have change : PastChange M rk x b a u m n true :=
    ⟨sm.trans hr,slot.inc,slot.term.symm.trans_le slot.high⟩
  obtain ⟨q,pt,bot,growth,rank,stop⟩ := Layered.PastNode.stop H hv h hh frame bound node off change sm
  have strict := (slot.past_result H hv ht safe h hh prev small start end' front high last rep cut v gap
    lower sharp low source st frame bound off pt bot growth rank stop).2
  obtain ⟨j,pt',bot',diff,rank',stop'⟩ := Layered.PastNode.seek H hv h hh frame bound node hr
    (Nat.zero_le _) (fun _ _ _ path ha => off (path.trans ha)) (mode:=true) strict sm
  have growth' := Layered.PastNode.growth frame bound pt' (rank'.trans hr) diff
  exact (show (valuation (M.take b)).v (x+j) < (valuation M).v (a+j) from diff).ne
    (slot.past_result H hv ht safe h hh prev small start end' front high last rep cut v gap
      lower sharp low source st frame bound off pt' bot' growth' rank' stop').1

#print axioms InnerSlot.active_branch
#print axioms InnerSlot.past_result
#print axioms InnerSlot.after_exit
#print axioms SharedRoot.source_le
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
