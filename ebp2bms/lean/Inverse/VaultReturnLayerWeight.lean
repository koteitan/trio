import Inverse.VaultReturnLayerPair

/-! # Bounds on earlier terms when the active index changes -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

open BumpAt
variable {w' : Nat}
theorem direct_parent (hs : standard M) (gap : LayerGap M x a u)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : ActivePath.AllRaised M rk x b i a u m l z') (nil : CL (M.take (x+u)) (x+q) = [])
    (leaf : x+u ∈ children M (x+q)) (last : u = t+1)
    (bot : entry M 2 (x+t) = 0)
    (jump : upg M (a+t) = some k) (hp : par M 1 (a+t) = some p) : p < a+z' := by
  have old := pt.old
  have pc := child hs gap.toLayer pt.old pt.child
  apply (leaf_parent hs gap pt.old pc (cur.all _ pt.child (by omega)).2 leaf last jump hp).lt_of_ne
  rintro rfl
  have := pt.old
  have xl := (mem_children leaf).2
  have path := anc_between pt.path (x+t) (by omega) (by omega)
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have turn := (gap.toLayer.parent_iff hs (by omega : t < u)).mpr hp
  have e : x+u = x+t+1 := by omega
  rw [e] at leaf nil
  exact high_no_parent hs pt.child mid top leaf path nil bot turn



theorem Core.bump_upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (rise' : RisingCall M rk x b a u n z' q)
    (nil : CL (M.take (x+u)) (x+q) = [])
    (child : x+u ∈ children M (x+q))
    {mode : Bool} (pt : PastNode M x u m w') (gt : q < w')
    (sm : rk mode (a+w') < rk true a) :
    ¬ PastStrict M x b a w' mode := by
  intro bad
  have f := c.frame
  have := cur.more
  have := f.len
  have := f.size
  have bound := c.bound
  have hr := c.small
  obtain ⟨t',past,bot,lt,rank,end'⟩ := PastNode.seek H hv h hh f bound pt hr gt
    (fun _ le old _ => direct_closed child le old) bad sm
  have := past.path.le
  have := past.old
  have end' := end'.resolve_right (fun neg => neg (anc_between c.active _ (by omega) (by omega)))
  have := cur.old
  exact c.terminal H hv ht h hh past bot lt rank end'
    (fun _ _ jump hp => cur.block jump hp bot lt end' (direct_parent H.std f.gap rise' cur nil child end' bot jump hp))




theorem no_new (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (ch : x+u ∈ children M (x+q)) :
    ¬ New M (a+q) (a+u) := by
  have := f.gap.room
  have := pt.old
  intro new
  obtain ⟨j,hj,eq,path⟩ := new_path hs new (by omega) f.gap.room
  have peer := direct_peer hs f.gap pt.old ch ((anc0_of_child hj).trans path)
  obtain rfl : j = a+u := by
    by_contra ne
    exact not_anc_sib hj peer ne path
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  have := f.gap.depth _ pt.old
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.loc.2.1 _ _ top ch
  have := X.z2 (x+u)
  have := e0_of_col eq
  have := bump_e1 eq
  have : entry M 2 (a+u) = 1 := e2_of_col eq
  have := f.gap.drop (by omega) q pt.old (anc0_of_child ch)
  omega

theorem weights (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (index : RisingIndex M rk x b a u n z' q) :
    Pieces (RowsAt (M.take b) (x+q)) ∧ Pieces (RowsAt M (a+q)) ∧
    weight (RowsAt (M.take b) (x+q)) ≤ weight (RowsAt M (a+q)) ∧
    weight (RowsAt (M.take (a+u)) (a+q)) < weight (RowsAt M (a+q)) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.gap.room
  have := (mem_children pt.child).1
  have sm := index.gain.small
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨ch,mid,bot⟩ := peer H.std f pt cur
  have hp := par1_of_child (mem_children_iff.mp pt.child).2 (by omega)
  have peer := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have hl : x+q < (M.take b).length := by rw [List.length_take];omega
  have al : a+q < (M.take (a+u)).length := by rw [List.length_take];omega
  have size : a+q < M.length := by omega
  have sl := Sibling.take (i:=b) H.std
  have sr := Sibling.take (i:=a+u) H.std
  have gl := (hv _ f.size).1.1
  have gr := (hv _ f.gap.room).1.1
  have call := (h.rank _ size).2.2 (by omega)
  have step := call.2.2 (by omega)
  have ol := gl.ot_v _ ((mem_children pt.child).1.trans hl)
  have oa := h.sub _ ((mem_children ch).1.trans size) ((call.1 _ peer).trans sm)
  have prev : par (M.take (a+u)) 1 (a+q) = some (a+z') := by rw [par_take M 1 _ (by omega),peer]
  have root := read_prefix H.std hv (by omega : a+q < a+u) (mem_children ch).1 f.gap.room.le (.inl prev)
  have left : Pieces (RowsAt (M.take b) (x+q)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sl.1 sl.2) gl (mem_children hm).2)
  have right : Pieces (RowsAt M (a+q)) :=
    pieces_iff.mpr (fun j ch eq k hm =>
      ⟨h.out _ (mem_children hm).2 ((step j ch eq k hm).trans sm),o_psi_form h.cons (mem_children hm).2⟩)
  have old : Pieces (RowsAt (M.take (a+u)) (a+q)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sr.1 sr.2) gr (mem_children hm).2)
  have lsub := subscript (consistent sl.1 sl.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+z')) ol left
  have rsub := subscript h.cons size (by omega) (by omega) peer oa right
  have osub := subscript (consistent sr.1 sr.2) al (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) prev (by rwa [root]) old
  have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := index.gain.gain
  have le : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (a+q) := index.gain.le
  rw [lsub,cur.target.same,rsub] at le
  rw [osub,root,rsub] at gain
  exact ⟨left,right,le_of_not_gt (fun gt => le.not_gt (add_lt_add_left _ gt)),
    lt_of_not_ge (fun bad => gain.not_ge (add_le_add_left _ bad))⟩


theorem grand_rank (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (pt : RisingCall M rk x b a u n z' l)
    (pos : entry M 1 (a+l) ≠ 0) (top : entry M 2 (a+l) ≠ 0)
    (under : Under (M.take (x+u)) (x+l) j) (ch : k ∈ children (M.take (x+u)) j) :
    rk true (k+(a-x)) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := (mem_children pt.child).1
  have ln : x+l < (M.take (x+u)).length := by rw [List.length_take];omega
  obtain ⟨lj,jl⟩ := mem_children under.1
  have peer : j+(a-x) ∈ children (M.take (a+u)) (a+l) := by
    rw [← show x+l+(a-x)=a+l by omega,f.link.kids _ (by omega) ln]
    exact List.mem_map_of_mem under.1
  have sub : k+(a-x) ∈ children (M.take (a+u)) (j+(a-x)) := by
    rw [f.link.kids _ (by omega) jl]
    exact List.mem_map_of_mem ch
  have eq := f.link.bump _ (by omega) ln j under.1 under.2
  have jl' := (mem_children peer).2
  rw [List.length_take] at jl'
  rw [show x+l+(a-x)=a+l by omega,col_take M (by omega),bump_take M (by omega)] at eq
  rw [children_take,List.mem_filter] at peer sub
  exact ((h.rank _ (by omega : a+l < M.length)).2.2 pos).2.2 top _ peer.1 eq _ sub.1



set_option maxHeartbeats 950000 in
theorem Core.no_bump (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (index : RisingIndex M rk x b a u n z' q)
    (ch : x+u ∈ children M (x+q)) :
    entry M 2 (x+u) = 0 ∧ (valuation M).v (a+q) = (valuation (M.take b)).v (x+q) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := f.before
  have := pt.old
  have := (mem_children f.left).1
  have := cur.path.le
  have := (mem_children pt.child).1
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨_,mid,bot⟩ := peer H.std f pt cur
  obtain ⟨left,right,le,_⟩ := weights H hv h f pt cur index
  have old : x+q < (M.take (x+u)).length := by rw [List.length_take];omega
  have eq' : RowsAt M (a+q) =
      blocks (M.take (x+u)) (offsetVal (valuation M) (a-x)) (x+q) := by
    rw [RowsAt,unchanged (no_new H.std f pt cur ch) (by omega)]
    have eq := f.link.blocks_eq (ρ:=valuation M) (Sibling.take H.std)
      (by omega : x < x+q) old (by rw [entry_take M 2 (by omega),top])
    rwa [show x+q+(a-x)=a+q by omega] at eq
  rw [eq'] at right le
  have full : x+u ∈ children (M.take b) (x+q) := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true f.len⟩
  obtain ⟨R,er,nonnil⟩ := direct_blocks full (valuation (M.take b))
  rw [List.take_take,min_eq_left f.len.le] at er
  rw [RowsAt,er] at left le
  have prev : Pieces (blocks (M.take (x+u)) (valuation (M.take b)) (x+q)) :=
    fun _ hm => left _ (List.mem_append_left _ hm)
  have order : weight (RowsAt M (a+q)) ≤ weight (blocks (M.take (x+u))
      (valuation (M.take b)) (x+q)) := by
    rw [eq']
    apply blocks_mono right prev
    intro j' under k' child
    have := (mem_children under.1).1
    have := (mem_children child).1
    have lim := (mem_children child).2
    rw [List.length_take] at lim
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k')
    have rank := grand_rank h f pt (by omega) (by omega) under child
    have path := anc0_of_take ((anc0_of_child under.1).trans (anc0_of_child child))
    have node : PastNode M x u m e := by
      refine ⟨cur.path.trans ((anc0_of_child pt.child).trans path),by omega,
        direct_closed ch (by omega) (by omega),?_⟩
      intro i' _ eq
      have := grand_zero (Sibling.take H.std) under.1 under.2 child
      have := e2_of_col eq
      omega
    simp only [offsetVal,show x+e+(a-x)=a+e by omega] at rank ⊢
    exact le_of_not_gt (fun gt => c.bump_upper H hv ht h hh cur
      pt index.empty ch node (by omega) (mode:=true) (rank.trans (index.small.trans cur.smaller)) gt)
  have nil : R = [] := by
    cases R with
    | nil => rfl
    | cons e R =>
      rw [eq'] at order
      exact ((weight_strict left prev ⟨_,e,R,[],rfl,(List.append_nil _).symm,by simp⟩).not_ge
        (le.trans order)).elim
  have zero := nonbump_zero H.std top ch (fun eq => nonnil
    (by rw [col_take M f.len,bump_take M (by omega),eq]) nil)
  rw [nil,List.append_nil] at er
  rw [← er] at order
  have hp := par1_of_child (mem_children_iff.mp pt.child).2
    (by have := (cur.all _ pt.child (by omega)).1;omega)
  have peer := par1_of_child (mem_children_iff.mp (peer H.std f pt cur).1).2 (by omega)
  have st := Sibling.take (i:=b) H.std
  have hl : x+q < (M.take b).length := by rw [List.length_take];omega
  have al : a+q < M.length := by omega
  rw [← eq'] at right
  rw [nil,List.append_nil,← er] at left
  have lhs := subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];have := par1_entry_lt hp;omega)
    (by rw [entry_take M 2 (by omega),top];decide)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+z'))
    ((hv _ f.size).1.1.ot_v _ ((mem_children pt.child).1.trans hl)) left
  have rhs := subscript h.cons al (by omega) (by omega) peer
    (h.sub _ (by omega) ((((h.rank _ al).2.2 (by omega)).1 _ peer).trans index.gain.small)) right
  refine ⟨zero,le_antisymm ?_ index.gain.le⟩
  rw [lhs,rhs,cur.target.same]
  exact add_le_add_left _ order



theorem PastNode.seek_except (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (hr : rk true a < rk true n) (start : z' ≤ l)
    (closed : ∀ q, z' ≤ q → q < u → Anc0 M (x+m) (x+q) → Anc0 M (x+q) (x+u) →
      (valuation M).v (a+q) ≤ (valuation (M.take b)).v (x+q))
    {mode : Bool} (diff : PastStrict M x b a l mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastNode M x u m q ∧ entry M 2 (x+q) = 0 ∧ PastStrict M x b a q false ∧
      rk false (a+q) < rk true a ∧ (u = q+1 ∨ ¬ Anc0 M (x+m) (x+q+1)) := by
  have := f.gap.room
  have := f.inside
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    have := pt.path.le
    have growth := PastNode.growth f bound pt (small.trans hr) diff
    cases mode with
    | true =>
      obtain ⟨q,b,next,le,change,lt⟩ := PastNode.strict_output H hv h hh f bound pt (small.trans hr) diff
      exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        have ne : m ≠ l := by
          rintro rfl
          have eq := BranchBounds.equal_index H.std hv f bound pt.path pt.old pt.nb f.seen
          exact (show (valuation (M.take b)).v (x+m) < (valuation M).v (a+m) from diff).ne eq
        obtain ⟨q,next,le,change,lt⟩ := PastNode.strict_bump H hv h f bound pt (small.trans hr) diff ne (by omega)
        exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
      rcases lt_or_eq_of_le (by omega : l+1 ≤ u) with old|end'
      · by_cases sub : Anc0 M (x+m) (x+l+1)
        · obtain ⟨jump,left,nb,_,lt⟩ := PastNode.forward H hv h f pt growth bot old
          have pos := (PastNode.positive H.std f pt growth)
          have zero : entry M 2 (a+l) = 0 := (f.gap.bot _ pt.old).trans bot
          change (valuation (M.take b)).v (x+l) < (valuation M).v (a+l) at diff
          rw [left_jump H.std hv f.size (by omega) left,
            upgraded h (by omega) growth.small pos zero jump] at diff
          have next : PastNode M x u m (l+1) :=
            ⟨sub,old,fun ha => diff.not_ge (closed _ (by omega) old sub ha),nb⟩
          exact ih _ (lt.trans_eq num) next (by omega) (mode:=false) diff (lt.trans small) rfl
        exact ⟨l,pt,bot,diff,small,.inr sub⟩
      exact ⟨l,pt,bot,diff,small,.inl end'.symm⟩



theorem Core.previous_upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (index : RisingIndex M rk x b a u n z' q)
    (ch : x+u ∈ children M (x+q)) (past : PastNode M x u m w') (lt : z' < w')
    (sm : rk true (a+w') < rk true a) :
    (valuation M).o (a+w') ≤ (valuation (M.take b)).o (x+w') := by
  by_contra! gt
  have f := c.frame
  have bound := c.bound
  have hr := c.small
  have close (e) (lo : z' < e) (old : e < u)
      (_ : Anc0 M (x+m) (x+e)) (ha : Anc0 M (x+e) (x+u)) :
      (valuation M).v (a+e) ≤ (valuation (M.take b)).v (x+e) := by
    have eq' : e = q := by
      have under := anc0_par ha (by omega) (mem_children_iff.mp ch).2
      by_contra ne
      have := (anc0_par under (by omega) (mem_children_iff.mp pt.child).2).le
      omega
    subst e
    exact (c.no_bump H hv ht h hh cur pt index ch).2.le
  obtain ⟨e,node,zero,diff,rank,last'⟩ := PastNode.seek_except H hv h hh f bound past hr lt
    close (mode:=true) gt sm
  have := node.path.le
  have := node.old
  have end' := last'.resolve_right (fun neg => neg (anc_between c.active _ (by omega) (by omega)))
  have := cur.old
  exact c.terminal H hv ht h hh node zero diff rank end'
    (fun _ _ jump hp => cur.block jump hp zero diff end' (direct_parent H.std f.gap pt cur index.empty ch end' zero jump hp))



end Layered


namespace Layered
open BumpAt
variable {D' F' : List Nat}

set_option maxHeartbeats 950000 in
theorem Core.index_deep (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Broad.BelowRank M rk (rk true a))
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (index : RisingIndex M rk x b a u n z' q)
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z'))) :
    x+u ∉ children M (x+q) := by
  intro leaf
  have f := c.frame
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := cur.old
  have := cur.path.le
  have := (mem_children f.left).1
  have := pt.old
  have := (mem_children pt.child).1
  have rank := cur.smaller
  have sm := rank.trans c.small
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨ch,mid,bot⟩ := peer H.std f pt cur
  obtain ⟨zero,full⟩ := c.no_bump H hv ht h hh cur pt index leaf
  have copy := f.link.cl _ (by omega : x < x+q) (by rw [List.length_take];omega)
  rw [show x+q+(a-x) = a+q by omega,index.empty,List.map_nil] at copy
  have ne (mem : a+q ∈ CL M (a+z')) :
      (valuation M).o (a+q) < (valuation (M.take b)).o (x+q) :=
    c.first_zero H hv ht h hh cur pt.child pt.old leaf zero mem copy full.le
  have bound := c.bound
  obtain ⟨e,A,D',F',up,old,row⟩ := zero_row H.std hv f bound cur.toZeroNode cur.more
  have mem : a+e ∈ CL M (a+z') := by simp [row.right]
  rw [Divergence.kids,Divergence.kids,row.left,row.right,List.map_append,List.map_append,
    List.map_cons,List.map_cons,row.same] at lose
  have no := Outrun.cancel lose
  by_cases same : e = q
  · subst e;exact (head_le no).not_gt (ne mem)
  have prev : x+e ∈ CL (M.take (x+u)) (x+z') := by simp [row.old]
  have lc := cl_mem_children prev
  rw [children_take,List.mem_filter] at lc
  have lt : e < q := by
    by_contra! le
    exact not_anc_sib pt.child lc.1 (by omega) (anc_between pt.path _ (by omega) (by omega))
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have past : PastNode M x u m e := ⟨sub,old,fun ha =>
    not_anc_sib lc.1 pt.child (by omega) (anc_between ha _ (by omega) (by omega)),nb⟩
  have eq' := (head_le no).antisymm (c.previous_upper H hv ht h hh cur pt index leaf past
    up ((rank_at_child h mem).trans cur.smaller))
  have hidden {A : List Nat} {i k e : Nat} (eq : CL (M.take k) i = A ++ [e]) (j) (gt : e < j) :
      j ∉ CL (M.take k) i := by
    have ord := cl_sorted (M.take k) i
    rw [eq] at ord ⊢
    intro he
    rcases List.mem_append.mp he with mem|mem
    · exact gt.not_gt ((List.pairwise_append.mp ord).2.2 _ mem _ List.mem_cons_self)
    exact gt.ne (List.mem_singleton.mp mem).symm
  have oldL := hidden row.old (x+q) (by omega)
  have oldR := hidden row.peer (a+q) (by omega)
  have seen := exposed_member H.std pt.child (by omega) leaf zero f.len
  obtain ⟨S,rfl⟩ := hidden_head H.std hv pt.child (by omega : x+q < x+u)
    f.len.le f.size.le oldL seen (D:=D') (by rw [row.left,row.old,List.append_assoc,List.singleton_append])
  rw [eq',List.map_cons] at no
  cases F' with
  | nil => apply no;apply Outrun.cons;exact .inl ⟨_,_,rfl⟩
  | cons e F' =>
    have le : (valuation (M.take b)).o (x+q) ≤ (valuation M).o e :=
      head_le (fun win => no (win.cons _))
    have rec' : CL M (a+z') = CL (M.take (a+u)) (a+z') ++ e::F' := by
      rw [row.right,row.peer,List.append_assoc,List.singleton_append]
    have found : e ∈ CL M (a+z') := by simp [row.right]
    have tall := tall_counted (Sibling.take H.std) (hv _ f.size).1.1 seen
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top];decide)
    rw [cur.target.same] at tall
    obtain ⟨high,bot'⟩ := large_shape H h hh (fun nn l => c.prior nn (l.trans rank))
      sm (by omega) cur.right.here found (tall_large tall le)
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have hp := (mem_children_iff.mp (cl_mem_children found)).2
    have := X.r1s _ _ hp
    have col' : col M (a+q) = col M e := by
      rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ (mem_children_iff.mp ch).2,
        mid,bot,bot',show entry M 1 e = entry M 1 (a+z')+1 by omega]
    have op : Opened M (x+z') (x+q) (x+u) :=
      ⟨pt.child,by omega,hi,top,oldL,exposed_member H.std pt.child (by omega) leaf zero (by omega)⟩
    have hit := first_at_full H hv h hh sm lower rank.le ch mid (by omega)
      f.gap.room oldR index.gain.small rec' col' (by rw [full];exact (op.above H.std hv f.len f.size).trans_le le)
    subst e
    exact le.not_gt (ne found)



set_option maxHeartbeats 950000 in
theorem Core.bound_tail (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (index : RisingIndex M rk x b a u n z' q)
    (atB : Broad.BumpAt M p n rk (a+q))
    (e : Nat) (hc : e ∈ children (M.take (x+u)) (x+q))
    (leaf : x+u ∈ children M e)
    (k' : Nat) (hk : k' ∈ children M (e+(a-x))) (late : a+u ≤ k') :
    (valuation M).o k' < (valuation (M.take b)).o (x+u) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := f.before
  have := pt.old
  have := (mem_children pt.child).1
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨ch,mid,bot⟩ := peer H.std f pt cur
  have := (mem_children hc).1
  have EL := (mem_children hc).2
  rw [List.length_take] at EL
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  rw [show x+w'+(a-x)=a+w' by omega] at hk
  have cap := empty_top (Sibling.take H.std) (by rw [entry_take M 2 (by omega),top]) index.empty
  have eqb := bump_of_topped (Sibling.take H.std) hc cap
  have hl : x+q < (M.take (x+u)).length := by rw [List.length_take];omega
  have eqr := f.link.bump _ (by omega) hl _ hc eqb
  rw [show x+q+(a-x)=a+q by omega,show x+w'+(a-x)=a+w' by omega,
      col_take M (by omega),bump_take M (by omega)] at eqr
  rw [col_take M (by omega),bump_take M (by omega)] at eqb
  rw [children_take,List.mem_filter] at hc
  have hr := child H.std f.gap.toLayer (by omega : w' < u) hc.1
  have ha := anc_between (anc0_of_child hk) (a+u) (by omega) late
  have right := direct_peer H.std f.gap (by omega : w' < u) leaf ha
  have guard := c.path_guard H.std hv cur.toZeroNode
  have := cur.old
  unfold PathGuard at guard
  rw [show x+z'+(u-z')=x+u by omega,show a+z'+(u-z')=a+u by omega] at guard
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp right).2
  have := f.gap.depth w' (by omega)
  have := f.gap.depth z' cur.old
  obtain ⟨b',g,md,big⟩ := guard (grand_zero H.std hc.1 eqb leaf)
    (fun _ hp => guard_below pt.child (grand_par H.std hc.1 (e2_of_col eqb) leaf hp)
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp top)) (by omega)
  have gr := le1_par1_up g (par1_of_child (mem_children_iff.mp ch).2 (by omega)) (mem_children ch).2
  have kl := (mem_children hk).2
  have rk' := atB.rank h ⟨hr,eqr⟩ hk
  have rank := (h.rank _ kl).1.trans rk'
  have km := (child_mid H.std right hk late).trans md
  have low := km.trans_lt ((guard_mid_le g).trans_lt (by omega : entry M 1 (a+z') < entry M 1 (a+q)))
  have bound : (valuation M).v k' ≤ (valuation M).v b' := by
    apply ceiling H h hh atB.prior ((guard_rank h.rank gr).trans_lt atB.small)
      ((middle_ancestor gr).trans (anc0_of_child hr)) eqr hk rank atB.small low km
    intro w path ne le
    have := bump_e1 eqr
    have sub := anc0_par (anc0_par path ne (mem_children_iff.mp hk).2)
      (by intro e;subst w;omega) (mem_children_iff.mp hr).2
    exact earlier_of_guard gr sub (by omega)
  have st := Sibling.take (i:=b) H.std
  rw [(output h hh kl (rk'.trans atB.small)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
      x+u < (M.take b).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (bound.trans_lt big))


end Layered

#print axioms Layered.Core.index_deep
#print axioms Layered.Core.bound_tail
#print axioms Layered.Core.previous_upper
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
