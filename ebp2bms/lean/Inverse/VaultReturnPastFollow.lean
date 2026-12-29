import Inverse.VaultReturnGrandOpen

/-! # Maintain the lower column bound in a non-strict comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem PastNode.follow_output (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n true) :
    ∃ q mode, PastNode M x u m q ∧ Anc0 M (x+l) (x+q) ∧ PastChange M rk x b a u q n mode ∧
      rk mode (a+q) < rk true (a+l) := by
  obtain ⟨sm,gain,le⟩ := growth
  simp only [ite_true] at gain le
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have sl := Sibling.take (i:=b) H.std
  have sr := Sibling.take (i:=a+u) H.std
  have xl : x+l < (M.take b).length := by rw [List.length_take];omega
  have al : a+l < (M.take (a+u)).length := by rw [List.length_take];omega
  have left := o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1 xl
  have prev := o_cl_eq (consistent sr.1 sr.2) (hv _ f.gap.size).1.1 al
  have right := (output h hh (by omega : a+l < M.length) sm).1
  obtain ⟨cl,cr⟩ := pt.rows H.std hv f
  rcases nil_or_snoc (CL (M.take (x+u)) (x+l)) with nil|⟨A,e,old⟩
  · have peer := f.link.cl _ (by omega : x < x+l) (by rw [List.length_take];omega)
    rw [show x+l+(a-x) = a+l by omega,nil,List.map_nil] at peer
    rw [prev,right,cr,peer] at gain
    rw [left,right,cl,nil,cr,peer] at le
    have sub := (h.rank _ (by omega : a+l < M.length)).1
    exact ⟨l,false,pt,.refl _,⟨sub.trans sm,by
      exact (psi_lt_psi_z_iff.mp gain).resolve_right (fun e => lt_irrefl _ e.2),
      by exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inl gt)))⟩,sub⟩
  have seen : e ∈ CL (M.take (x+u)) (x+l) := by simp [old]
  have := (mem_children (cl_mem_children seen)).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  obtain ⟨D,F,row⟩ := bound.row H.std hv f pt.path old
  have nil : F = [] := by
    have eq := row.right.symm.trans (cr.trans row.peer)
    simpa using congrArg List.length eq
  subst F
  have mem : a+q ∈ CL M (a+l) := by simp [row.right]
  have rank := rank_at_child h mem
  have next := pt.next row
  refine ⟨q,true,next,anc0_of_take (anc0_of_child (cl_mem_children seen)),⟨rank.trans sm,?_,?_⟩,rank⟩
  · obtain ⟨_,_,stable,root⟩ := extend H.std hv f.gap.size.le row.peer
    rw [prev,right,root,t2B,row.peer,row.right,List.map_append,List.map_append,List.map_singleton,
      List.map_singleton,stable] at gain
    have := next.old
    have := H.len
    refine lt_of_le_of_ne ((prior_le H.std hv (by omega : a+q < a+u) (by omega : a+u ≤ p) (by omega)).trans
      ((grow H h hh (by omega : a+q < p)).1 (rank.trans sm))) ?_
    change (valuation (M.take (a+u))).o (a+q) ≠ (valuation M).o (a+q)
    intro eq
    rw [eq] at gain
    exact lt_irrefl _ gain
  change (valuation (M.take b)).o (x+q) ≤ (valuation M).o (a+q)
  by_contra! gt
  have same := bound.equal_index H.std hv f pt.path pt.old pt.nb (List.ne_nil_of_mem seen)
  rw [left,right,same] at le
  apply le.not_gt
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨rfl,?_⟩
  have hl : x+q < (M.take b).length := by have := next.old;rw [List.length_take];omega
  have out := o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1 hl
  apply Divergence.compare (cl_vals (consistent sl.1 sl.2) (hv _ f.size).1.1 xl)
    (earlier_row h hh (by omega) sm)
  refine ⟨A.map (valuation (M.take b)).o,D.map (valuation (M.take b)).o,[(valuation M).o (a+q)],
    _,_,by rw [row.left,List.map_append,List.map_cons,out],
    by rw [Divergence.kids,row.right,List.map_append,List.map_singleton,row.same],?_⟩
  intro s t he
  have eq := List.mem_singleton.mp he
  refine ⟨eq.trans_lt (gt.trans_eq out),?_⟩
  intro pos _ less
  exfalso
  rw [(output h hh (mem_children (cl_mem_children mem)).2 (rank.trans sm)).1] at eq
  by_cases emp : CL (M.take (x+u)) (x+q) = []
  · have peer := f.link.cl _ (by omega : x < x+q) (by have := next.old;rw [List.length_take];omega)
    rw [show x+q+(a-x) = a+q by omega,emp,List.map_nil] at peer
    rw [(next.rows H.std hv f).2,peer] at eq
    exact (z_le _).not_gt (pos.trans_eq (psi.inj eq).2.1)
  exact less.ne ((psi.inj eq).1.trans (bound.equal_index H.std hv f next.path next.old next.nb emp).symm)



theorem PastNode.follow_bump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (ne : m ≠ l) (top : entry M 2 (x+l) = 1) :
    ∃ q, PastNode M x u m q ∧ Anc0 M (x+l) (x+q) ∧ PastChange M rk x b a u q n true ∧
      rk true (a+q) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  obtain ⟨pl,pr⟩ := pt.positive H.std f growth
  have bot : entry M 2 (a+l) = 1 := (e2_of_col (f.gap.same _ pt.old)).trans top
  obtain ⟨t,hp,peer,base⟩ := pt.parent H.std hv f bound ne pl top
  have lt := par_lt _ _ _ _ hp
  have lp := par_lt _ _ _ _ peer
  have hl : x+l < (M.take b).length := by rw [List.length_take];omega
  have al : a+l < (M.take (a+u)).length := by rw [List.length_take];omega
  have size : a+l < M.length := by omega
  have sl := Sibling.take (i:=b) H.std
  have sr := Sibling.take (i:=a+u) H.std
  have gl := (hv _ f.size).1.1
  have gr := (hv _ f.gap.size).1.1
  have sm := growth.small
  have call := (h.rank _ size).2.2 pr
  have step := call.2.2 (by omega)
  have ol := gl.ot_v _ (lt.trans hl)
  have oa := h.sub _ (lp.trans size) ((call.1 _ peer).trans sm)
  have prev : par (M.take (a+u)) 1 (a+l) = some (a+t) := by rw [par_take M 1 _ (by omega),peer]
  have root := read_prefix H.std hv (by omega : a+l < a+u) lp f.gap.size.le (.inl prev)
  have left : Pieces (RowsAt (M.take b) (x+l)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sl.1 sl.2) gl (mem_children hm).2)
  have right : Pieces (RowsAt M (a+l)) :=
    pieces_iff.mpr (fun j ch eq k hm =>
      ⟨h.out _ (mem_children hm).2 ((step j ch eq k hm).trans sm),o_psi_form h.cons (mem_children hm).2⟩)
  have old : Pieces (RowsAt (M.take (a+u)) (a+l)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sr.1 sr.2) gr (mem_children hm).2)
  have lsub := subscript (consistent sl.1 sl.2) hl (by rw [entry_take M 1 (by omega)];exact pl)
    (by rw [entry_take M 2 (by omega)];omega)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+t)) ol left
  have rsub := subscript h.cons size pr (by omega) peer oa right
  have osub := subscript (consistent sr.1 sr.2) al (by rw [entry_take M 1 (by omega)];exact pr)
    (by rw [entry_take M 2 (by omega)];omega) prev (by rwa [root]) old
  have gain : (valuation (M.take (a+u))).v (a+l) < (valuation M).v (a+l) := growth.gain
  have le : (valuation (M.take b)).v (x+l) ≤ (valuation M).v (a+l) := growth.le
  rw [lsub,base,rsub] at le
  rw [osub,root,rsub] at gain
  have gains : weight (RowsAt (M.take (a+u)) (a+l)) < weight (RowsAt M (a+l)) :=
    lt_of_not_ge (fun bad => gain.not_ge (add_le_add_left _ bad))
  have order : weight (RowsAt (M.take b) (x+l)) ≤ weight (RowsAt M (a+l)) :=
    le_of_not_gt (fun bad => le.not_gt (add_lt_add_left _ bad))
  obtain ⟨er,eo⟩ := pt.blocks_right H.std f top
  rw [pt.blocks_left H.std f] at left order
  rw [er] at right order gains
  rw [eo] at gains
  have lower (j) (under : Under (M.take (x+u)) (x+l) j) (k) (ch : k ∈ children (M.take (x+u)) j) :
      (valuation (M.take (a+u))).o (k+(a-x)) ≤ (valuation (M.take b)).o k := by
    have := (mem_children under.1).1
    have := (mem_children ch).1
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
    have child := pt.grand H.std under ch
    exact (bound _ child.path (by have := child.old;omega) child.nb).1.upper
  obtain ⟨j,under,k,ch,inc,sub⟩ := past_weight_witness left right gains order lower
    (fun _ under _ ch => pt.last_grand H hv h hh f bound sm pr (by omega) top under ch)
  have := (mem_children under.1).1
  have := (mem_children ch).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have rank := pt.grand_rank h f pr (by omega) under ch
  simp only [offsetVal,show x+q+(a-x) = a+q by omega] at rank inc sub
  exact ⟨q,pt.grand H.std under ch,anc0_of_take ((anc0_of_child under.1).trans (anc0_of_child ch)),⟨rank.trans sm,inc,sub⟩,rank⟩





theorem PastNode.until_child (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (ch : x+q ∈ children M (x+z')) (early : q < u)
    (early' : l < q) (sub : Anc0 M (x+m) (x+z'))
    (start : z' < l) {mode : Bool} (growth : PastChange M rk x b a u l n mode) :
    PastChange M rk x b a u q n false ∧ rk false (a+q) < rk mode (a+l) ∧
      upg M (x+q-1) = some (x+q) ∧ upg M (a+q-1) = some (a+q) := by
  have := sub.le
  have := f.len
  have := f.size
  have before {l k} (lo : z' < l) (hi : l < q) (p : Anc0 M (x+l) (x+k)) : k < q := by
    by_contra! le
    exact direct_closed ch lo hi (anc_between p _ (by omega) (by omega))
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    cases mode with
    | true =>
      obtain ⟨e,b',next,le,move,lt⟩ := pt.follow_output H hv h hh f bound growth
      obtain ⟨end',rank,jumps⟩ := ih _ (lt.trans_eq num) next (before start early' le) (by have := le.le;omega) move rfl
      exact ⟨end',rank.trans (lt.trans_eq num),jumps⟩
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        obtain ⟨e,next,le,move,lt⟩ := pt.follow_bump H hv h hh f bound growth (by omega) (by omega)
        obtain ⟨end',rank,jumps⟩ := ih _ (lt.trans_eq num) next (before start early' le) (by have := le.le;omega) move rfl
        exact ⟨end',rank.trans (lt.trans_eq num),jumps⟩
      obtain ⟨peer,jump,nb,move,lt⟩ := pt.forward H hv h f growth bot (by omega)
      rcases lt_or_eq_of_le (by omega : l+1 ≤ q) with mid|eq
      · have step : PastNode M x u m (l+1) := by
          refine ⟨sub.trans (anc_between (anc0_of_child ch) _ (by omega) (by omega)),
            by omega,?_,nb⟩
          intro path
          exact direct_closed (u:=q) ch (by omega : z' < l+1) mid
            (anc_between path _ (by omega) (by omega))
        obtain ⟨end',rank,jumps⟩ := ih _ (lt.trans_eq num) step mid (by omega) move rfl
        exact ⟨end',rank.trans (lt.trans_eq num),jumps⟩
      subst q
      exact ⟨move,lt.trans_eq num,by simpa [← Nat.add_assoc] using jump,
        by simpa [← Nat.add_assoc] using peer⟩

#print axioms PastNode.until_child
#print axioms PastNode.follow_output
#print axioms PastNode.follow_bump
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
