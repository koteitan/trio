import Inverse.VaultReturnPastResult

/-! # Strict differences propagate through outputs and weights -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


def PastStrict (M : Mat) (x b a l : Nat) (mode : Bool) :=
  (if mode then (valuation (M.take b)).o (x+l) else (valuation (M.take b)).v (x+l)) <
  (if mode then (valuation M).o (a+l) else (valuation M).v (a+l))

theorem PastNode.growth (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    {mode : Bool} (sm : rk mode (a+l) < rk true n) (gt : PastStrict M x b a l mode) :
    PastChange M rk x b a u l n mode := by
  have := f.before
  have := pt.old
  obtain ⟨o,v⟩ := bound _ pt.path (by omega) pt.nb
  rw [show x+l+(a-x)=a+l by omega] at o v
  refine ⟨sm,?_,gt.le⟩
  cases mode
  · exact v.upper.trans_lt gt
  exact o.upper.trans_lt gt

theorem PastNode.strict_output (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (sm : rk true (a+l) < rk true n) (lt : PastStrict M x b a l true) :
    ∃ q mode, PastNode M x u m q ∧ l ≤ q ∧ PastStrict M x b a q mode ∧
      rk mode (a+q) < rk true (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have le : (valuation (M.take b)).o (x+l) < (valuation M).o (a+l) := lt
  have sl := Sibling.take (i:=b) H.std
  have xl : x+l < (M.take b).length := by rw [List.length_take];omega
  have left := o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1 xl
  have right := (output h hh (by omega : a+l < M.length) sm).1
  obtain ⟨cl,cr⟩ := pt.rows H.std hv f
  rcases nil_or_snoc (CL (M.take (x+u)) (x+l)) with nil|⟨A,e,old⟩
  · have peer := f.link.cl _ (by omega : x < x+l) (by rw [List.length_take];omega)
    rw [show x+l+(a-x) = a+l by omega,nil,List.map_nil] at peer
    rw [left,right,cl,nil,cr,peer] at le
    exact ⟨l,false,pt,le_rfl,(psi_lt_psi_z_iff.mp le).resolve_right (fun e => lt_irrefl _ e.2),
      (h.rank _ (by omega : a+l < M.length)).1⟩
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
  refine ⟨q,true,next,by omega,?_,rank⟩
  change (valuation (M.take b)).o (x+q) < (valuation M).o (a+q)
  by_contra! rev
  have same := bound.equal_index H.std hv f pt.path pt.old pt.nb (List.ne_nil_of_mem seen)
  rw [left,right,same] at le
  rcases rev.eq_or_lt with eq|gt
  · rw [cl,old,row.right,t2B,List.map_append,List.map_append,List.map_singleton,List.map_singleton,
      row.same,eq] at le
    exact lt_irrefl _ le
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

open BumpAt

theorem blocks_mono {ρ σ : Valn} (left : Pieces (blocks M ρ i)) (right : Pieces (blocks M σ i))
    (le : ∀ j, Under M i j → ∀ k ∈ children M j, ρ.o k ≤ σ.o k) :
    weight (blocks M ρ i) ≤ weight (blocks M σ i) := by
  have hl := fun t h => (left.terms t h).1
  have hr := fun t h => (right.terms t h).1
  apply omega_le_omega (isOT_sumN _ hl) (isOT_sumN _ hr)
  refine sumN_le2 (.cons le_rfl ?_) hl hr
  simp only [blocks,List.map_map]
  apply forall2_map_le
  intro j hj
  have under := mem_bumps.mp hj
  have l : ∀ t ∈ (children M j).map ρ.o, isOT t = true := List.forall_mem_map.mpr (fun k hk => (pieces_iff.mp left j under.1 under.2 k hk).1)
  have r : ∀ t ∈ (children M j).map σ.o, isOT t = true := List.forall_mem_map.mpr (fun k hk => (pieces_iff.mp right j under.1 under.2 k hk).1)
  exact omega_le_omega (isOT_sumN _ l) (isOT_sumN _ r)
    (sumN_le2 (forall2_map_le (le _ under)) l r)



theorem PastNode.strict_bump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (sm : rk false (a+l) < rk true n) (lt : PastStrict M x b a l false)
    (ne : m ≠ l) (top : entry M 2 (x+l) = 1) :
    ∃ q, PastNode M x u m q ∧ l ≤ q ∧ PastStrict M x b a q true ∧
      rk true (a+q) < rk false (a+l) := by
  have growth := pt.growth f bound sm lt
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
  have earlier := par_lt _ _ _ _ hp
  have lp := par_lt _ _ _ _ peer
  have hl : x+l < (M.take b).length := by rw [List.length_take];omega
  have size : a+l < M.length := by omega
  have sl := Sibling.take (i:=b) H.std
  have gl := (hv _ f.size).1.1
  have call := (h.rank _ size).2.2 pr
  have step := call.2.2 (by omega)
  have ol := gl.ot_v _ (earlier.trans hl)
  have oa := h.sub _ (lp.trans size) ((call.1 _ peer).trans sm)
  have left : Pieces (RowsAt (M.take b) (x+l)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sl.1 sl.2) gl (mem_children hm).2)
  have right : Pieces (RowsAt M (a+l)) :=
    pieces_iff.mpr (fun j ch eq k hm =>
      ⟨h.out _ (mem_children hm).2 ((step j ch eq k hm).trans sm),o_psi_form h.cons (mem_children hm).2⟩)
  have lsub := subscript (consistent sl.1 sl.2) hl (by rw [entry_take M 1 (by omega)];exact pl)
    (by rw [entry_take M 2 (by omega)];omega)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+t)) ol left
  have rsub := subscript h.cons size pr (by omega) peer oa right
  have sub : (valuation (M.take b)).v (x+l) < (valuation M).v (a+l) := lt
  rw [lsub,base,rsub] at sub
  have gain : weight (RowsAt (M.take b) (x+l)) < weight (RowsAt M (a+l)) :=
    lt_of_not_ge (fun bad => sub.not_ge (add_le_add_left _ bad))
  rw [pt.blocks_left H.std f] at left gain
  rw [(pt.blocks_right H.std f top).1] at right gain
  by_contra bad
  apply gain.not_ge
  apply blocks_mono right left
  intro j under k ch
  have := (mem_children under.1).1
  have := (mem_children ch).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have rank := pt.grand_rank h f pr (by omega) under ch
  simp only [offsetVal,show x+q+(a-x) = a+q by omega] at rank ⊢
  exact le_of_not_gt (fun gt => bad ⟨q,pt.grand H.std under ch,by omega,gt,rank⟩)

#print axioms PastNode.strict_bump
#print axioms PastNode.strict_output
#print axioms blocks_mono
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
