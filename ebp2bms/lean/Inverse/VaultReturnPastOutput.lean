import Inverse.VaultReturnQuietRow

/-! # Descend through the sole variable summand in an already completed subtree -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure PastChange (M : Mat) (rk : Bool → Nat → Nat) (x b a u l n : Nat) (mode : Bool) : Prop where
  small : rk mode (a+l) < rk true n
  gain : (if mode then (valuation (M.take (a+u))).o (a+l) else (valuation (M.take (a+u))).v (a+l)) <
    (if mode then (valuation M).o (a+l) else (valuation M).v (a+l))
  le : (if mode then (valuation (M.take b)).o (x+l) else (valuation (M.take b)).v (x+l)) ≤
    (if mode then (valuation M).o (a+l) else (valuation M).v (a+l))

theorem PastNode.output_step (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n true) :
    ∃ q mode, PastNode M x u m q ∧ PastChange M rk x b a u q n mode ∧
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
    exact ⟨l,false,pt,⟨sub.trans sm,by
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
  refine ⟨q,true,next,⟨rank.trans sm,?_,?_⟩,rank⟩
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


#print axioms PastNode.output_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
