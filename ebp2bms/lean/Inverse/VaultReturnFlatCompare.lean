import Inverse.VaultReturnFlatPair

/-! # Control the residual lists when the last old child does not rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem LeadingEq.flat_upper (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+l) < rk true n)
    (f : LeadingEq M x b a l q) (lo : FlatChild M (x+l) (x+q))
    (par : x+l ∈ CL (M.take b) c) (bl : b < M.length)
    (same : (valuation (M.take b)).v (x+l) = (valuation M).v (a+l))
    (win : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)) {A : List Nat}
    (ed : CL (M.take b) (x+l) = A ++ (x+q)::D)
    (ef : CL M (a+l) = A.map (· + (a-x)) ++ (a+q)::F) :
    ¬ Outrun ((valuation (M.take b)).o (x+q)::D.map (valuation (M.take b)).o)
      ((valuation M).o (a+q)::F.map (valuation M).o) := by
  obtain ⟨B,R,S,ed',ef',fixed⟩ := f
  have ord := cl_sorted (M.take b) (x+l)
  rw [ed] at ord
  obtain rfl := split_position (ed.symm.trans ed') ord
  have st := Sibling.take (i:=b) H.std
  have xl := (mem_children (cl_mem_children par)).2
  have al := (mem_children (cl_mem_children (show a+q ∈ CL M (a+l) by simp [ef]))).1
  have hl := al.trans (mem_children (cl_mem_children (show a+q ∈ CL M (a+l) by simp [ef]))).2
  have left := cl_vals (consistent st.1 st.2) (hv _ bl).1.1 xl
  have right := earlier_row h hh hl sm
  have := (mem_children (cl_mem_children (show x+q ∈ CL (M.take b) (x+l) by simp [ed]))).2
  rw [List.length_take] at this
  have low := lo.prior H.std hv safe bl par (by omega)
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl,(output h hh hl sm).1,← same] at win
  rw [t2B,ed,ef,List.map_append,List.map_append,List.map_cons,List.map_cons,fixed] at win
  change Row ((CL (M.take b) (x+l)).map _) at left
  rw [ed,List.map_append,List.map_cons] at left
  rw [Divergence.kids,ef,List.map_append,List.map_cons,fixed] at right
  exact low_suffix_order left right
    (le_of_not_gt (fun lt => win.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩)))) low

theorem LeadingEq.flat_lower (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (i+l) < rk true n)
    (f : LeadingEq M x b i l q) (lo : FlatChild M (i+l) (i+q))
    (prev : Before M p rk (rk true (i+l)))
    (par : x+l ∈ CL (M.take b) c) (bl : b < M.length)
    (same : (valuation (M.take b)).v (x+l) = (valuation M).v (i+l)) {A : List Nat}
    (ed : CL (M.take b) (x+l) = A ++ [x+q])
    (le : (valuation (M.take b)).o (x+q) ≤ (valuation M).o (i+q)) :
    (valuation (M.take b)).o (x+l) ≤ (valuation M).o (i+l) := by
  obtain ⟨B,R,S,ed',ef,fixed⟩ := f
  have ord := cl_sorted (M.take b) (x+l)
  rw [ed] at ord
  obtain rfl := split_position (ed.symm.trans ed') ord
  have st := Sibling.take (i:=b) H.std
  have xl := (mem_children (cl_mem_children par)).2
  obtain ⟨lt,len⟩ := mem_children (cl_mem_children (show i+q ∈ CL M (i+l) by simp [ef]))
  have hl := lt.trans len
  have left := cl_vals (consistent st.1 st.2) (hv _ bl).1.1 xl
  have right := earlier_row h hh hl sm
  have low := lo.bound H h hh prev sm
  rw [← same] at low
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl,(output h hh hl sm).1,← same,t2B,
    ed,ef,List.map_append,List.map_append,List.map_singleton,List.map_cons,fixed]
  change Row ((CL (M.take b) (x+l)).map _) at left
  rw [ed,List.map_append,List.map_singleton] at left
  rw [Divergence.kids,ef,List.map_append,List.map_cons,fixed] at right
  apply psi_le_psi_arg
  apply ordered_le right left
  rcases le.lt_or_eq with lt|e
  · obtain ⟨_,s,t,out⟩ := (row_append (a:=z) right).1.1 _ List.mem_cons_self
    right
    rw [out,lev_psi] at low
    exact ⟨_,_,[_],s,t,by rw [← out],rfl,of_first (row_append (a:=z) left).1 (lt.trans_eq out)
      (fun _ _ _ _ ge ls => (ls.not_ge (low.trans ge)).elim)⟩
  exact .inl ⟨S.map (valuation M).o,by simp [e]⟩


theorem FlatPair.tail (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+l) < rk true n)
    (f : StableFrame M x b a r u m) (pt : LevelTrack M rk x b a u m l)
    (pair : FlatPair M x b a r u l q) (common : LeadingEq M x b a l q)
    (par : x+l ∈ CL (M.take b) c)
    (prev : a+l ∈ CL (M.take (a+u)) k)
    (same : (valuation (M.take b)).v (x+l) = (valuation M).v (a+l)) {A : List Nat}
    (ea : CL (M.take (x+u)) (x+l) = A ++ [x+q]) :
    ∃ D F, LevelTail M x b a u l q D F := by
  have := pair.old
  have := (mem_children f.left).1
  have := pt.path.le
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  have ql : x+q < (M.take (x+u)).length := by rw [List.length_take];omega
  have er := f.link.cl (x+l) (by omega) (by have := (mem_children pair.left.child).1;omega)
  rw [ea,List.map_append,List.map_singleton,show x+l+(a-x) = a+l by omega,
    show x+q+(a-x) = a+q by omega] at er
  obtain ⟨D,F,ed,ef,fix⟩ := common.at_child H.std hv f.len f.size ea
  have win := common.flat_upper H hv safe h hh sm pair.left par f.size same pt.high ed ef
  refine ⟨D,F,⟨A,ea,er,ed,ef⟩,?_,head_le win,?_,?_⟩
  · obtain ⟨_,_,fr,root⟩ := extend H.std hv al.le er
    have li := (mem_children (cl_mem_children par)).2
    have ri := (mem_children (cl_mem_children prev)).2
    have sl := Sibling.take (i:=b) H.std
    have sr := Sibling.take (i:=a+u) H.std
    have left := cl_vals (consistent sl.1 sl.2) (hv _ f.size).1.1 li
    have right := cl_vals (consistent sr.1 sr.2) (hv _ al).1.1 ri
    have low := pair.right.prior H.std hv safe al prev (by omega)
    have bound := pt.low
    rw [o_cl_eq (consistent sr.1 sr.2) (hv _ al).1.1 ri,
      o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1 li,← root,← same,
      ed,er,List.map_append,List.map_append,List.map_cons,List.map_cons,← fr,fix] at bound
    rw [← root,← same] at low
    rw [er,List.map_append,List.map_cons,← fr,fix] at right
    rw [ed,List.map_append,List.map_cons] at left
    exact head_le (low_suffix_order right left
      (le_of_not_gt (fun lt => bound.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩)))) low)
  · intro tie gt;rw [tie] at win;exact win (gt.cons _)
  intro gain tie nil
  obtain ⟨R,e,fr,root⟩ := extend H.std hv al.le er
  have st := Sibling.take (i:=a+u) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ al).1.1 (by rw [List.length_take];have := pt.old;omega :
    a+l < (M.take (a+u)).length),(output h hh (by have := pt.old;omega) sm).1,root,t2B,
    er,ef,nil,List.map_append,List.map_append,List.map_singleton,List.map_singleton,fr,tie] at gain
  exact lt_irrefl _ gain



#print axioms LeadingEq.flat_lower
#print axioms FlatPair.tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
