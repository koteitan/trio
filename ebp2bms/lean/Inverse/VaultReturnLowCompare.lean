import Inverse.VaultReturnLowCommon

/-! # Carry an output comparison across a final low child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem split_position {A B : List Nat} (eq : A ++ c::D = B ++ c::F)
    (ord : (A ++ c::D).Pairwise (· < ·)) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons k B =>
      rw [eq] at ord
      have := (List.cons.inj eq).1
      exact (this.symm.not_lt ((List.pairwise_cons.mp ord).1 _ (by simp))).elim
  | cons k A ih =>
    cases B with
    | nil =>
      have := (List.cons.inj eq).1
      exact (this.not_lt ((List.pairwise_cons.mp ord).1 _ (by simp))).elim
    | cons j B =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      exact congrArg _ (ih e (List.pairwise_cons.mp ord).2)

theorem LeadingEq.at_child (hs : standard M) (hv : Prior M)
    (f : LeadingEq M x b a l q) (len : x+u < b) (bl : b < M.length) {A : List Nat}
    (ea : CL (M.take (x+u)) (x+l) = A ++ [x+q]) :
    ∃ D F, CL (M.take b) (x+l) = A ++ (x+q)::D ∧
      CL M (a+l) = A.map (· + (a-x)) ++ (a+q)::F ∧
      (A.map (· + (a-x))).map (valuation M).o = A.map (valuation (M.take b)).o := by
  obtain ⟨B,D,F,ed,ef,le⟩ := f
  obtain ⟨R,er⟩ := short_cl hs hv len.le bl.le (x+l)
  rw [ea,List.append_assoc,List.singleton_append] at er
  have ord := cl_sorted (M.take b) (x+l)
  rw [er] at ord
  obtain rfl := split_position (er.symm.trans ed) ord
  exact ⟨D,F,ed,ef,le⟩

theorem LeadingEq.upper (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+l) < rk true n)
    (f : LeadingEq M x b a l q) (lo : LowChild M x (x+l) (x+q))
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
  have low := prior_lower_child H.std hv safe bl par (show x+q ∈ CL (M.take b) (x+l) by simp [ed])
    (lo.low.trans_lt lo.high)
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl,(output h hh hl sm).1,← same] at win
  rw [t2B,ed,ef,List.map_append,List.map_append,List.map_cons,List.map_cons,fixed] at win
  change Row ((CL (M.take b) (x+l)).map _) at left
  rw [ed,List.map_append,List.map_cons] at left
  rw [Divergence.kids,ef,List.map_append,List.map_cons,fixed] at right
  exact low_suffix_order left right
    (le_of_not_gt (fun lt => win.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩)))) low.le

theorem LeadingEq.lower (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (i+l) < rk true n)
    (f : LeadingEq M x b i l q) (lo : LowChild M x (x+l) (x+q))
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
  have low := prior_lower_child H.std hv safe bl par (show x+q ∈ CL (M.take b) (x+l) by simp [ed])
    (lo.low.trans_lt lo.high)
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl,(output h hh hl sm).1,← same,t2B,
    ed,ef,List.map_append,List.map_append,List.map_singleton,List.map_cons,fixed]
  change Row ((CL (M.take b) (x+l)).map _) at left
  rw [ed,List.map_append,List.map_singleton] at left
  rw [Divergence.kids,ef,List.map_append,List.map_cons,fixed] at right
  exact psi_le_psi_arg (low_suffix_le left right le low)


#print axioms LeadingEq.upper
#print axioms LeadingEq.lower
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
