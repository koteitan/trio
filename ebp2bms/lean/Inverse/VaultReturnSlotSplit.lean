import Inverse.VaultReturnMovingRun

/-! # An equal source slot is followed by a strictly higher index than the new root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem OldSlot.split (hs : standard M) (hv : Prior M)
    (last : LastRise M rk y (kids (M.take b) x) i k a L P w)
    (v : FinalReplay M x y b i a r u P)
    (slot : OldSlot M x b i k a u m E) (bl : b < M.length) :
    (valuation M).o (i+m) < (valuation (M.take b)).o (x+m) ∨
    ∃ e ∈ CL (M.take b) x, x+m < e ∧ (valuation M).v a < (valuation (M.take b)).v e := by
  obtain ⟨A,ea⟩ := slot.left
  obtain ⟨B,eb⟩ := slot.source
  have := last.heart.before
  have := v.finish.size
  have := v.len
  have sizes := congrArg List.length (v.prior u v.finish.pos le_rfl)
  have len := v.bound
  simp only [Divergence.kids,ea,eb,List.length_map,List.length_append,List.length_singleton] at sizes len
  obtain ⟨R,er⟩ := short_cl hs hv v.len.le bl.le x
  rw [ea,List.append_assoc,List.singleton_append] at er
  obtain ⟨S,es⟩ := (last.path.move last.toVisit).sublist
  rw [Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at es
  rcases (show A.length ≤ P.length by omega).lt_or_eq with lt|eq
  · right
    have late := congrArg (List.drop (A.length+1)) es
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (show w ∈ R.map (valuation (M.take b)).o by rw [late];simp)
    have col : e ∈ CL (M.take b) x := by simp [er,he]
    refine ⟨e,col,(sib_order (cl_sorted _ _) er).2 _ he,?_⟩
    have tall := (last.toVisit.tall _ (List.mem_append_right P (List.mem_singleton_self _))).2.above
    have st := Sibling.take (i:=b) hs
    rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    exact tall
  left
  obtain ⟨D',ed,_⟩ := extend hs hv (by omega : i+u ≤ M.length) eb
  obtain ⟨e,T',drop,lower,_⟩ := last.drop
  rw [Divergence.kids,ed,List.map_append,List.map_cons] at drop
  exact ((prefix_slot drop (by simp;omega)).2.trans_lt lower).trans_eq (prefix_slot es (by simp;omega)).2.symm


#print axioms OldSlot.split
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
