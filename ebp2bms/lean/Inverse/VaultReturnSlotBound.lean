import Inverse.VaultReturnFrozenRows

/-! # A strict drop must occur at the last shared summand or later -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L B : List T} {w : T}

theorem Replay.frozen (hs : standard M) (hv : Prior M) (v : Replay M x y i r t)
    (hu : 0 < u) (le : u ≤ t) (len : x+u ≤ b) (end' : b ≤ M.length)
    (lt : m < (kids (M.take (x+u)) x).length) :
    (kids M i).take m =
      ((kids (M.take b) x).take m).map (sh ((valuation M).v y) ((valuation M).v i)) := by
  have eq := v.rows u hu le
  have l : m < (kids (M.take (i+u)) i).length := by rw [eq,List.length_map];exact lt
  rw [kept_rows hs hv (by have := v.size;omega) l,eq,← List.map_take,kept_short hs hv len end' lt]

theorem Visit.bound (hs : standard M) (hv : Prior M)
    (v : Replay M x y i r t) (hu : 0 < u) (le : u ≤ t) (len : x+u ≤ b) (end' : b ≤ M.length)
    (base : isOT ((valuation M).v y) = true) (ot : isOT ((valuation M).v i) = true)
    (ch : Chase M rk y (kids (M.take b) x) i B) (step : Visit M rk i k a q B P w) :
    (kids (M.take (x+u)) x).length ≤ P.length + 1 := by
  by_contra! lt
  have eq := v.frozen hs hv hu le len end' lt
  obtain ⟨S,es⟩ := (ch.move step).sublist
  obtain ⟨e,R,er,small,_⟩ := step.drop
  rw [er,es,List.append_assoc,List.singleton_append,take_slot (by omega),take_slot (by omega),
    List.map_append,List.map_cons] at eq
  have ez := (prefix_slot eq (by rw [List.length_map])).2
  exact small.not_ge ((le_sh base ot v.ge (step.sorted.1 w (by simp)).1).trans_eq ez.symm)

theorem Visit.unchanged (hs : standard M) (hv : Prior M)
    (v : Replay M x y i r t) (hu : 0 < u) (le : u ≤ t) (len : x+u ≤ b) (end' : b ≤ M.length)
    (ch : Chase M rk y (kids (M.take b) x) i B) (step : Visit M rk i k a q B P w)
    (hm : m ≤ P.length) (old : m < (kids (M.take (x+u)) x).length) :
    (P.take m).map (sh ((valuation M).v y) ((valuation M).v i)) = P.take m := by
  have eq := v.frozen hs hv hu le len end' old
  obtain ⟨S,es⟩ := (ch.move step).sublist
  obtain ⟨e,R,er,_⟩ := step.drop
  rw [er,es,List.append_assoc,List.take_append_of_le_length hm,List.take_append_of_le_length hm] at eq
  exact eq.symm



theorem Visit.after (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (step : Visit M rk i k a q B P w)
    {A R : List Nat} (eq : CL M i = A ++ c::R) (le : A.length ≤ P.length) : c ≤ k := by
  have hi := mem_children (cl_mem_children step.child)
  have row := earlier_row h hh (hi.1.trans hi.2) hr
  obtain ⟨e,S,er,lt,mem⟩ := step.drop
  rw [er] at row
  have low : (valuation M).o k < w := by
    rcases List.mem_cons.mp mem with h'|h'
    · exact h'.trans_lt lt
    exact ((List.pairwise_cons.mp (List.pairwise_append.mp row.2).2.1).1 _ h').trans_lt lt
  have hk := step.child
  rw [eq,List.mem_append] at hk
  rcases hk with hk|hk
  · have same := congrArg (List.take A.length) er
    rw [Divergence.kids,eq,← List.map_take,List.take_left,
      List.take_append_of_le_length le] at same
    have hm : (valuation M).o k ∈ P :=
      List.mem_of_mem_take (by rw [← same];exact List.mem_map_of_mem hk)
    exact (low.not_ge ((List.pairwise_append.mp step.sorted.2).2.2 _ hm w (by simp))).elim
  rcases List.mem_cons.mp hk with rfl|hk
  · exact le_rfl
  have ord := cl_sorted M i
  rw [eq] at ord
  exact ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hk).le

#print axioms Visit.after
#print axioms Visit.bound
#print axioms Visit.unchanged
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
