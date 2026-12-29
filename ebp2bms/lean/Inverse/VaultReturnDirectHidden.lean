import Inverse.VaultReturnQuietInterval

/-! # An uncounted new direct child forces a strict difference at the previous slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {A D F : List Nat}

theorem MatchedRow.old_gain (hs : standard M) (hv : Prior M)
    (row : MatchedRow M x b a u s q A D F) (len : x+u < b) (size : b < M.length)
    (path : Anc0 M (x+s) (x+u)) (same : CL (M.take (x+u+1)) (x+s) = CL (M.take (x+u)) (x+s)) :
    (valuation (M.take (a+u))).o (a+q) < (valuation (M.take b)).o (x+q) := by
  by_contra! rev
  have pair := row.lower
  have eq := (pair.upper.antisymm rev).symm.trans
    (of_not_not (fun ne => rev.not_gt (pair.strict ne)))
  have mem : x+q ∈ CL (M.take (x+u)) (x+s) := by simp [row.old]
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children mem)
  rw [List.length_take] at le
  have extend' (v) (lo : x+u ≤ v) (hi : v ≤ M.length) :=
    extend (Sibling.take (i:=v) hs) (prior_part hv v)
      (by rw [List.length_take];omega : x+u ≤ (M.take v).length)
      (by rw [List.take_take,min_eq_left lo,row.old] :
        CL ((M.take v).take (x+u)) (x+s) = A ++ [x+q])
  obtain ⟨_,_,terms,_⟩ := extend' b len.le size.le
  obtain ⟨_,_,_,base⟩ := extend' (x+u+1) (by omega) (by omega)
  rw [List.take_take,min_eq_left len.le] at terms
  rw [List.take_take,min_eq_left (by omega)] at base
  apply must_grow hs hv len size (R:=D.map (valuation (M.take b)).o) _ (by omega) path base.symm same
  rw [Divergence.kids,Divergence.kids,row.left,row.old,List.map_append,List.map_cons,terms,
    eq,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]

theorem MatchedRow.hidden (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (row : MatchedRow M x b a u s q A D F) (len : x+u < b) (size : b < M.length)
    (br : ZeroBridge M x b a (x+s) (a+s)) (gap : HeartGap M x a r u)
    (ch : x+u ∈ children M (x+s)) (high : entry M 1 (x+u) = entry M 1 (x+s)+1)
    (hidden : x+u ∉ CL (M.take (x+u+1)) (x+s)) (sm : rk true (a+s) < rk true n) :
    (valuation M).o (a+q) < (valuation (M.take b)).o (x+q) := by
  have mem : a+q ∈ CL (M.take (a+u)) (a+s) := by simp [row.peer]
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children mem)
  rw [List.length_take] at le
  have jump := (unseen_child H.std ch high (by omega) hidden).1
  have stop := br.stop_jump H.std gap (by omega) ch jump
  have old := hidden_row H.std hv ch (by omega : x+u < x+u+1)
    (by rw [Nat.add_sub_cancel];exact .refl _) hidden
  have closed (j) (lo : a+s < j) (hi : j < a+u) (path : Anc0 M j (a+u)) : False := by
    have up := (gap.same.ancestor (by omega : j-a ≤ u) (by omega : s ≤ j-a)
      (gap.same.depth (by omega : j-a < u)))
    by_cases ha : Anc0 M (a+s) (a+u)
    · have peer := direct_peer H.std gap (by omega) ch ha
      have := (anc0_par path (by omega) (mem_children_iff.mp peer).2).le
      omega
    have := (mem_children ch).1
    have mid := up.mp (anc_between (anc0_of_child ch) _ (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega)] at mid
    exact ha (mid.trans path)
  have rank := rank_at_child h (show a+q ∈ CL M (a+s) by simp [row.right])
  rw [← quiet_interval H hv h hh gap.size closed stop lt (by omega) (rank.trans sm)]
  exact row.old_gain H.std hv len size (anc0_of_child ch) old



theorem MatchedRow.direct_low (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (row : MatchedRow M x b a u s q A D (k::F))
    (br : ZeroBridge M x b a (x+s) (a+s)) (gap : HeartGap M x a r u)
    (ch : x+u ∈ children M (x+s)) (prior : Before M p rk (rk true (a+s)))
    (sm : rk true (a+s) < rk true n) :
    lev ((valuation M).o k) ≤ succ ((valuation M).v (a+s)) := by
  have mem : k ∈ CL M (a+s) := by simp [row.right]
  have old : s < u := by have := (mem_children ch).1;omega
  have peer : a+u ∈ children M (a+s) := by
    apply direct_peer H.std gap old ch
    apply growing_list H.std hv (by omega) gap.size
    intro eq
    rw [row.right,row.peer] at eq
    have := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    omega
  have late : a+u ≤ k := by
    by_contra! lt
    have early := cl_earlier peer mem lt
    have ord := cl_sorted M (a+s)
    rw [row.peer] at early
    rw [row.right,← List.singleton_append (x:=a+q),← List.append_assoc] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ early _ List.mem_cons_self)
  have bot : entry M 2 (a+u) = 0 := by
    by_cases low : entry M 1 (a+u) ≤ entry M 1 (a+s)
    · exact flat_zero H.std br.right.here low peer
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.r0p _ _ (mem_children_iff.mp peer).2
    have := X.r0p _ _ (mem_children_iff.mp ch).2
    have := X.r1s _ _ (mem_children_iff.mp ch).2
    have := X.z2 (x+u)
    have := gap.same.depth old
    have := br.offset
    have := (mem_children ch).2
    have := gap.same.base gap.pos (by omega)
    have dr := gap.drop
    rw [entry_col M (a+u),heartCol] at dr
    simp only [TRIO.collt] at dr
    split at dr <;> omega
  have zero : ZeroChild M (a+s) (a+u) := ⟨peer,br.right.here,bot⟩
  have child := cl_mem_children mem
  have next : ZeroChild M (a+s) k := ⟨child,br.right.here,zero.zero H.std child late⟩
  have kl := (mem_children child).2
  have rank := rank_at_child h mem
  have sub := (h.rank _ kl).1.trans rank
  rcases lt_trichotomy (entry M 1 k) (entry M 1 (a+s)) with lt|eq|gt
  · rw [(output h hh kl (rank.trans sm)).1,lev_psi]
    exact (child_below_parent H h hh prior child sub sm lt).le.trans (lt_succ_iff.mpr le_rfl).le
  · rw [(output h hh kl (rank.trans sm)).1,lev_psi]
    exact (same_level_bound H h hh prior br.right.here next.endZero eq child sub sm).trans
      (lt_succ_iff.mpr le_rfl).le
  exact (next.successor H h hh sm gt).le

#print axioms MatchedRow.direct_low
#print axioms MatchedRow.hidden
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
