import Inverse.VaultReturnOpeningPair

/-! # The first difference is a strict middle-row drop below a pair of matching children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem OpeningPair.drop (hs : standard M) (f : OpeningPair M x a y u m)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u) :
    a+u ∈ children M (a+m) ∧ entry M 2 (a+u) = 0 ∧
    entry M 1 (a+u) ≤ entry M 1 a ∧
    (entry M 1 (a+u) < entry M 1 (x+u) ∨ entry M 1 (x+u) = entry M 1 x + 1) := by
  have := fit.before
  have := fit.depth
  have := f.left.old
  have := gap.size
  obtain ⟨leaf,zero,le⟩ := f.left.leaf hs (by omega)
  obtain ⟨jump,top⟩ := unseen_child hs f.child f.high (by omega : a+m < a+u) f.hidden
  have cnt : Counted M a (a+m) := of_decide_eq_true (List.mem_filter.mp f.counted).2
  have op : topped M (a+m) ≠ true := fun h => cnt.2
    ⟨List.any_eq_true.mpr ⟨_,List.mem_range.mpr (by have := upg_lt_len jump;omega),decide_eq_true jump⟩,h⟩
  obtain ⟨k,hk,ne⟩ : ∃ k ∈ children M (a+m), col M k ≠ Ytosk.bump M (a+m) := by
    unfold topped at op
    cases e : (children M (a+m)).getLast? with
    | none => rw [e] at op;exact (op rfl).elim
    | some k =>
      rw [e] at op
      exact ⟨k,List.mem_of_getLast? e,fun eq => op (decide_eq_true eq)⟩
  have late : a+u ≤ k := by
    by_contra! lt
    have mem : k ∈ children (M.take (a+u)) (a+m) := by
      rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true lt⟩
    have e := bump_of_topped (Sibling.take hs) mem top
    rw [col_take M lt,bump_take M (by omega)] at e
    contradiction
  have path := anc_between (anc0_of_child hk) (a+u) (by omega) late
  obtain ⟨b,hb,hp⟩ := child_toward path (by omega) gap.size
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp hb).2
  have := fit.same.depth (by omega : m < u)
  have hd := gap.drop
  rw [entry_col M (a+u)] at hd
  simp only [heartCol,TRIO.collt] at hd
  obtain rfl : b = a+u := by
    by_contra ne'
    have := anc0_e0_lt hp ne'
    omega
  have root := fit.same.middle fit.pos
  simp only [Nat.add_zero,if_pos (le1_self (by omega : x < M.length))] at root
  have := f.high
  have := f.left.high
  have alt : entry M 1 (a+u) ≤ entry M 1 a ∧
      (entry M 1 (a+u) < entry M 1 (x+u) ∨ entry M 1 (x+u) = entry M 1 x + 1) := by
    split at hd
    · rename_i guard
      have := (le1_window (by omega) (row_one guard)).mp guard _ (row_one guard)
        (Anc0.refl _) (by omega)
      omega
    omega
  exact ⟨hb,of_not_not (fun h => by have := J _ _ h (mem_children_iff.mp hb).2;omega),alt⟩

theorem OpeningPair.visible (hs : standard M) (f : OpeningPair M x a y u m)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u) :
    Opened M a (a+m) (a+u) := by
  obtain ⟨leaf,bot,_⟩ := f.drop hs fit gap
  have := f.left.old
  refine ⟨f.child,by omega,f.high,f.top,f.hidden,?_⟩
  apply List.mem_filter.mpr
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨f.child,decide_eq_true (by omega)⟩,
    decide_eq_true ⟨?_,?_⟩⟩
  · rw [col_take _ (by omega),bump_take _ (by omega)]
    intro eq
    have := bump_e1 eq
    have := f.high
    omega
  intro h
  have hm : a+u ∈ children (M.take (a+u+1)) (a+m) := by
    rw [children_take,List.mem_filter];exact ⟨leaf,decide_eq_true (by omega)⟩
  have e := e2_of_col (bump_of_topped (Sibling.take hs) hm h.2)
  rw [entry_take M 2 (by omega),bot] at e
  contradiction


#print axioms OpeningPair.drop
#print axioms OpeningPair.visible
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
