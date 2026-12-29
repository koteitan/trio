import Inverse.VaultReturnOpeningSource

/-! # Copying the first visible column before the first drop -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Replay.match_open (hs : standard M) (hv : Prior M) (v : Replay M x y a r t)
    (f : Opened M x (x+m) (x+u)) (lt : u < t)
    (mid : entry M 1 (x+u) = entry M 1 x+1) :
    Opened M a (a+m) (a+u) ∧ entry M 1 (a+u) = entry M 1 a+1 := by
  have := v.before
  have := v.size
  have := (mem_children f.child).1
  have := f.old
  have X := (sInvXJ_std hs.1 hs.2).1
  have ha : Anc0 M a (a+m) :=
    (v.same.ancestor (by omega : m ≤ t) (Nat.zero_le _) (v.same.depth (by omega))).mp (anc0_of_child f.child)
  obtain ⟨k,hk,hp⟩ := child_toward ha (by omega) (by omega)
  obtain rfl : k = a+m := by
    by_contra hn
    have := anc0_e0_lt hp hn
    have := X.r0p _ _ (mem_children_iff.mp hk).2
    have := X.r0p _ _ (mem_children_iff.mp f.child).2
    have := v.depth
    have := v.same.depth (by omega : m < t)
    omega
  have leaf := (f.leaf hs (by omega)).1
  have path := anc_between (anc0_of_child leaf) (x+u-1) (by omega) (by omega)
  have eq := hidden_row hs hv f.child f.old path f.hidden
  have len := congrArg List.length (v.rows u (by omega) lt.le)
  have prev := congrArg List.length (v.rows m (by omega) (by omega))
  obtain ⟨R,he⟩ := short_cl hs hv (by omega : a+m ≤ a+u) (by omega) a
  simp only [Divergence.kids,List.length_map,he,List.length_append,eq] at len prev
  have nil := List.length_eq_zero_iff.mp (by omega : R.length = 0)
  rw [nil,List.append_nil] at he

  have hidden : a+m ∉ CL (M.take (a+u)) a := by
    rw [he]
    intro h
    have := (mem_children (cl_mem_children h)).2
    rw [List.length_take] at this
    omega
  have high' := f.high
  have hp := par1_of_child (mem_children_iff.mp f.child).2
    (show entry M 1 x < entry M 1 (x+m) by omega)
  have hp' := par1_same_of_eq (mem_children leaf).2 (mem_children_iff.mp leaf).2 (by omega) hp
  have guard := le1_self (by omega : x < M.length)
  have root := v.same.base v.pos (by omega)
  have high := v.same.middle (by omega : m < t)
  have diff := v.same.middle lt
  rw [if_pos (le1_par1_up guard hp (by omega))] at high
  rw [if_pos (le1_par1_up guard hp' (by omega))] at diff
  have bot : entry M 2 (a+m) = 1 := (e2_of_col (v.same m (by omega))).trans f.bot
  have zero : entry M 2 (a+u) = 0 := (e2_of_col (v.same u lt)).trans (f.leaf hs (by omega)).2.1
  have leaf : a+u ∈ children M (a+m) := by
    have pa := (v.same.ancestor lt.le (by omega : m ≤ u) (v.same.depth lt)).mp (anc0_of_child leaf)
    obtain ⟨b,hb,ha⟩ := child_toward pa (by omega) (by omega)
    obtain rfl : b = a+u := by
      by_contra hn
      have := anc0_e0_lt ha hn
      have := X.r0p _ _ (mem_children_iff.mp hb).2
      have := X.r0p _ _ (mem_children_iff.mp leaf).2
      have := v.same.depth (by omega : m < t)
      have := v.same.depth lt
      omega
    exact hb
  refine ⟨⟨hk,by omega,by omega,bot,hidden,?_⟩,by omega⟩
  apply List.mem_filter.mpr
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true (by omega)⟩,
    decide_eq_true ⟨?_,?_⟩⟩
  · rw [col_take _ (by omega),bump_take _ (by omega)]
    intro eq
    have := bump_e1 eq
    omega
  intro h
  have hm : a+u ∈ children (M.take (a+u+1)) (a+m) := by
    rw [children_take,List.mem_filter];exact ⟨leaf,decide_eq_true (by omega)⟩
  have e := e2_of_col (bump_of_topped (Sibling.take hs) hm h.2)
  rw [entry_take M 2 (by omega),zero] at e
  contradiction




#print axioms Replay.match_open
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
