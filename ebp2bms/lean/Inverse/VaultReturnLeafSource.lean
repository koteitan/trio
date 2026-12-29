import Inverse.VaultReturnLeafCompare

/-! # The aligned source leaf gives a lower bound on its whole branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Replay.match_leaf (hs : standard M) (v : Replay M x y a r t)
    (f : HighLeaf M x (x+m) (x+u)) (lt : u < t)
    (mid : entry M 1 (x+u) = entry M 1 x+1) :
    a+u ∈ children M (a+m) ∧ entry M 1 (a+u) = entry M 1 a+1 ∧ entry M 2 (a+u) = 0 := by
  have := v.before
  have := v.size
  have := (mem_children f.child).1
  have := f.old
  have X := (sInvXJ_std hs.1 hs.2).1
  have leaf := f.leaf.1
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
  have zero : entry M 2 (a+u) = 0 := (e2_of_col (v.same u lt)).trans f.leaf.2.1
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
  exact ⟨leaf,by omega,zero⟩

theorem Replay.leaf_source (hs : standard M) (hv : Prior M) (v : Replay M x y i r t)
    (f : HighLeaf M x (x+m) (x+u)) (lt : u < t)
    (mid : entry M 1 (x+u) = entry M 1 x+1)
    {A : List Nat} (row : CL (M.take (x+u)) x = A ++ [x+m]) :
    ∃ D, CL (M.take (i+u)) i = D ++ [i+m] ∧ D.length = A.length ∧
      HighLeaf M i (i+m) (i+u) ∧ entry M 1 (i+u) = entry M 1 i+1 := by
  have := v.size
  have := v.before
  have old := f.old
  have := (mem_children f.child).1
  have sizes (l) (pos : 0 < l) (le : l ≤ u) :
      (CL (M.take (i+l)) i).length = (CL (M.take (x+l)) x).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length (v.rows l pos (by omega))
  have count := sizes u (by omega) le_rfl
  rw [row,List.length_append,List.length_singleton] at count
  rcases nil_or_snoc (CL (M.take (i+u)) i) with nil|⟨D,z',ed⟩
  · simp [nil] at count
  obtain ⟨m',_,_,same,rfl⟩ := HeartMatch.last_slot hs hv (r:=r) (fun _ h => v.same _ (by omega))
    (by omega) (by omega) sizes row ed
  obtain rfl : m = m' := by omega
  rw [ed,List.length_append,List.length_singleton] at count
  obtain ⟨leaf,high,zero⟩ := v.match_leaf hs f lt mid
  have hm := v.same.middle (by omega : m < t)
  have h := f.high
  have hp := par1_of_child (mem_children_iff.mp f.child).2 (show entry M 1 x < entry M 1 (x+m) by omega)
  rw [if_pos (le1_par1_up (le1_self (by omega)) hp (by omega))] at hm
  have := v.same.base v.pos (by omega)
  have bot : entry M 2 (i+m) = 1 := (e2_of_col (v.same m (by omega))).trans f.bot
  refine ⟨D,ed,by omega,⟨(v.same.child_iff hs (by omega) v.size (by omega : m < t)).mp f.child,
    by omega,by omega,bot,leaf,zero,by omega⟩,high⟩

variable {P L : List T} {w : T}

theorem Visit.leaf_conflict (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w)
    (f : HighLeaf M x (x+m) (x+u)) (zero : entry M 2 x = 0)
    (mid : entry M 1 (x+u) = entry M 1 x+1)
    (branch : HighBranch M x (b-1)) (len : x+u+1 < b) (hl : b < M.length)
    (fi : HighLeaf M i (i+m) (i+u)) (mi : entry M 1 (i+u) = entry M 1 i+1)
    {A : List Nat} (he : CL (M.take (i+u)) i = A ++ [i+m]) (count : A.length = P.length)
    (lo : (valuation M).v a < (valuation (M.take b)).v (x+m))
    (le : (valuation (M.take b)).v (x+u) ≤ (valuation M).v a)
    (target : w = (valuation (M.take b)).o (x+m))
    (sub : (valuation (M.take b)).v (x+m) ≤ (valuation (M.take (i+u))).v (i+m))
    (copy : BranchStep M x i (u+1) ((valuation M).v y) ((valuation M).v i))
    (ot : isOT ((valuation M).v y) = true) (ge : (valuation M).v y ≤ (valuation M).v i) : False := by
  have := H.len
  have := fi.old
  have hi := (mem_children fi.child).1
  have il := (mem_children fi.leaf.1).2
  obtain ⟨S,eq,_⟩ := extend H.std hv il.le he
  have hc : i+m ∈ CL M i := by simp [eq]
  have sm := (rank_at_child h hc).trans hr
  have rc := (h.rank _ (mem_children fi.child).2).1.trans sm
  have upper := sub.trans ((prior_v_le H.std hv fi.old (by omega : i+u ≤ p) (by omega)).trans
    ((grow H h hh (by omega : i+m < p)).2 rc))
  have big := lo.trans_le upper
  have ck := lt_of_le_of_ne (step.after h hh hr eq count.le) (by
    intro e;rw [e,step.value] at big;exact lt_irrefl _ big)
  obtain ⟨leaf,bot,_⟩ := fi.leaf
  have leaf_le := step.source_leaf H hv ht h hh prev hr hc fi.high fi.bot leaf
    (mi.trans fi.high.symm) bot ck big
  have mem : i+u ∈ CL M (i+m) := List.mem_filter.mpr ⟨leaf,decide_eq_true (counted_zero bot)⟩
  obtain ⟨e,T',er,lt,_⟩ := step.drop
  rw [Divergence.kids,eq,List.map_append,List.map_cons] at er
  have low := (prefix_slot er (by rwa [List.length_map])).2.trans_lt lt
  rw [target] at low
  obtain ⟨cl,out⟩ := f.closed H.std hv zero mid branch len hl (le.trans_lt lo)
  have vi := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans hr)
  apply low.not_ge
  apply copy.leaf_compare H hv h hh prev hr ot vi ge len hl (by omega) f.leaf.1 f.leaf.2.1
    cl hc (by have := fi.high;omega) fi.bot upper
  rw [out,(output h hh il ((rank_at_child h mem).trans sm)).1]
  rcases (le.trans leaf_le).lt_or_eq with l|eq'
  · exact (psi_lt_psi_z_iff.mpr (.inl l)).le
  rw [eq']
  exact psi_le_psi_arg (z_le _)


#print axioms Replay.leaf_source
#print axioms Visit.leaf_conflict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
