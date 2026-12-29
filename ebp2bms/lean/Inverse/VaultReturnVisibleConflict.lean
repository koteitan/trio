import Inverse.VaultReturnVisibleTarget

/-! # A first visible leaf prevents the earlier drop at the same slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L : List T} {V W w : T}
theorem Visit.visible_conflict (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w)
    (f : FirstZero M i c u) (hu : u < M.length) (mid : entry M 1 u = entry M 1 i+1)
    {A : List Nat} (he : CL (M.take u) i = A ++ [c]) (len : A.length = P.length)
    (lo : (valuation M).v a < V) (le : W ≤ (valuation M).v a)
    (target : w = psi V (Om W) z)
    (sub : V ≤ (valuation (M.take u)).v c) : False := by
  have := H.len
  have := f.old
  obtain ⟨S,eq,_⟩ := extend H.std hv hu.le he
  have hc : c ∈ CL M i := by simp [eq]
  have sm := (rank_at_child h hc).trans hr
  have rc := (h.rank _ (mem_children f.child).2).1.trans sm
  have upper := sub.trans ((prior_v_le H.std hv f.old (by omega : u ≤ p) (by omega)).trans
    ((grow H h hh (by omega : c < p)).2 rc))
  have big := lo.trans_le upper
  have ck := lt_of_le_of_ne (step.after h hh hr eq len.le) (by
    intro e;rw [e,step.value] at big;exact lt_irrefl _ big)
  obtain ⟨leaf,zero,_⟩ := f.leaf
  have leaf_le := step.source_leaf H hv ht h hh prev hr hc f.high f.bot leaf
    (mid.trans f.high.symm) zero ck big
  have mem : u ∈ CL M c := List.mem_filter.mpr ⟨leaf,decide_eq_true (counted_zero zero)⟩
  have bound := (le_psi_sub (le.trans leaf_le)).trans (ranked_floor h hh sm mem)
  obtain ⟨e,T',er,lt,_⟩ := step.drop
  rw [Divergence.kids,eq,List.map_append,List.map_cons] at er
  have low := (prefix_slot er (by rwa [List.length_map])).2.trans_lt lt
  rw [target,(output h hh (mem_children f.child).2 sm).1] at low
  rcases psi_lt_psi_z_iff.mp low with h'|⟨_,h'⟩
  · exact upper.not_gt h'
  exact bound.not_gt h'



theorem Replay.match_visible (hs : standard M) (v : Replay M x y a r t)
    (f : FirstZero M x (x+m) (x+u)) (lt : u < t)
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

theorem Replay.visible_source (hs : standard M) (hv : Prior M) (v : Replay M x y i r t)
    (f : FirstZero M x (x+m) (x+u)) (lt : u < t)
    (mid : entry M 1 (x+u) = entry M 1 x+1)
    {A : List Nat} (row : CL (M.take (x+u)) x = A ++ [x+m]) :
    ∃ D, CL (M.take (i+u)) i = D ++ [i+m] ∧ D.length = A.length ∧
      FirstZero M i (i+m) (i+u) ∧ entry M 1 (i+u) = entry M 1 i+1 := by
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
  obtain ⟨leaf,high,zero⟩ := v.match_visible hs f lt mid
  have hm := v.same.middle (by omega : m < t)
  have h := f.high
  have hp := par1_of_child (mem_children_iff.mp f.child).2 (show entry M 1 x < entry M 1 (x+m) by omega)
  rw [if_pos (le1_par1_up (le1_self (by omega)) hp (by omega))] at hm
  have := v.same.base v.pos (by omega)
  have bot : entry M 2 (i+m) = 1 := (e2_of_col (v.same m (by omega))).trans f.bot
  refine ⟨D,ed,by omega,⟨(v.same.child_iff hs (by omega) v.size (by omega : m < t)).mp f.child,
    by omega,by omega,bot,?_,leaf,zero,by omega⟩,high⟩
  have e := v.rows u (by omega) lt.le
  rw [Divergence.kids,Divergence.kids,row,ed,List.map_append,List.map_singleton,List.map_append,
    List.map_singleton,List.map_append,List.map_singleton] at e
  have eq : (valuation (M.take (i+u))).o (i+m) =
      sh ((valuation M).v y) ((valuation M).v i) ((valuation (M.take (x+u))).o (x+m)) :=
    by simpa using congrArg List.getLast? e
  have xl := Sibling.take (i:=x+u) hs
  have il := Sibling.take (i:=i+u) hs
  have good := (hv _ (by omega : i+u < M.length)).1.1
  have len : i+m < (M.take (i+u)).length := by rw [List.length_take];omega
  rw [o_cl_eq (consistent xl.1 xl.2) (hv _ (by omega : x+u < M.length)).1.1
    (by rw [List.length_take];omega : x+m < (M.take (x+u)).length),
    Walk.empty (sInvXJ_std xl.1 xl.2).1.toSInv (by rw [List.length_take];omega : x+m < (M.take (x+u)).length) f.top,
    o_cl_eq (consistent il.1 il.2) good len] at eq
  apply empty_top il (by rw [entry_take M 2 (by omega),bot])
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  have gt := (show z < Om ((valuation (M.take (i+u))).v k) from z_lt_psi _ _ _).trans_le
    (counted_floor (consistent il.1 il.2) good hk)
  by_cases h : (valuation M).v y < (valuation (M.take (x+u))).v (x+m)
  · rw [sh_psi_gt h] at eq
    exact gt.ne (sh_z.symm.trans (psi.inj eq).2.1.symm)
  rw [sh_psi_le h] at eq
  exact gt.ne (psi.inj eq).2.1.symm


#print axioms Visit.visible_conflict
#print axioms Replay.visible_source
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
