import Inverse.VaultReturnInnerReveal

/-! # The guard bound on a revealed leaf after several nested shifts -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {R : List T}

theorem OpeningPair.layer_drop (hs : standard M) (f : OpeningPair M x a y u m)
    (gap : LayerGap M x a u) :
    a+u ∈ children M (a+m) ∧ entry M 2 (a+u) = 0 ∧
    entry M 1 (a+u) ≤ entry M 1 a ∧
    entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a := by
  have := gap.before
  have := gap.last
  have := f.left.old
  have := gap.room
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
  obtain ⟨b,hb,hp⟩ := child_toward path (by omega) gap.room
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp hb).2

  have := gap.depth m (by omega)
  obtain rfl : b = a+u := by
    by_contra ne'
    have := anc0_e0_lt hp ne'
    omega
  have eq : entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a := by omega
  have := gap.drop eq m (by omega) (anc0_of_child leaf)
  have := f.high
  have := f.top
  exact ⟨hb,of_not_not (fun h => by have := J _ _ h (mem_children_iff.mp hb).2;omega),by omega,eq⟩

theorem OpeningPair.layer_visible (hs : standard M) (f : OpeningPair M x a y u m)
    (gap : LayerGap M x a u) :
    Opened M a (a+m) (a+u) := by
  obtain ⟨leaf,bot,_⟩ := f.layer_drop hs gap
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



theorem OpeningPair.layer_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true a)) (hr : rk true a < rk true n)
    (f : OpeningPair M x a y u m) (gap : LayerGap M x a u)
    (hy : x+u < y) (hl : y < M.length) (same : kids M a = kids (M.take (a+u)) a ++ R)
    (guard : TRIO.le1 M b a) (low : entry M 1 (a+u) ≤ entry M 1 b) :
    (valuation (M.take y)).v (x+u) ≤ (valuation M).v b := by
  have := gap.before
  have := gap.room
  have := f.high
  have := f.left.old
  have old : a+m < a+u := by omega
  have hu := (unseen_child H.std f.child f.high old f.hidden).1
  have hv' := (stable_jump_end H hv h hh hr f.child hu old gap.room same).symm.trans f.index
  have right := f.layer_visible H.std gap
  have right_rank := rank_at_child h f.counted
  have sm := right_rank.trans hr
  have hc := (mem_children f.child).2
  have gp := le1_par1_up guard (par1_of_child (mem_children_iff.mp f.child).2 (by omega)) hc
  have small : (valuation M).v b < (valuation M).v (a+m) := by
    have := (row_one guard).le
    have := (mem_children f.child).1
    exact strict_guard h gp (by omega) ((h.rank _ hc).1.trans sm)
  obtain ⟨leaf,_,le,_⟩ := f.layer_drop H.std gap
  obtain ⟨L,eq⟩ := right.first H.std gap.room
  have bound (k) (hk : k ∈ CL M (a+m)) : (valuation M).v k ≤ (valuation M).v b := by
    have lo : a+u ≤ k := by
      have ord := cl_sorted M (a+m)
      rw [eq] at hk ord
      rcases List.mem_cons.mp hk with rfl|mem
      · exact le_rfl
      exact ((List.pairwise_cons.mp ord).1 k mem).le
    have child := cl_mem_children hk
    have := child_mid H.std leaf child lo
    exact child_ceiling H h hh (fun nn sl => prev nn (sl.trans right_rank)) gp child
      ((h.rank _ (mem_children child).2).1.trans (rank_at_child h hk)) sm (by omega) (by omega)
  obtain ⟨lf,bot,_⟩ := f.left.leaf H.std (by omega)
  have st := Sibling.take (i:=y) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ hl).1.1
  have lo := counted_floor cons good (zero_take lf bot hy)
  have order := f.order
  rw [o_cl_eq cons good (by rw [List.length_take];omega : x+m < (M.take y).length),
    (output h hh hc sm).1] at order
  by_contra! lt
  apply order.not_gt
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨hv',lt_of_lt_of_le ?_ lo⟩
  unfold t2B
  change _ < step ((valuation M).v (a+m)) z ((valuation (M.take y)).v (x+u)) z z
  apply smaller (isOT_psi_zz (good.ot_v _ (by rw [List.length_take];omega)))
    _ (List.forall_mem_map.mpr (output h hh hc sm).2)
  intro s t mem
  obtain ⟨k,hk,e⟩ := List.mem_map.mp mem
  have ev := (output h hh (mem_children (cl_mem_children hk)).2 ((rank_at_child h hk).trans sm)).1
  rw [e] at ev
  have sub := (psi.inj ev).1.trans_le (bound k hk)
  exact ⟨psi_lt_psi_z_iff.mpr (.inl (sub.trans_lt lt)),fun _ ge => ((sub.trans_lt small).not_ge ge).elim⟩




#print axioms OpeningPair.layer_bound
#print axioms OpeningPair.layer_drop
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
