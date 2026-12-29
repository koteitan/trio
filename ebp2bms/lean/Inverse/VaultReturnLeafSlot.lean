import Inverse.VaultReturnIndexTrail

/-! # Read the counted slot immediately after its first non-bump child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem leaf_slot (hs : standard M) (hv : Prior M)
    (ch : c ∈ children M i) (mid : entry M 1 c = entry M 1 i+1)
    (leaf : u ∈ children M c) (bot : entry M 2 u = 0) :
    CL (M.take (u+1)) i = CL (M.take c) i ++ [c] := by
  have := (mem_children ch).1
  have := (mem_children leaf).1
  have old : c ∈ children (M.take (u+1)) i := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have mem : c ∈ CL (M.take (u+1)) i := by
    apply List.mem_filter.mpr
    refine ⟨old,decide_eq_true ⟨?_,?_⟩⟩
    · intro e
      have := bump_e1 e
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at this
      omega
    intro top
    have e := bump_of_topped (Sibling.take hs)
      (by rw [children_take,List.mem_filter];exact ⟨leaf,decide_eq_true (by omega)⟩ :
        u ∈ children (M.take (u+1)) c) top.2
    have he : entry (M.take (u+1)) 2 u = 1 := e2_of_col e
    rw [entry_take M 2 (by omega)] at he
    omega
  obtain ⟨A,eq,le⟩ := cl_tail (Sibling.take hs) (prior_part hv _) old
  rw [List.take_take,min_eq_left (by omega)] at eq
  have only (j) (hj : j ∈ A) : j = c := by
    have hc := cl_mem_children (show j ∈ CL (M.take (u+1)) i by rw [eq];exact List.mem_append_right _ hj)
    rw [children_take,List.mem_filter] at hc
    have := of_decide_eq_true hc.2
    have := le j hj
    by_contra ne
    exact not_anc_sib ch hc.1 (Ne.symm ne) (anc_between (anc0_of_child leaf) _ (by omega) (by omega))
  have ord := cl_sorted (M.take (u+1)) i
  rw [eq] at mem ord ⊢
  have h := (List.mem_append.mp mem).resolve_left (fun h => by
    have := (mem_children (cl_mem_children h)).2
    rw [List.length_take] at this
    omega)
  cases A with
  | nil => contradiction
  | cons j A =>
    have e := only _ List.mem_cons_self
    have nil : A = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro k hk
      have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hk
      rw [e,only _ (List.mem_cons_of_mem _ hk)] at lt
      exact lt_irrefl _ lt)
    rw [nil,e]

variable {U w : T} {P D : List T} {A : List Nat}
theorem FirstZero.target_next (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : FirstZero M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (tall : U < lev w)
    (eq : CL (M.take (u+1)) i = A ++ [c]) (len : A.length ≤ P.length) :
    A.length = P.length ∧ w = psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  obtain ⟨R,er⟩ := short_cl H.std hv (by omega : u+1 ≤ b) hl.le i
  rw [eq,List.append_assoc,List.singleton_append] at er
  rw [Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at total
  have same : A.length = P.length := by
    by_contra h
    have late := congrArg (List.drop (A.length+1)) total
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    have mem : w ∈ R.map (valuation (M.take b)).o := by rw [late];simp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have ck := (sib_order (cl_sorted _ _) er).2 k hk
    have col : k ∈ CL (M.take b) i := by simp [er,hk]
    have st := Sibling.take (i:=b) H.std
    rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    exact tall.not_ge ((f.later H hv ht hz mid branch l hl (le.trans_lt lt) col ck).trans le)
  exact ⟨same,(prefix_slot total (by simp [same])).2.symm.trans
    (f.only H.std hv hz mid branch l hl (le.trans_lt lt))⟩




variable {L : List T} {V W : T}
theorem Visit.after_conflict (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w)
    (f : HighLeaf M i c u) (hu : u < M.length) (mid : entry M 1 u = entry M 1 i+1)
    {A : List Nat} (he : CL (M.take (u+1)) i = A ++ [c]) (len : A.length = P.length)
    (lo : (valuation M).v a < V) (le : W ≤ (valuation M).v a)
    (target : w = psi V (Om W) z)
    (sub : V ≤ (valuation (M.take (u+1))).v c) : False := by
  have := H.len
  have := f.old
  obtain ⟨S,eq,_⟩ := extend H.std hv (by omega : u+1 ≤ M.length) he
  have hc : c ∈ CL M i := by simp [eq]
  have sm := (rank_at_child h hc).trans hr
  have upper := sub.trans_eq (index_fixed H.std hv (by omega : u+1 ≤ M.length)
    (List.ne_nil_of_mem (zero_take f.leaf.1 f.leaf.2.1 (by omega : u < u+1)))).symm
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






#print axioms leaf_slot
#print axioms FirstZero.target_next
#print axioms Visit.after_conflict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
