import Inverse.VaultReturnOpeningMatch

/-! # The first differing visit cannot drop at the newly revealed slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem ranked_floor (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (hk : k ∈ CL M i) :
    Om ((valuation M).v k) ≤ t2B ((valuation M).v i) (valuation M) (CL M i) := by
  have hmem := (mem_children (cl_mem_children hk)).2
  have hi := (mem_children (cl_mem_children hk)).1.trans hmem
  obtain ⟨A,B,eq⟩ := List.append_of_mem hk
  have row := earlier_row h hh hi hr
  have he := (output h hh hmem ((rank_at_child h hk).trans hr)).1
  have hle : Om ((valuation M).v k) ≤ (valuation M).o k := by rw [he];exact psi_le_psi_arg (z_le _)
  unfold t2B
  unfold Divergence.kids at row
  rw [eq,List.map_append,List.map_cons,he] at row ⊢
  obtain ⟨r,e⟩ := row_append (a:=(valuation M).v i) row
  rw [e]
  rw [he] at hle
  refine le_trans ?_ (larger r.1 r.2)
  exact (hle.trans (le_add_left_self (r.1 _ List.mem_cons_self).1 _)).trans
    (AT0.add_le_step (r.1 _ List.mem_cons_self).1)


variable {P L : List T} {V W w : T}

theorem Visit.conflict (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w)
    (f : Opened M i c u) (hu : u < M.length) (mid : entry M 1 u = entry M 1 i+1)
    (len : (CL (M.take u) i).length = P.length)
    (lo : (valuation M).v a < V) (le : W ≤ (valuation M).v a)
    (target : w = psi V (Om W) z)
    (sub : V ≤ (valuation (M.take u)).v c) : False := by
  have := H.len
  have := f.old
  obtain ⟨S,eq⟩ := f.cut H.std hv hu le_rfl
  rw [List.take_length] at eq
  have hc : c ∈ CL M i := by simp [eq]
  have sm := (rank_at_child h hc).trans hr
  have rc := (h.rank _ (mem_children f.child).2).1.trans sm
  have upper := sub.trans ((prior_v_le H.std hv f.old (by omega : u ≤ p) (by omega)).trans
    ((grow H h hh (by omega : c < p)).2 rc))
  have big := lo.trans_le upper
  have ck := lt_of_le_of_ne (step.after h hh hr eq len.le) (by
    intro e;rw [e,step.value] at big;exact lt_irrefl _ big)
  obtain ⟨leaf,zero,_⟩ := f.leaf H.std hu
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


#print axioms Visit.conflict
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
