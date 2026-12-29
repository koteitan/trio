import Inverse.VaultReturnExitEqual

/-! # Equality at an old output forces equality at every counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem old_le (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (hc : c < p) :
    (valuation (M.take p)).o c ≤ (valuation M).o c := by
  have h := prior_le hs hv hc (by omega : p ≤ M.length-1) (by omega)
  exact h.trans ((Truncation.erase hs (by omega : M.length-1+1 = M.length) hg
    (hv _ (by omega)).1.1.ot_o).2 c (by omega)).1

theorem still_child (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (hj : j ∈ CL (M.take p) i)
    (eq : (valuation (M.take p)).o i = (valuation M).o i) :
    (valuation (M.take p)).o j = (valuation M).o j := by
  have st := Sibling.take (i:=p) hs
  have cons := consistent st.1 st.2
  have new := consistent hs.1 hs.2
  have good := (hv _ hl).1.1
  have hsize := (mem_children (cl_mem_children hj)).2
  have hi := (mem_children (cl_mem_children hj)).1.trans hsize
  have jp := hsize
  rw [List.length_take] at jp
  have := (mem_children (cl_mem_children hj)).1
  by_contra ne
  have inc := (old_le hs hv hg hl (by omega : j < p)).lt_of_ne ne
  obtain ⟨A,B,e⟩ := List.append_of_mem hj
  cases B with
  | cons k B =>
    rw [← List.singleton_append (x:=j),← List.append_assoc] at e
    obtain ⟨_,_,stable,_⟩ := extend hs hv hl.le e
    exact ne (by simpa using congrArg List.getLast? stable.symm)
  | nil =>
    obtain ⟨R,er,stable,root⟩ := extend hs hv hl.le e
    obtain ⟨_,s,t,out⟩ := single_o new hg (by omega : j < M.length)
    apply eq.not_lt
    rw [o_cl_eq cons good hi,o_cl_eq new hg (by omega : i < M.length),root]
    apply psi_lt_psi_z_iff.mpr
    refine .inr ⟨rfl,?_⟩
    apply Divergence.compare (cl_vals new hg (by omega : i < M.length)) (cl_vals cons good hi)
    refine ⟨A.map (valuation M).o,R.map (valuation M).o,[(valuation (M.take p)).o j],s,t,
      by rw [er,List.map_append,List.map_cons,out],
      by rw [e,List.map_append,List.map_singleton,stable],?_⟩
    intro a b hm
    have h := List.mem_singleton.mp hm
    refine ⟨h.trans_lt (inc.trans_eq out),?_⟩
    intro hy _ ha
    exfalso
    rw [o_cl_eq cons good hsize] at h
    rw [o_cl_eq new hg (by omega : j < M.length)] at out
    by_cases top : topped (M.take p) j = true
    · rw [Walk.empty (sInvXJ_std st.1 st.2).1.toSInv hsize top] at h
      exact (z_le _).not_gt (hy.trans_eq (psi.inj h).2.1)
    exact ha.ne ((psi.inj h).1.trans ((frozen hs hv (by omega : j < p) hl.le top).trans (psi.inj out).1))

theorem still_bump (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (pos : entry (M.take p) 1 i ≠ 0) (top : entry (M.take p) 2 i ≠ 0)
    (hp : par (M.take p) 1 i = some m)
    (ch : j ∈ children (M.take p) i) (eq : col (M.take p) j = bump (M.take p) i)
    (child : k ∈ children (M.take p) j)
    (same : (valuation (M.take p)).v i = (valuation M).v i) :
    (valuation (M.take p)).o k = (valuation M).o k := by
  have good := (hv _ hl).1.1
  have kl := (mem_children child).2
  rw [List.length_take] at kl
  have := (mem_children ch).1
  have := (mem_children child).1
  by_contra ne
  have less := (old_le hs hv hg hl (by omega : k < p)).lt_of_ne ne
  obtain ⟨A,row⟩ := grew_last hs hv hl.le top ch (anc0_of_child child) (by omega) less
  obtain ⟨B,sub⟩ := grew_last hs hv hl.le (by rw [show entry (M.take p) 2 j = 1 from e2_of_col eq];decide)
    child (.refl _) (by omega) less
  have bump : bumpTerm (M.take p) (valuation (M.take p)) i j < bumpTerm M (valuation M) i j := by
    have shape := eq
    rw [col_take M (by omega),bump_take M (by omega)] at shape
    have old := fun k (h : k ∈ children (M.take p) j) => good.ot_o k (mem_children h).2
    have new := fun k (h : k ∈ children M j) => hg.ot_o k (mem_children h).2
    unfold bumpTerm
    rw [if_pos eq,if_pos shape]
    apply omega_lt_omega (isOT_sumN _ (List.forall_mem_map.mpr old))
      (isOT_sumN _ (List.forall_mem_map.mpr new))
    apply StrictTake.kids_step old new (B:=[]) (by simp) sub _ less [] (by simp)
    intro k h
    rw [children_take,List.mem_filter] at h
    exact old_le hs hv hg hl (of_decide_eq_true h.2)
  have old := fun j (_ : j ∈ children (M.take p) i) => isOT_bumpTerm good i j
  have new := fun j (_ : j ∈ children M i) => isOT_bumpTerm hg i j
  have step : bumpW (M.take p) (valuation (M.take p)) i < bumpW M (valuation M) i := by
    apply omega_lt_omega (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr old⟩))
      (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr new⟩))
    apply StrictTake.kids_step old new (B:=[]) (by simp) row _ bump [one] (by simp [isOT_one])
    intro j hj
    rw [children_take,List.mem_filter] at hj
    exact bumpTerm_prefix_le (by omega : i < p) (of_decide_eq_true hj.2)
      (fun _ _ _ h => old_le hs hv hg hl h)
      (fun _ _ _ h => good.ot_o _ (by rw [List.length_take];omega))
      (fun _ _ h => hg.ot_o _ (mem_children h).2)
  have st := Sibling.take (i:=p) hs
  have cons := consistent st.1 st.2
  have full := consistent hs.1 hs.2
  have ot := good.ot_v _ ((par_lt _ _ _ _ hp).trans ((mem_children ch).1.trans (mem_children ch).2))
  have one' : Pieces (blocks (M.take p) (valuation (M.take p)) i) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons good (mem_children h).2)
  have two' : Pieces (blocks M (valuation M) i) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o full hg (mem_children h).2)
  rw [bump_weight one',bump_weight two'] at step
  rw [subscript cons ((mem_children ch).1.trans (mem_children ch).2) pos top hp ot one'] at same
  have root := read_prefix hs hv (by omega : i < p) (par_lt _ _ _ _ hp) hl.le (.inl hp)
  rw [par_take M 1 _ (by omega)] at hp
  rw [entry_take M 1 (by omega)] at pos
  rw [entry_take M 2 (by omega)] at top
  rw [subscript full (by omega : i < M.length) pos top hp (by rwa [← root]) two',← root] at same
  exact same.not_lt (add_lt_add_left _ step)

#print axioms still_bump


#print axioms still_child
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
