import Inverse.VaultReturnHighLeaf

/-! # A copied row bounds the original row through its last leaf -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T} {A : List Nat} {L : List T}

theorem row_bound_map {f g : Nat → T} {w e : T}
    (hl : Row (A.map f ++ [w])) (hr : Row (A.map g ++ e::L))
    (low : ∀ x ∈ A.map g ++ e::L, lev x ≤ V)
    (before : ∀ j ∈ A, f j ≤ g j) (last : w ≤ e) :
    spArg V z (sumN (A.map f ++ [w])) ≤ spArg V z (sumN (A.map g ++ e::L)) := by
  by_contra! lt
  have no := no_outrun_below hr hl lt.le low
  have same := map_cancel before no
  rw [same] at no lt hr
  have eq := last.antisymm (head_le (Outrun.cancel no))
  subst w
  apply lt.not_ge
  apply ordered_le hr hl
  exact .inl ⟨L,by simp⟩

theorem BranchStep.leaf_compare (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : BranchStep M x i (u+1) V U) (v : isOT V = true) (ot : isOT U = true)
    (le : V ≤ U) (len : x+u+1 < b) (hl : b < M.length) (size : i+u+1 ≤ M.length)
    (left : x+u ∈ children M (x+m)) (zero : entry M 2 (x+u) = 0)
    (cl : CL (M.take b) (x+m) = CL (M.take (x+u)) (x+m) ++ [x+u])
    (ch : i+m ∈ CL M i) (mid : entry M 1 i < entry M 1 (i+m)) (top : entry M 2 (i+m) = 1)
    (sub : (valuation (M.take b)).v (x+m) ≤ (valuation M).v (i+m))
    (last : (valuation (M.take b)).o (x+u) ≤ (valuation M).o (i+u)) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  have := (mem_children left).1
  have xm : x < x+m := by have := (mem_children (cl_mem_children ch)).1;omega
  have ci := (mem_children (cl_mem_children ch)).2
  have rank := rank_at_child h ch
  have sm := rank.trans hr
  have st := Sibling.take (i:=b) H.std
  have good := (hv _ hl).1.1
  have lm : x+m < (M.take b).length := by rw [List.length_take];omega
  rw [o_cl_eq (consistent st.1 st.2) good lm,(output h hh ci sm).1]
  rcases sub.lt_or_eq with lt|eq
  · exact (psi_lt_psi_z_iff.mpr (.inl lt)).le
  rw [eq]
  apply psi_le_psi_arg
  obtain ⟨_,d,eq',map⟩ := step
  simp only [← Nat.add_assoc] at map
  let A := CL (M.take (x+u)) (x+m)
  have row : CL (M.take (x+u+1)) (x+m) = A ++ [x+u] :=
    cl_snoc H.std hv left (zero_take left zero (by omega))
  have mr := map.cl _ xm (by rw [List.length_take];omega)
  rw [row,List.map_append,List.map_singleton,show x+m+d = i+m by omega,
    show x+u+d = i+u by omega] at mr
  obtain ⟨R,er,stable,_⟩ := extend H.std hv size mr
  obtain ⟨D,ed,old,_⟩ := extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u+1 ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left len.le];exact row :
      CL ((M.take b).take (x+u+1)) (x+m) = A ++ [x+u])
  rw [List.take_take,min_eq_left len.le] at old
  have hl' : Row (kids (M.take b) (x+m)) := cl_vals (consistent st.1 st.2) good lm
  have hr' := earlier_row h hh ci sm
  have low : ∀ e ∈ kids M (i+m), lev e ≤ (valuation M).v (i+m) := by
    intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    have kl := (mem_children (cl_mem_children hk)).2
    rw [(output h hh kl ((rank_at_child h hk).trans sm)).1,lev_psi]
    exact (one_child_le H h hh (fun nn lt => prior nn (lt.trans rank))
      (cl_mem_children ch) mid top sm hk).2.1
  change CL (M.take b) (x+m) = A ++ [x+u] at cl
  unfold t2B
  unfold Divergence.kids at hl' hr' low
  rw [cl,List.map_append,List.map_singleton,old] at hl' ⊢
  rw [er,List.map_append,List.map_cons,stable,List.map_map] at hr' low ⊢
  apply row_bound_map hl' hr' low _ last
  intro j hj
  have mem : j ∈ CL (M.take (x+u+1)) (x+m) := by rw [row];exact List.mem_append_left _ hj
  obtain ⟨lt,jl⟩ := mem_children (cl_mem_children mem)
  simp only [Function.comp_apply]
  by_cases g : TRIO.le1 (M.take (x+u+1)) x j
  · rw [(map.high j (by omega) jl g).1]
    exact le_sh v ot le ((hv _ (len.trans hl)).1.1.ot_o _ jl)
  exact (map.low j (by omega) jl g).1.ge


#print axioms row_bound_map
#print axioms BranchStep.leaf_compare
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
