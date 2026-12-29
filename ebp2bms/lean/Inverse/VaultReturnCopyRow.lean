import Inverse.VaultReturnCopySeal

/-! # A complete low row cannot decrease at the source of the final rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {l : Nat} {A : List Nat} {U V : T}

theorem source_row (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true (i+m))) (sm : rk true (i+m) < rk true n)
    (before : x < i) (il : i+u < M.length) (len : x+u < b) (bl : b < M.length)
    (child : i+m ∈ children M i) (high : entry M 1 (i+m) = entry M 1 i+1)
    (bot : entry M 2 (i+m) = 1) (low : entry M 1 (i+l) ≤ entry M 1 i)
    (old : CL (M.take (x+u)) (x+m) = A ++ [x+l])
    (left : CL (M.take b) (x+m) = A ++ [x+l])
    (map : BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (ot : isOT V = true) (ot' : isOT U = true) (le : V ≤ U)
    (eq : (valuation M).v (i+m) = (valuation (M.take b)).v (x+m))
    (rev : (valuation M).o (i+m) ≤ (valuation (M.take b)).o (x+m))
    (last : i+l ∈ CL M (i+m) → (valuation (M.take b)).o (x+l) ≤ (valuation M).o (i+l)) :
    (valuation M).o (i+m) = (valuation (M.take b)).o (x+m) := by
  have mpos := (mem_children child).1
  have ml := (mem_children child).2
  obtain ⟨lt,ll⟩ := mem_children (cl_mem_children
      (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [old]))
  rw [List.length_take] at ll
  have mid := map.cl (x+m) (by omega) (by rw [List.length_take];omega)
  rw [old,List.map_append,List.map_singleton,show x+m+(i-x) = i+m by omega,
    show x+l+(i-x) = i+l by omega] at mid
  obtain ⟨R,er,stable,root⟩ := extend H.std hv il.le mid
  have mem : i+l ∈ CL M (i+m) := by simp [er]
  have bound := last mem
  have old' := extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left len.le,old] : CL ((M.take b).take (x+u)) (x+m) = A ++ [x+l])
  have frozen := old'.choose_spec.2.1
  rw [List.take_take,min_eq_left len.le] at frozen
  have st := Sibling.take (i:=b) H.std
  have hg := (hv _ bl).1.1
  have sz : x+m < (M.take b).length := by rw [List.length_take];omega
  rw [(output h hh ml sm).1,o_cl_eq (consistent st.1 st.2) hg sz,← eq] at rev ⊢
  have row := earlier_row h hh ml sm
  have no : ¬ Outrun (kids M (i+m)) (kids (M.take b) (x+m)) := by
    apply no_outrun_below (v:=(valuation M).v (i+m)) row (cl_vals (consistent st.1 st.2) hg sz)
    · exact le_of_not_gt (fun lt => rev.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩)))
    have guard := le1_par1_up (le1_self (by omega : i < M.length))
        (par1_of_child (mem_children_iff.mp child).2 (by omega)) ml
    have sm' := (h.rank _ (mem_children (cl_mem_children mem)).2).1.trans (rank_at_child h mem)
    have sub := child_ceiling H h hh prev guard (cl_mem_children mem) sm' sm (by omega) low
    have lev' : lev ((valuation M).o (i+l)) ≤ (valuation M).v (i+m) := by
      rw [(output h hh (by omega) ((rank_at_child h mem).trans sm)).1,lev_psi]
      exact sub.trans (strict_guard h guard (by omega) ((h.rank _ ml).1.trans sm)).le
    rw [Divergence.kids,er,List.map_append,List.map_cons,stable] at row ⊢
    intro e he
    rcases List.mem_append.mp he with early|late
    · rw [root]
      apply prior_raised_row H hv ht il child (by omega) bot
      rw [Divergence.kids,mid,List.map_append]
      exact List.mem_append_left _ early
    rcases List.mem_cons.mp late with rfl|late
    · exact lev'
    exact (lev_le_of_le ((List.pairwise_cons.mp (List.pairwise_append.mp row.2).2.1).1 _ late)).trans lev'
  rw [Divergence.kids,Divergence.kids,er,left,List.map_append,List.map_append,List.map_cons,
     List.map_singleton,stable,frozen,List.map_map] at no
  have same := map_cancel (le:=no) (by
    intro j hj
    obtain ⟨lt',jl⟩ := mem_children (cl_mem_children
      (show j ∈ CL (M.take (x+u)) (x+m) by rw [old];exact List.mem_append_left _ hj))
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 (M.take (x+u)) x j
    · rw [(map.high _ (by omega) jl g).1]
      exact le_sh ot ot' le ((hv _ (by omega : x+u < M.length)).1.1.ot_o _ jl)
    exact (map.low _ (by omega) jl g).1.ge)
  rw [same] at no
  have e := bound.antisymm (head_le (Outrun.cancel no))
  have nil : R = [] := by
    cases R with
    | nil => rfl
    | cons a R =>
      rw [e] at no
      exact (Outrun.cancel no (.inl ⟨_,_,rfl⟩)).elim
  rw [t2B,er,left,nil,List.map_append,List.map_append,List.map_singleton,List.map_singleton,
    stable,frozen,List.map_map,same,e]


#print axioms source_row
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
