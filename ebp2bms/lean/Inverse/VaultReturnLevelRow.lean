import Inverse.VaultReturnLevelTrack

/-! # Recover a full comparison from a bound on the last child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {l : Nat} {A : List Nat} {U V : T}

theorem row_lower_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (i+m) < rk true n)
    (before : x < i) (il : i+u < M.length) (len : x+u < b) (bl : b < M.length)
    (pos : 0 < m)
    (prior : ∀ e ∈ kids (M.take (i+u)) (i+m), lev e ≤ (valuation (M.take (i+u))).v (i+m))
    (top : i+l ∈ CL M (i+m) → (valuation M).v (i+l) ≤ (valuation M).v (i+m))
    (old : CL (M.take (x+u)) (x+m) = A ++ [x+l])
    (left : CL (M.take b) (x+m) = A ++ [x+l])
    (map : BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (ot : isOT V = true) (ot' : isOT U = true) (le : V ≤ U)
    (eq : (valuation M).v (i+m) = (valuation (M.take b)).v (x+m))
    (last : i+l ∈ CL M (i+m) → (valuation (M.take b)).o (x+l) ≤ (valuation M).o (i+l)) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  by_contra! less
  have rev := less.le
  apply less.ne
  have mpos : i < i+m := by omega
  obtain ⟨lt,ll⟩ := mem_children (cl_mem_children
      (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [old]))
  rw [List.length_take] at ll
  have ml : i+m < M.length := by omega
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
    have lev' : lev ((valuation M).o (i+l)) ≤ (valuation M).v (i+m) := by
      rw [(output h hh (by omega) ((rank_at_child h mem).trans sm)).1,lev_psi]
      exact top mem
    rw [Divergence.kids,er,List.map_append,List.map_cons,stable] at row ⊢
    intro e he
    rcases List.mem_append.mp he with early|late
    · rw [root]
      apply prior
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


theorem LevelTail.closed_eq (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+m) < rk true n) (hr : rk true a < rk true n) (f : LevelFrame M x b a r u m)
    (tail : LevelTail M x b a u m l [] [])
    (sub : (valuation M).v (a+m) = (valuation (M.take b)).v (x+m))
    (eq' : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) :
    (valuation M).o (a+m) = (valuation (M.take b)).o (x+m) := by
  have := f.inside
  have := f.before
  have := f.len
  have := f.size
  have al := f.gap.size
  have xm := f.pos
  obtain ⟨A,eq,map,ed,ef⟩ := tail.old
  have sizes (i) (hi : i ∈ CL (M.take (x+u)) (x+m)) : x+m < i ∧ i < x+u := by
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children hi)
    rw [List.length_take] at le
    omega

  have sd := (extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left f.len.le,eq] : CL ((M.take b).take (x+u)) (x+m) = A ++ [x+l])).choose_spec.2.1
  rw [List.take_take,min_eq_left f.len.le] at sd
  have sf' := (extend H.std hv al.le map).choose_spec.2.1
  have first := f.first
  rw [Divergence.kids,Divergence.kids,map,ed,List.map_append,List.map_append,
    List.map_singleton,List.map_cons,sd,List.map_map] at first
  have va := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have vx := (hv _ f.size).1.1.ot_v _ (by rw [List.length_take];omega : x < (M.take b).length)
  have same := map_cancel (le:=first) (by
    intro j hj
    obtain ⟨lt,le⟩ := sizes j (by rw [eq];exact List.mem_append_left _ hj)
    have hl : j < (M.take (x+u)).length := by rw [List.length_take];omega
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 (M.take (x+u)) x j
    · rw [(f.link.high _ (by omega) hl g).1]
      exact le_sh vx va f.lt.le ((hv _ (by omega : x+u < M.length)).1.1.ot_o _ hl)
    exact (f.link.low _ (by omega) hl g).1.ge)

  have st := Sibling.take (i:=b) H.std
  rw [(output h hh (by omega) sm).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    x+m < (M.take b).length),sub,t2B,ef,ed,List.map_append,List.map_append,sf',sd,
    List.map_map,same,List.map_singleton,List.map_singleton,eq']




#print axioms row_lower_bound
#print axioms LevelTail.closed_eq
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
