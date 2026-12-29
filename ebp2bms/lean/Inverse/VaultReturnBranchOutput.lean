import Inverse.VaultReturnBranchBound

/-! # Output comparison by the last counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {N : Mat}
namespace BranchBound
variable (f : BranchBound N M x i c d)
include f

theorem output_le (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (path : Anc0 N i j) (nb : TNB N j) (hr : rk true (j+d) < rk true n)
    (sub : (valuation N).v j ≤ (valuation M).v (j+d))
    (step : ∀ k, Anc0 N i k → TNB N k → rk true (k+d) < rk true (j+d) →
      (valuation N).o k ≤ (valuation M).o (k+d)) :
    (valuation N).o j ≤ (valuation M).o (j+d) := by
  obtain ⟨_,jc,_,len⟩ := f.limits path
  have := f.room
  have jl : j < N.length := by omega
  have cons := consistent f.left.1 f.left.2
  obtain ⟨eo,terms⟩ := output h hh len hr
  have sorted : Row ((CL M (j+d)).map (valuation M).o) :=
    ⟨List.forall_mem_map.mpr terms,hh _ len hr⟩
  rw [o_cl_eq cons f.good jl,eo]
  rcases nil_or_snoc (CL N j) with e|⟨A,k,e⟩
  · rw [e]
    exact (le_psi_sub sub).trans (psi_le_psi_arg (z_le _))
  have root := f.fixed path nb (by simp [e])
  rw [root]
  apply psi_le_psi_arg
  apply ordered_le sorted (cl_vals cons f.good jl)
  obtain ⟨R,row,stable⟩ := f.previous path e
  have mem : k+d ∈ CL M (j+d) := by simp [row]
  have old : k ∈ CL N j := by simp [e]
  have ch := cl_mem_children old
  have deep := path.trans (anc0_of_child ch)
  have clear : TNB N k := by
    intro t hp
    rw [(mem_children_iff.mp ch).2] at hp
    cases hp
    exact (show Counted N j k from of_decide_eq_true (List.mem_filter.mp old).2).1
  have le := step k deep clear (rank_at_child h mem)
  rcases le.eq_or_lt with eq|lt
  · left
    exact ⟨R.map (valuation M).o,by
      rw [row,e,List.map_append,List.map_append,stable,List.map_singleton,List.map_cons,
        List.append_assoc,List.singleton_append,eq]⟩
  obtain ⟨b,out⟩ := o_psi_sub h.cons (mem_children (cl_mem_children mem)).2
  rw [sf_ot (h.sub _ (mem_children (cl_mem_children mem)).2
    ((h.rank _ (mem_children (cl_mem_children mem)).2).1.trans ((rank_at_child h mem).trans hr)))] at out
  right
  refine ⟨A.map (valuation N).o,R.map (valuation M).o,[(valuation N).o k],_,b,
    by rw [row,List.map_append,List.map_cons,stable,out],
    by rw [e,List.map_append,List.map_singleton],?_⟩
  intro s t hm
  have eq := List.mem_singleton.mp hm
  refine ⟨eq.trans_lt (lt.trans_eq out),?_⟩
  intro hy _ less
  exfalso
  rw [o_cl_eq cons f.good (mem_children ch).2] at eq
  by_cases nil : CL N k = []
  · rw [nil] at eq
    exact (z_le _).not_gt (hy.trans_eq (psi.inj eq).2.1)
  exact less.ne ((psi.inj eq).1.trans (f.fixed deep clear nil))

end BranchBound
#print axioms BranchBound.output_le
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
