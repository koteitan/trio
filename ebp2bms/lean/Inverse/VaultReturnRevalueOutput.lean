import Inverse.VaultReturnInnerMiddle

/-! # Comparison for a second evaluation on the same child lists -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {ρ : Valn}

/-- A valuation transported to the smaller prefix. Only the equations on the
subtree are needed, and the index at a reference to the root can change. -/
structure Revalue (N : Mat) (x : Nat) (ρ : Valn) : Prop where
  ot : ∀ j, x < j → j < N.length → isOT (ρ.o j) = true
  row : ∀ j, x < j → j < N.length → Row ((CL N j).map ρ.o)
  out : ∀ j, x < j → j < N.length →
    ρ.o j = psi (ρ.v j) (spArg (ρ.v j) z (sumN ((CL N j).map ρ.o))) z
  jump : ∀ j, x < j → j < N.length → ∀ k, x ≤ k → upg N j = some k → ρ.v j = ρ.v k
  plain : ∀ j, x < j → j < N.length → ∀ k, x < k → par N 1 j = some k →
    entry N 2 j = 0 → upg N j = none → ρ.v j = add (ρ.v k) one
  top : ∀ j, x < j → j < N.length → ∀ k, x < k → par N 1 j = some k →
    entry N 2 j ≠ 0 → ρ.v j = add (ρ.v k) (bumpW N ρ j)

def FitsO (M : Mat) (p : Nat) (ρ : Valn) (j : Nat) :=
  Interposed ((valuation (M.take p)).o j) (ρ.o j) ((valuation M).o j)

def FitsV (M : Mat) (p : Nat) (ρ : Valn) (j : Nat) :=
  Interposed ((valuation (M.take p)).v j) (ρ.v j) ((valuation M).v j)

theorem FitsV.fixed (f : FitsV M p ρ j)
    (e : (valuation M).v j = (valuation (M.take p)).v j) :
    ρ.v j = (valuation M).v j := f.upper.antisymm (e.trans_le f.le)

theorem FitsV.opened (hs : standard M) (hv : Prior M) (hp : p ≤ M.length)
    (f : FitsV M p ρ j) (ne : CL (M.take p) j ≠ []) :
    ρ.v j = (valuation M).v j ∧ (valuation M).v j = (valuation (M.take p)).v j := by
  obtain ⟨a,A,eq⟩ := List.exists_cons_of_ne_nil ne
  have e := (extend hs hv hp (A:=[]) eq).choose_spec.2.2
  exact ⟨f.fixed e,e⟩

theorem Revalue.output (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hp : p < M.length) (f : Revalue (M.take p) x ρ) (ij : x < j) (jl : j < (M.take p).length)
    (lo : (valuation (M.take p)).o j ≤ ρ.o j) (base : FitsV M p ρ j)
    (step : ∀ k ∈ CL (M.take p) j, FitsO M p ρ k ∧ FitsV M p ρ k) :
    FitsO M p ρ j := by
  have st := Sibling.take (i:=p) hs
  have hj := jl
  rw [List.length_take] at hj
  have len : j < M.length := by omega
  have cons := consistent hs.1 hs.2
  have good := (hv _ hp).1.1
  have old := consistent st.1 st.2
  apply interposed lo
  · exact (prior_le hs hv (by omega : j < p) (by omega : p ≤ M.length-1) (by omega)).trans
      ((Truncation.erase hs (by omega : M.length-1+1 = M.length) hg
        (hv _ (by omega)).1.1.ot_o).2 j (by omega)).1
  by_cases eq : ρ.v j = (valuation (M.take p)).v j
  case neg =>
    right
    rw [f.out j ij jl,o_cl_eq cons hg len]
    exact psi_lt_psi_z_iff.mpr (.inl (base.strict eq))
  by_cases all : ∀ k ∈ CL (M.take p) j, ρ.o k = (valuation (M.take p)).o k
  · left
    rw [f.out j ij jl,o_cl_eq old good jl,eq,List.map_congr_left all]
  push Not at all
  obtain ⟨k,hk,ne⟩ := all
  have lt := (step k hk).1.strict ne
  have move := (step k hk).1.le.trans_lt lt
  obtain ⟨A,B,e⟩ := List.append_of_mem hk
  cases B with
  | cons a B =>
    rw [← List.singleton_append (x:=k),← List.append_assoc] at e
    obtain ⟨_,_,fixed,_⟩ := extend hs hv hp.le e
    exact (move.ne (by simpa using congrArg List.getLast? fixed.symm)).elim
  | nil =>
    obtain ⟨R,row,fixed,root⟩ := extend hs hv hp.le e
    have before : A.map ρ.o = A.map (valuation M).o := by
      apply List.map_congr_left
      intro a ha
      have mem : a ∈ CL (M.take p) j := by rw [e];exact List.mem_append_left _ ha
      have bound := (step a mem).1
      obtain ⟨D,E,rfl⟩ := List.append_of_mem ha
      rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at fixed
      exact bound.upper.antisymm ((prefix_slot fixed (by simp)).2.trans_le bound.le)
    have kl := (mem_children (cl_mem_children hk)).2
    have kl' : k < M.length := by rw [List.length_take] at kl;omega
    right
    rw [f.out _ ij jl,o_cl_eq cons hg len,eq,← root]
    apply psi_lt_psi_z_iff.mpr
    refine .inr ⟨rfl,?_⟩
    apply Divergence.compare (cl_vals cons hg len) (f.row _ ij jl)
    have out := o_cl_eq cons hg kl'
    refine ⟨A.map (valuation M).o,R.map (valuation M).o,[ρ.o k],_,_,
      by rw [row,List.map_append,List.map_cons,out],
      by rw [e,List.map_append,List.map_singleton,before],?_⟩
    intro s t hm
    have ek := List.mem_singleton.mp hm
    refine ⟨ek.trans_lt (lt.trans_eq out),?_⟩
    intro hy _ less
    exfalso
    rw [f.out k (ij.trans (mem_children (cl_mem_children hk)).1) kl] at ek
    by_cases nil : CL (M.take p) k = []
    · rw [nil] at ek
      exact (z_le _).not_gt (hy.trans_eq (psi.inj ek).2.1)
    exact less.ne ((psi.inj ek).1.trans ((step k hk).2.opened hs hv hp.le nil).1)


#print axioms Revalue.output
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
