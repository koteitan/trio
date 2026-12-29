import Inverse.VaultReturnBranchIndex

/-! # Agreement of unchanged values on the two matched prefixes -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {N : Mat} {U : T}

theorem BranchExit.aligned (f : BranchExit N x i c) (hl : c+1 < N.length)
    (hs : standard N) (hv : Prior N) (hg : Good3 N (valuation N))
    (br : HighBranch N x b) (le : c+1 ≤ b) (hz : entry N 2 x = 0)
    (u : isOT U = true) (ge : (valuation N).v x ≤ U)
    (abs : Absorbs ((valuation N).v x) U) (lo : U < (valuation N).v i)
    (hn : CL N i ≠ []) (link : BranchMap (N.take (c+1)) M x d ((valuation N).v x) U)
    (path : Anc0 N i j) (nb : TNB N j) :
    ((valuation (N.take (c+1))).o j = (valuation N).o j →
      (valuation M).o (j+d) = (valuation N).o j) ∧
    ((valuation (N.take (c+1))).v j = (valuation N).v j →
      (valuation M).v (j+d) = (valuation N).v j) := by
  have ij := path.le
  have xi := (mem_children f.child).1
  have jc := f.bounded hl path
  have jl : j < (N.take (c+1)).length := by rw [List.length_take];omega
  by_cases g : TRIO.le1 (N.take (c+1)) x j
  · obtain ⟨o,v⟩ := link.high _ (by omega) jl g
    rw [o,v]
    rcases ge.eq_or_lt with eq|lt
    · subst U
      have high := guard_high hs hg ((take_guard hl.le (by omega : j < c+1)).mp g) (by omega)
      rw [same_sh u ((hv _ hl).1.1.ot_o _ jl)]
      refine ⟨id,fun e => ?_⟩
      rw [e,same_shf u (hg.ot_v _ (by omega)) high.le]
    obtain ⟨mid,top⟩ := br.high _ f.child (by omega)
    obtain ⟨k,A,ek⟩ := List.exists_cons_of_ne_nil hn
    have base := (extend hs hv hl.le (A:=[]) ((f.list_eq hl hs hv (.refl _)).trans ek)).choose_spec.2.2
    have fix := fixed_index hs hv hg hz f.child (by omega) top (by
      intro e
      have mem : k ∈ CL N i := by simp [ek]
      have cnt : Counted N i k := of_decide_eq_true (List.mem_filter.mp mem).2
      exact cnt.1 (bump_of_topped hs (cl_mem_children mem) e)) u lt abs lo
    rw [base] at fix
    have old : TNB (N.take (c+1)) j := by
      intro y h
      rw [par_take N 0 _ (by omega)] at h
      have := par_lt _ _ _ _ h
      rw [col_take N (by omega),bump_take N (by omega)]
      exact nb _ h
    obtain ⟨o',v'⟩ := f.still hl hs hv hg br le hz u lt fix path old g
    exact ⟨fun e => (o' e).trans e,fun e => (v' e).trans e⟩
  obtain ⟨o,v⟩ := link.low _ (by omega) jl g
  exact ⟨fun e => o.trans e,fun e => v.trans e⟩

theorem HeartMatch.rise_child (same : HeartMatch M x (x+d) r u) (hl : x+u ≤ b)
    (hj : x ≤ j) (hk : j < k) (ku : k < x+u)
    (pc : par (M.take b) 0 k = some j) (gt : entry (M.take b) 1 j < entry (M.take b) 1 k) :
    entry M 1 (j+d) < entry M 1 (k+d) := by
  rw [par_take M 0 _ (by omega)] at pc
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at gt
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  rw [show x+l+d = x+d+l by omega,show x+m+d = x+d+m by omega,
    same.middle (by omega : l < u),same.middle (by omega : m < u)]
  split
  · rename_i g
    have child := le1_par1_up g (par1_of_child pc gt) (anc0_lt_len (anc0_of_par _ _ _ _ pc) hk.ne)
    rw [if_pos child];omega
  split <;> omega


#print axioms BranchExit.aligned
#print axioms HeartMatch.rise_child
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
