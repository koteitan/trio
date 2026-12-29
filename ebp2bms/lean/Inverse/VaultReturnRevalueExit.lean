import Inverse.VaultReturnInnerValuation

/-! # A comparison failure must pass through the last reference to the root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {ρ : Valn}

theorem LocalNode.exit_of_change (f : Revalue M i ρ) (hs : standard M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (node : LocalNode M i d c) (par : Ytosk.par M 1 c = some i)
    (fix : ρ.v d = (valuation M).v d)
    (changed : ρ.v c ≠ (valuation M).v c) :
    BranchExit M i d c := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have := (mem_children hd).2
  obtain ⟨mid,top⟩ := br.high _ hd (by omega)
  have zero : entry M 2 c = 0 := by
    by_contra h
    have pc := p1r_child X J ((anc0_of_child hd).trans node.inside)
      ((mem_children hd).1.trans_le node.inside.le) par h node.clear
    have eq : d = c := by
      by_contra ne
      exact (mem_children hd).1.not_ge (anc0_par node.inside ne pc).le
    exact changed (eq ▸ fix)
  have id := (mem_children hd).1
  have hl := node.size
  have dc := node.inside
  refine ⟨hd,dc,par,zero,hl,?_⟩
  by_cases last : c+1 = M.length
  · exact .inl last
  right
  have ne : d ≠ c := by rintro rfl;omega
  have same := (par1_facts par).2.2.2 d (anc0_of_child hd) dc id.ne' ne
  have := par1_entry_lt par
  have := dc.le
  have form : col M d = (entry M 0 i+1,entry M 1 c,entry M 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hd).2,top,hz,show entry M 1 d = entry M 1 c by omega]
  by_cases deep : entry M 0 i+1 < entry M 0 (c+1)
  · have jump := upg_of_anc_target (by omega : c+1 < M.length) (by omega) zero par
      (par1_of_child (mem_children_iff.mp hd).2 (by omega)) form dc ne deep
    have eq := v_upg_eq (consistent hs.1 hs.2) hl (by omega) zero jump (vOpt_ot hg hl)
      (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
    exact (changed (by rw [f.jump _ (id.trans_le dc.le) hl _ id.le jump,eq,fix])).elim
  obtain ⟨k,hk,path⟩ := child_toward (anc_between br.path (c+1) (by omega) (by omega))
    (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = c+1 := by
    by_contra e
    have := anc0_e0_lt path e
    omega
  obtain ⟨high,last'⟩ := br.high _ hk (by omega)
  have hc := par1_of_child (mem_children_iff.mp hk).2 (by omega)
  have eq : col M (c+1) = (entry M 0 i+1,entry M 1 c,entry M 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hk).2,last',hz,
      show entry M 1 (c+1) = entry M 1 c by omega]
  refine ⟨hk,?_⟩
  unfold upg
  rw [if_neg (by omega),par]
  exact if_pos ⟨hc,eq⟩







theorem Revalue.control (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hp : p < M.length) (f : Revalue (M.take p) x ρ) (hd : d ∈ children (M.take p) x)
    (br : HighBranch (M.take p) x (p-1)) (hz : entry (M.take p) 2 x = 0)
    (fix : ρ.v d = (valuation (M.take p)).v d)
    (lower : ∀ j, Anc0 (M.take p) d j → j < (M.take p).length → TNB (M.take p) j →
      (valuation (M.take p)).o j ≤ ρ.o j ∧ (valuation (M.take p)).v j ≤ ρ.v j)
    (low : ∀ j, Anc0 (M.take p) d j → j < (M.take p).length → TNB (M.take p) j →
      ¬ TRIO.le1 (M.take p) x j → FitsV M p ρ j)
    (exit : ∀ j, BranchExit (M.take p) x d j → ρ.v j ≠ (valuation (M.take p)).v j →
      ρ.v j < (valuation M).v j)
    (path : Anc0 (M.take p) d c) (hl : c < (M.take p).length) (nb : TNB (M.take p) c) :
    FitsO M p ρ c ∧ FitsV M p ρ c := by
  apply f.bound hs hv hg hp hd lower low _ path hl nb
  intro j node par
  have jl := node.size
  rw [List.length_take] at jl
  apply interposed (lower _ node.inside node.size node.clear).2
    ((prior_v_le hs hv (by omega : j < p) (by omega : p ≤ M.length-1) (by omega)).trans
      ((Truncation.erase hs (by omega : M.length-1+1 = M.length) hg
        (hv _ (by omega)).1.1.ot_o).2 j (by omega)).2)
  by_cases eq : ρ.v j = (valuation (M.take p)).v j
  · exact .inl eq
  exact .inr (exit j (node.exit_of_change f (Sibling.take hs) (hv _ hp).1.1 br
    (by rw [List.length_take];omega) hz hd par fix eq) eq)


#print axioms Revalue.control
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
