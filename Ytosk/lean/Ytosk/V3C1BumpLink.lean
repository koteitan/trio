import Ytosk.V3C1Chain

namespace Ytosk.ACpF
open T Classical

/-- A component of the last child of the last bump child reaches the parent value. -/
theorem bump_link_comps {N : Mat} {τ : Valn} (hC : Cons N τ) (hG : Good3 N τ)
    {a b c : Nat} (ha1 : entry N 1 a ≠ 0) (ha2 : entry N 2 a ≠ 0)
    (hb : b ∈ children N a) (hbb : col N b = bump N a) (hbl : ∀ d ∈ children N a, d ≤ b)
    (hc : c ∈ children N b) (hcl : ∀ d ∈ children N b, d ≤ c)
    {u g : T} (hu : ¬ τ.v a < u) (hg : g ∈ comps u (τ.o c)) : g ∈ comps u (τ.o a) := by
  have haN : a < N.length := by
    have := (mem_children hb).1
    have := (mem_children hb).2
    omega
  have hcN : c < N.length := (mem_children hc).2
  obtain ⟨preB, hpreB⟩ := c1_last_list (children_sorted N a) hb hbl
  obtain ⟨preC, hpreC⟩ := c1_last_list (children_sorted N b) hc hcl
  let G0 := sumN ((children N b).map τ.o)
  let Y := sumN (one :: (children N a).map (bumpTerm N τ a))
  have hGo : isOT G0 = true := isOT_sumN _ (by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o d (mem_children hd).2)
  have hYlist : ∀ t ∈ one :: (children N a).map (bumpTerm N τ a), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG a d
  have hYo : isOT Y = true := isOT_sumN _ hYlist
  have hGcomp : g ∈ comps u (omega G0) := by
    dsimp [G0]
    rw [hpreC, List.map_append]
    simp only [List.map_cons, List.map_nil]
    apply c1_comps_snoc_omega
    · intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      have hdN : d ∈ children N b := by rw [hpreC]; simp [hd]
      exact hG.ot_o d (mem_children hdN).2
    · exact single_o hC hG hcN
    · exact hg
  have hbt : bumpTerm N τ a b = omega G0 := by
    unfold bumpTerm
    rw [if_pos hbb]
  have hYsplit : one :: (children N a).map (bumpTerm N τ a) =
      (one :: preB.map (bumpTerm N τ a)) ++ [omega G0] := by
    rw [hpreB, List.map_append]
    simp only [List.map_cons, List.map_nil, hbt]
    rfl
  have hYcomp : g ∈ comps u (omega Y) := by
    dsimp [Y]
    rw [hYsplit]
    apply c1_comps_snoc_omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact isOT_one
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
        exact isOT_bumpTerm hG a d
    · exact ⟨isOT_omega hGo, omega_single _⟩
    · exact hGcomp
  have hP : isOT (vOpt τ (par N 1 a)) = true := by
    cases hp : par N 1 a with
    | none => rfl
    | some p => exact hG.ot_v p (Nat.lt_trans (par_lt N 1 a p hp) haN)
  have hva : τ.v a = add (vOpt τ (par N 1 a)) (omega Y) := by
    rw [(hC a haN).2]
    unfold vRhs
    rw [if_neg ha1, if_neg ha2]
    exact sf_ot (isOT_add hP (isOT_omega hYo))
  have hgv : g ∈ comps u (τ.v a) := by
    rw [hva]
    exact c1_comps_add_right u hYcomp _
  rw [o_cl_eq hC hG haN]
  exact comps_psi_mem_of hu (Or.inr (Or.inr (Or.inl hgv)))

end Ytosk.ACpF

#print axioms Ytosk.ACpF.bump_link_comps
