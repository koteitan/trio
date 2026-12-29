import Inverse.VaultReturnHighFirst

/-! # Locate the term changed by a shift of the last shared child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T}

theorem fixed_output (hs : standard M) (hg : Good3 M (valuation M))
    (hc : c < M.length) (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (gt : V < (valuation M).v c) (fix : shf V U ((valuation M).v c) = (valuation M).v c)
    (all : ∀ j ∈ CL M c, sh V U ((valuation M).o j) = (valuation M).o j) :
    sh V U ((valuation M).o c) = (valuation M).o c := by
  have cons := consistent hs.1 hs.2
  have terms : ∀ e ∈ (CL M c).map (valuation M).o, isOT e = true :=
    List.forall_mem_map.mpr (fun j hj => hg.ot_o j (mem_children (cl_mem_children hj)).2)
  have eq := sh_spArg v u lt (hg.ot_v c hc) gt.le (b:=z) rfl (isOT_sumN _ terms) (.inl gt)
  have same : (CL M c).map (sh V U ∘ (valuation M).o) = (CL M c).map (valuation M).o :=
    List.map_congr_left all
  rw [sh_sumN v u lt terms,List.map_map,same,fix,sh_z] at eq
  rw [o_cl_eq cons hg hc,sh_psi_gt gt,fix,sh_z]
  exact congrArg (fun e => psi ((valuation M).v c) e z) eq.symm

theorem moved_child (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (high : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v c)
    (moved : sh ((valuation M).v i) U ((valuation M).o c) ≠ (valuation M).o c) :
    High M c ∨
    (shf ((valuation M).v i) U ((valuation M).v c) = (valuation M).v c ∧
    ∃ j ∈ CL M c, sh ((valuation M).v i) U ((valuation M).o j) ≠ (valuation M).o j) := by
  by_cases h : High M c
  · exact .inl h
  have cons := consistent hs.1 hs.2
  have vc := (mem_children hc).2
  have ot := hg.ot_v _ ((mem_children hc).1.trans vc)
  have good : Pieces (blocks M (valuation M) c) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons hg (mem_children h).2)
  have hp := par1_of_child (mem_children_iff.mp hc).2 high
  have fix : shf ((valuation M).v i) U ((valuation M).v c) = (valuation M).v c := by
    have eq := subscript cons vc (by omega) (by omega) hp ot good
    rw [eq] at lo ⊢
    rw [shf_add ot u lt ot good.ot le_rfl,shf_self,
      fixed_weight ot u lt good (low_blocks_of_not_high hs hg path end' hz hc high h)]
    exact abs _ (isOT_sumN _ (fun e he => (good.terms e he).1)) lo
  refine .inr ⟨fix,?_⟩
  by_contra! stable
  exact moved (fixed_output hs hg vc ot u lt (lt.trans lo) fix stable)


#print axioms moved_child
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
