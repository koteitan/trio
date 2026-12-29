import Inverse.VaultReturnMovedChild

/-! # A shifted grandchild that changes is at the middle level of its parent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T}

theorem moved_middle (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hc : c ∈ children M i) (top : entry M 2 c = 1)
    (hj : j ∈ CL M c) (moved : sh ((valuation M).v i) U ((valuation M).o j) ≠ (valuation M).o j) :
    entry M 1 j = entry M 1 c ∧ entry M 2 j = 0 := by
  have child := cl_mem_children hj
  have hl := (mem_children child).2
  have high : (valuation M).v i < (valuation M).v j := by
    by_contra h
    apply moved
    apply sh_fix (hg.ot_o _ hl)
    rw [o_cl_eq (consistent hs.1 hs.2) hg hl,lev_psi]
    exact h
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have le := X.loc.2.1 _ _ top child
  have zero : entry M 2 j = 0 := of_not_not fun hn => le.not_gt (row_two hs hj hn)
  refine ⟨le.antisymm (le_of_not_gt ?_),zero⟩
  intro lt
  have cons := consistent hs.1 hs.2
  by_cases z : entry M 1 j = 0
  · rw [(cons _ hl).2,vRhs,if_pos z] at high;exact T.not_lt_z _ high
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (show 0 < entry M 1 j by omega)
  have := (mem_children hc).1
  have := (mem_children child).1
  have := X.r1s _ _ (mem_children_iff.mp hc).2
  have := par1_entry_lt hp
  have ac := anc0_par (anc0_of_par M 1 m j hp) (par_lt _ _ _ _ hp).ne (mem_children_iff.mp child).2
  have ai := anc0_par ac (by intro e;subst m;omega) (mem_children_iff.mp hc).2
  exact t_above0B X J cons hg hr path end' hz (by omega) (by omega) z zero hp
    (lt_of_le_of_ne ai.le (by intro e;subst m;omega)) high

def ShiftCase (M : Mat) (i c : Nat) (U w : T) (P : List T) :=
  (P = [] ∧ c = i+1 ∧ High M c) ∨
  (lev w = (valuation M).v c ∧
    ∃ j ∈ CL M c, entry M 1 j = entry M 1 c ∧ entry M 2 j = 0 ∧
      sh ((valuation M).v i) U ((valuation M).o j) ≠ (valuation M).o j)

theorem shift_case (hs : standard M) (hg : Good3 M (valuation M))
    (path : Anc0 M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    {D : List Nat} {P : List T} {w : T} (he : CL M i = D ++ [c]) (len : D.length = P.length)
    (mid : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v c)
    (low : (valuation M).o c < w) (big : w ≤ sh ((valuation M).v i) U ((valuation M).o c)) :
    ShiftCase M i c U w P := by
  have mem : c ∈ CL M i := by simp [he]
  have hc := cl_mem_children mem
  have moved := (low.trans_le big).ne'
  rcases moved_child hs hg path end' hz hc mid top u lt abs lo moved with h|⟨fix,j,hj,neq⟩
  · have := high_alone hs h he mid top
    exact .inl ⟨List.length_eq_zero_iff.mp (by simp [this] at len;omega),high_first hs h mem mid top,h⟩
  obtain ⟨eq,bot⟩ := moved_middle hs hg path end' hz hc top hj neq
  refine .inr ⟨?_,j,hj,eq,bot,neq⟩
  have a := lev_le_of_le low.le
  have b := lev_le_of_le big
  rw [o_cl_eq (consistent hs.1 hs.2) hg (mem_children hc).2] at a b
  rw [sh_psi_gt (lt.trans lo),fix,lev_psi] at b
  exact b.antisymm a


#print axioms shift_case
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
