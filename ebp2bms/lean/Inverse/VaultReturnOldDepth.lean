import Inverse.VaultReturnOldBump

/-! # The cut cannot split the first bump or a high triple -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P : List T} {E : T}

theorem OldSlot.depth (hs : standard M) (hv : Prior M) (br : HighBranch M x (b-1))
    (gap : HeartGap M x a (r+1) u) (bl : b < M.length)
    (v : FinalReplay M x y b i a r u P) (f : OldSlot M x b i k a u m E)
    (ne : (valuation (M.take (a+u))).v (a+m) ≠ (valuation M).v (a+m)) :
    m+1 < u ∧ (Triple M (a+m) → m+2 < u) := by
  have := v.len
  have := f.inside
  have := gap.size
  have ch := cl_mem_children f.second
  obtain ⟨hm,hz⟩ := v.target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ f.left_child (by omega)
  have hp := par1_of_child (mem_children_iff.mp f.left_child).2 (by omega)
  have guard := le1_par1_up (le1_self (by omega)) hp (mem_children f.left_child).2
  have X := (sInvXJ_std hs.1 hs.2).1
  have deeper : m+1 < u := by
    by_contra! le
    obtain rfl : u = m+1 := by omega
    obtain ⟨child,shape⟩ := bump_of_index_change hs hv ch (by omega) hz (by omega) gap.size ne
    have bot : entry M 2 (a+m+1) = 1 := e2_of_col shape
    have := (gap.next_drop hs (by omega) guard lz child (bump_e1 shape)).2
    have := X.z2 (x+m+1)
    omega
  refine ⟨deeper,fun triple => ?_⟩
  by_contra! le
  obtain rfl : u = m+2 := by omega
  have child := triple.bumpChild
  have eq := triple.shape
  have pr := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have gd := le1_par1_up (le1_self (by omega)) (t_bump_par1 child eq pr) (mem_children child).2
  have high := (gap.same.guarded deeper (by omega) (by omega)).mpr gd
  have dep := gap.same.depth f.inside
  have d' := gap.same.depth deeper
  have mid := gap.same.middle f.inside
  have m' := gap.same.middle deeper
  rw [if_pos high] at m'
  rw [if_pos guard] at mid
  have bot := e2_of_col (gap.same _ deeper)
  change entry M 2 (a+m+1) = entry M 2 (x+m+1) at bot
  have one : entry M 2 (a+m+1) = 1 := e2_of_col eq
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := bump_e1 eq
  simp only [← Nat.add_assoc] at d' m'
  have left : x+m+1 ∈ children M (x+m) := mem_children_iff.mpr ⟨by omega,par0_next (by omega)⟩
  have shape : col M (x+m+1) = bump M (x+m) := by
    rw [col_eq_entries,bump]
    simp only [Prod.mk.injEq];omega
  obtain ⟨grand,lt⟩ := HeartGap.next_drop (m:=m+1) hs gap (by omega) high (bot.symm.trans one)
    triple.grand (triple.mid.trans (bump_e1 eq).symm)
  have := grand_zero hs left shape grand
  omega


#print axioms OldSlot.depth
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
