import Inverse.VaultReturnRevalueBound

/-! # Internal middle parents and absent upgrades are preserved by a layer -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Layer
variable (f : Layer M x y u)
include f

theorem parent_iff (hs : standard M) (jl : j < u) :
    par M 1 (x+j) = some (x+k) ↔ par M 1 (y+j) = some (y+k) := by
  have := f.size
  have := f.before
  have X := (sInvXJ_std hs.1 hs.2).1
  constructor
  · intro hp
    have := par_lt _ _ _ _ hp
    have gd := le1_par1_up (le1_self (by omega)) hp (by omega)
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have := f.along _ _ jl gd
    exact par_of_window hs (by omega) ((f.guard jl (by omega : k ≤ j)).mp gd) (by omega)
  intro hp
  have := par_lt _ _ _ _ hp
  have gd := (f.guard jl (by omega : k ≤ j)).mpr (le1_par1_up (le1_self (by omega)) hp (by omega))
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have := f.along _ _ jl gd
  exact par_of_window hs (by omega) gd (by omega)

theorem pull_jump (hs : standard M) (hp : par M 1 (x+j) = some (x+m))
    (hu : upg (M.take (y+u)) (y+j) = some k) :
    ∃ s, upg (M.take (x+u)) (x+j) = some s := by
  have := f.size
  have := f.before
  have l := upg_succ_lt hu
  have kl := upg_lt (by omega) hu
  rw [List.length_take] at l kl
  have jl : j < u := by omega
  have ml := par_lt _ _ _ _ hp
  have full := (upg_of_take hu).2
  obtain ⟨c,pj,pk,col',cases⟩ := upg_spec full
  rw [(f.parent_iff hs jl).mp hp] at pj
  cases pj
  have mk := par_lt _ _ _ _ pk
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ k)
  have hl : s < u := by omega
  have sub := (f.parent_iff hs hl).mpr pk
  have X := (sInvXJ_std hs.1 hs.2).1
  have shape : col M (x+s) = (entry M 0 (x+m)+1,entry M 1 (x+j),entry M 2 (x+m)+1) := by
    have := f.depth s hl
    have := f.depth m (by omega)
    have := e0_of_col col'
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have := T0H10Core.par1_row_eq_succ X.r1s sub
    have := e2_of_col col'
    have := f.bot m (by omega)
    have := f.bot s hl
    rw [col_eq_entries]
    simp only [Prod.mk.injEq];exact ⟨by omega,by omega,by omega⟩
  have zero : entry M 2 (x+j) = 0 := by
    have := X.z2 (y+j)
    have := (upg_e12 full).2
    have := f.bot j jl
    omega
  have := par1_entry_lt hp
  refine ⟨x+s,?_⟩
  rw [upg_take M (by omega)]
  rcases cases with eq|⟨anc,lt⟩
  · have e : x+j+1 = x+s := by omega
    unfold upg
    rw [if_neg (by omega),hp,e]
    exact if_pos ⟨sub,shape⟩
  have dep := upg_climb_e0 full (by omega)
  have next := f.depth (j+1) (by omega)
  rw [← Nat.add_assoc,← Nat.add_assoc] at next
  have := f.depth s hl
  have := e0_of_col shape
  exact upg_of_anc_target (by omega) (by omega) zero hp sub shape
    ((f.anc jl (by omega : s ≤ j)).mpr anc) (by omega) (by omega)

end Layer


#print axioms Layer.parent_iff
#print axioms Layer.pull_jump
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
