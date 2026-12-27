import Inverse.GroveHigh

/-! # Adding one empty marker to a family of initial segments -/
namespace Ytosk.Inverse.Grove.Rise
open T Forest Levels Graft
open Normal (Frame feed omega_psi omega_ot)
open Stack (Tree Roots)
open Principal (standard)
open Mountain (Mass reset)
variable {P M N R A L : Mat} {a b x y g : T} {i j n d r s : Nat} {D E : trio.State}
variable {F : Nat → Nat → Mat}

open Normal (block)

def append (F : Nat → Nat → Mat) (r d : Nat) := F r d ++ [(d,r+1,1)]

def Copies (F : Nat → Nat → Mat) := ∀ P d r n,
  expand (P ++ block r d (append F (r+1) (d+1))) n = P ++ chain F d r n

def stage (F : Nat → Nat → Mat) (r d n : Nat) :=
  F (r+1) (d+1) ++ (chain F (d+1) (r+1) n ++ block (r+1+n) (d+1+n) [])

theorem between (h : Copies F) (r d n : Nat) (P : Mat) :
    Mountain.Between (P ++ block r d (append F (r+1) (d+1)))
      (P ++ block r d (stage F r d n)) n := by
  have he : block r d (stage F r d n) = chain F d r (n+1) ++ block (r+1+n) (d+1+n) [] := by
    rw [next,List.append_assoc];rfl
  refine ⟨block (r+1+n) (d+1+n) [],F (r+1+n+1) (d+1+n+1),?_,?_⟩
  · rw [he,h,List.append_assoc]
  rw [he,h,Family.chain_end _ _ _ (n+1),show r+(n+1) = r+1+n by omega,
    show d+(n+1) = d+1+n by omega,List.append_assoc,List.append_assoc];rfl

namespace Family
variable (h : Family g b F)
include h

theorem piece (r d n : Nat) :
    Body g (idx r) (d+1) (stage F r d n) (fs (app b Lift.W) (natT (r+n+2))) := by
  obtain ⟨_,hx⟩ := h.climb (r:=r+1) (d:=d+1) (.inl rfl)
    (Fan.to_node h.root r) (Strip.mono (by omega)) (h.read _ _) n .nil
  rw [fs_app _ (by decide),Mountain.fs_W,show r+n+2 = r+1+n+1 by omega]
  exact hx.body

theorem extend (hc : Copies F) (ho : isOT (value b) = true)
    (ht : ∀ r, Top r (append F (r+1)) (app b Lift.W)) :
    Family g (app b Lift.W) (append F) := by
  have hm : Mass (app b Lift.W) := by
    refine ⟨isOT_arg ho,h.mass.ge.trans (le_app_self _ _),?_⟩
    intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.mass.mem q hq
    rw [List.mem_singleton.mp hq];exact le_rfl
  refine ⟨hm,ho,?_⟩
  intro r d
  refine Run.extra (J:=fun n => r+n+2) (Q:=stage F r) ⟨ht _,?_,?_⟩ (h.piece r)
  · rw [cof_app _ (by decide)];rfl
  intro n
  refine ⟨by omega,.inr ⟨Ramp.mass_high hm r,?_⟩,fun d => ⟨n,le_rfl,between hc r d n⟩⟩
  rw [fs_app _ (by decide),Mountain.fs_W]
  refine ⟨fun he => h.mass.ne (app_eq_z he).1,?_⟩
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (Ramp.mass_high h.mass _).2 q hq
  rw [List.mem_singleton.mp hq,show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
  exact (le_psi_sub (Strip.mono.monotone (show r+2 ≤ r+n+2 by omega))).not_gt

end Family
#print axioms Family.extend
end Ytosk.Inverse.Grove.Rise

