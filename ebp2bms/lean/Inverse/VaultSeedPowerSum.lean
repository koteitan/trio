import Inverse.VaultSeedExponent

/-! # Both powers in a bump preserve the comparison -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {V G X Y B C D : T}

theorem pair_head (hb : Basis V G) (h : Tail V G z (psi s b X) (psi s b Y))
    (hx : X ≠ z) (hs : V < s)
    (ho : isOT (psi s b X) = true) (ho' : isOT (psi s b Y) = true)
    (hf : sh V (level V G) (psi s b X) = psi s b X) :
    PairOT V G (omega (psi s b X)) (omega (psi s b Y)) := by
  have he : sh V (level V G) (omega (psi s b X)) = omega (psi s b X) := by
    rw [sh_omega hb.root hb.ot hb.small ho,hf]
  refine ⟨isOT_omega ho,isOT_omega ho',he,?_⟩
  rw [omega_big' ho (aboveE hs),omega_big' ho' (aboveE hs)] at *
  rw [sh_psi_gt hs] at he
  refine ⟨s,s,_,_,rfl,rfl,hs,.inr ⟨rfl,(psi.inj he).1,z,z_le _,?_⟩⟩
  apply Tail.before _ (psi.inj he).2.1
  split
  · exact h.peel hx
  exact h

theorem PairOT.powerSum (h : PairOT V G X Y) (hb : Basis V G)
    (ho : isOT B = true) (hf : sh V (level V G) B = B) :
    PairOT V G (omega (add B X)) (omega (add B Y)) := by
  obtain ⟨ht,hl⟩ := h.plus hb ho hf
  have hx := isOT_add ho h.1
  have hy := isOT_add ho h.2.1
  have he : sh V (level V G) (add B X) = add B X := by
    rw [sh_add hb.root hb.ot hb.small ho h.1,hf,h.2.2.1]
  have hr := h.route
  obtain ⟨s,t,x,y,hx',hy',_⟩ := h.2.2.2
  subst X;subst Y
  obtain ⟨C,hc,hc'⟩ := hr.cut hb.root hb.expOT hb.limit ho hf
  rw [hc,hc'] at ht ⊢
  cases C with
  | z => exact h.pow hb
  | psi a b c =>
    rw [hc] at hx he
    rw [hc'] at hy hl
    apply pair_head hb ht _ hl hx hy he
    cases c <;> simp [app]

#print axioms PairOT.powerSum

end Indirect
end Ytosk.Inverse.ThirdRow

