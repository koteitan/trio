import Inverse.VaultSeedSinglePair

/-! # Exponentiation with and without a common leading summand -/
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

theorem Tail.before (h : Tail V G D X Y)
    (hf : sh V (level V G) (app B X) = app B X) : Tail V G D (app B X) (app B Y) := by
  obtain ⟨hr,C,t,u,x,y,rfl,rfl,hh⟩ := h
  exact ⟨prepend hr hf,app B C,t,u,x,y,(app_assoc _ _ _).symm,(app_assoc _ _ _).symm,hh⟩

theorem Tail.peel (h : Tail V G D (psi s b X) (psi s b Y))
    (hx : X ≠ z) : Tail V G D X Y := by
  obtain ⟨hr,C,t,u,x,y,hc,hc',hh⟩ := h
  cases C with
  | z => exact (hx (psi.inj hc).2.2).elim
  | psi a w c =>
    have hx' := (psi.inj hc).2.2
    have hy' := (psi.inj hc').2.2
    refine ⟨?_,c,t,u,x,y,hx',hy',hh⟩
    cases hr with
    | sum _ hr => exact hr
    | _ => contradiction

theorem aboveE (ha : V < a) : ¬ psi a b c < E0 :=
  fun h => ha.not_ge ((lev_le_of_le h.le).trans (z_le V))

theorem PairOT.pow (h : PairOT V G X Y) (hb : Basis V G) :
    PairOT V G (omega X) (omega Y) := by
  have hfix : sh V (level V G) (omega X) = omega X := by
    rw [sh_omega hb.root hb.ot hb.small h.1,h.2.2.1]
  have h₀ := h
  have hr := h.route
  obtain ⟨ho,ho',_,s,t,x,y,rfl,rfl,ht,hh⟩ := h
  rcases hh with ⟨rfl,rfl,hr⟩|⟨rfl,hf,D,hle,ha⟩
  · have hs : V < s := ht.trans_le (lev_le_of_le (hr.bounds hb.root hb.expOT hb.limit 0).2.le)
    rwa [omega_psi_zz ((z_le _).trans_lt hs).ne' ho,omega_psi_zz ((z_le _).trans_lt ht).ne' ho']
  refine ⟨isOT_omega ho,isOT_omega ho',hfix,s,s,H s x,H s y,?_,?_,ht,.inr ⟨rfl,hf,D,hle,?_⟩⟩
  · rw [H_eq ho,Ytosk.omega_big ho (aboveE ht)]
  · rw [H_eq ho',Ytosk.omega_big ho' (aboveE ht)]
  rcases ha.frames hle ht hf ho ho' with ⟨hx,hy⟩|⟨C,hx,hy⟩
  · rwa [hx,hy]
  rw [Ytosk.omega_big ho (aboveE ht),← H_eq ho,sh_psi_gt ht,hx] at hfix
  rw [hx,hy]
  exact ha.enclose ht hf (psi.inj hfix).2.1

#print axioms PairOT.pow

end Indirect
end Ytosk.Inverse.ThirdRow

