import Inverse.VaultThirdOrbit

/-! # Iteration when every earlier contribution has subscript at least omega -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace High
open Incline (shelf ceiling stage Large)
open Levels (idx node)
open Normal (small_node)

def input (b : T) : Nat → T
  | 0 => psi one b z
  | n+1 => psi one (shelf b (n+1)) z

theorem shift_nat (n : Nat) : shf z one (natT n) = natT (n+1) := by
  induction n with
  | zero => exact shf_self
  | succ n ih =>
    have he := shf_add_one isOT_z isOT_one (by decide : z < one) (isOT_natT n) (z_le _)
    rw [ih,Levels.nat_succ,Levels.nat_succ,idx,idx,sf_ot (isOT_natT (n+2)),sf_ot (isOT_natT (n+1))] at he
    exact he.symm

theorem updates (hs : sh z one b = b) (n : Nat) :
    shO z one (stage b n) = input b (n+1) := by
  have hp : z < idx n := z_lt_psi ..
  rw [input,stage,shelf,shO,sh_app,hs,Levels.node,sh_psi_gt hp,hs,shf_self,sh_z]
  change psi one (app b (psi (shf z one (natT (n+1))) b z)) z = _
  rw [shift_nat];rfl

theorem below (b : T) (n : Nat) : input b n < Lift.W := by
  cases n with
  | zero => exact small_node 0 b
  | succ n => exact small_node 0 _

theorem form (b : T) (n : Nat) : head (input b n) = input b n ∧ input b n ≠ z := by
  cases n <;> exact ⟨rfl,by simp [input]⟩

variable (hb : Large b)
include hb

theorem input_ot (n : Nat) : isOT (input b n) = true := by
  cases n with
  | zero => exact hb.node 1
  | succ n => exact hb.shelf_ot 1 _

theorem fold (n : Nat) : sf (psi z (app b (input b n)) z) = stage b n := by
  cases n with
  | zero => exact sf_ot (hb.shelf_ot 0 0)
  | succ n =>
    have he := hb.erase (by omega : 0 < n+1)
    have ho : isOT (app b (input b (n+1))) = true :=
      isOT_app_of hb.mass.ot (input_ot hb _) (fun q hq => by
        rw [(form _ _).1];exact (below b _).le.trans (hb.mass.mem _ hq))
    rw [← add_eq_app ho];exact he

theorem apply_raw (hx : isOT x = true) (hm : ∀ q ∈ summands x, Lift.W ≤ q)
    (he : spArg z z x = b) (n : Nat) :
    sf (psi z (sf (add x (input b n))) z) = stage b n := by
  have ho : isOT (app x (input b n)) = true :=
    isOT_app_of hx (input_ot hb _) (fun q hq => by
      rw [(form _ _).1];exact (below b _).le.trans (hm _ hq))
  have hu : isOT (app b (input b n)) = true :=
    isOT_app_of hb.mass.ot (input_ot hb _) (fun q hq => by
      rw [(form _ _).1];exact (below b _).le.trans (hb.mass.mem _ hq))
  have hh : spArg z z b = b := by
    have hf := sp_fold b z hb.outer
    rw [sp_eq_spArg] at hf
    exact (psi.inj hf).2.1
  rw [add_eq_app ho,sf_ot ho,← fold hb n,sf_psi_spArg isOT_z ho,
    sf_psi_spArg isOT_z hu,spArg_app,he,spArg_app z z b,hh]

#print axioms updates
#print axioms apply_raw
end High
end Ytosk.Inverse.ThirdRow
