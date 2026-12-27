import Inverse.VaultThinBump

/-! # The limiting subscript at a middle column is fixed by the shift -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Middle
open Thin.Proved.Ytosk.V3Main.SeedPF
variable {K : List Nat}


theorem iteration {V S W : T}
    (hv : isOT V = true) (hs : isOT S = true) (hw : isOT W = true)
    (hlev : ¬ V < lev (omega S)) (hlt : V < add V W) (hle : W ≤ omega S) (k : Nat) :
    tqN V (add V (omega S)) (add V W) k < add V (omega (succ S)) := by
  have hstep := isOT_add hv (isOT_omega hs)
  have hpos : V < add V (omega S) := lt_of_lt_of_le hlt (add_le_add_left V hle)
  have ht := isOT_omega (isOT_succ hs)
  have ht' := isOT_add hv ht
  have hlt' := add_lt_add_left V (omega_lt_omega hs (isOT_succ hs) (lt_succ_self _))
  have hf : sh V (add V (omega S)) (omega (succ S)) = omega (succ S) := by
    apply sh_fix ht
    obtain ⟨s,b,h₁,h₂⟩ := omega_succ_form hs
    rw [h₁] at hlev
    rw [show succ S=app S one by rfl,h₂]
    exact hlev
  have he : shf V (add V (omega S)) (add V (omega (succ S))) = add V (omega (succ S)) := by
    rw [shf_add hv hstep hpos hv ht le_rfl,shf_self,hf,add_omega_absorb hlt']
  induction k with
  | zero => exact lt_of_le_of_lt (add_le_add_left V hle) hlt'
  | succ k ih =>
    obtain ⟨ho,hh,_⟩ := tqN_facts hv hstep hpos hlt (isOT_add hv hw) k
    have hu := shf_lt_shf hv hstep hpos.le ho ht' hh.le ih
    rw [he] at hu
    exact hu

#print axioms iteration
end Middle
end Ytosk.Inverse.ThirdRow
