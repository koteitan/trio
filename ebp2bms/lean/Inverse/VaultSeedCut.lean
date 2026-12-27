import Inverse.VaultSeedHigh

/-! # Adding a fixed term on the left makes identical cuts in both sums -/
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

variable {V G X Y B C : T}

theorem Route.cut (hr : Route V G (psi s x z) (psi t y z))
    (hv : isOT V = true) (hg : isOT G = true) (hl : ¬ V < lev (omega G))
    (hb : isOT B = true) (hf : sh V (level V G) B = B) :
    ∃ C, add B (psi s x z) = app C (psi s x z) ∧ add B (psi t y z) = app C (psi t y z) := by
  induction B with
  | z => exact ⟨z,rfl,rfl⟩
  | psi a b c _ _ ih =>
    have he : sh V (level V G) (psi a b z) = psi a b z := by
      by_cases h : V < a
      · rw [sh_psi_gt h] at hf
        rw [sh_psi_gt h,(psi.inj hf).1,(psi.inj hf).2.1,sh_z]
      rw [sh_psi_le h,sh_z]
    have hiff : lt (psi a b z) (psi s x z) = true ↔ lt (psi a b z) (psi t y z) = true :=
      ⟨fun h => lt_of_not_ge (fun h' => hr.no_fixed hv hg (isOT_head hb) he h' h),
       fun h => lt_trans h (hr.bounds hv hg hl 0).2⟩
    rw [add,add]
    simp only [hiff]
    split
    · exact ⟨z,rfl,rfl⟩
    obtain ⟨D,hd,hd'⟩ := ih (isOT_rest hb) (unfurl (B:=psi a b z) (X:=c) hf)
    exact ⟨psi a b D,by rw [hd];rfl,by rw [hd'];rfl⟩

#print axioms Route.cut
end Indirect
end Ytosk.Inverse.ThirdRow

