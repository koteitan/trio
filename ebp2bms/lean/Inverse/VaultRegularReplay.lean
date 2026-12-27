import Inverse.VaultRegularWeaken

/-! # Local versions of row-zero estimates -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftTermElabM <| specialize [
  ``LB.t0_og_forms, ``LB.t0_og_lb, ``LB.t0_base_B, ``LB.t0_base_P,
  ``LB.t0_strict_B, ``LB.t0_strict_P, ``LB.horizontal_bounds,
  ``Horizontal.Local.counted_lt, ``Horizontal.Local.last_le, ``Horizontal.Local.upper,
  ``Horizontal.Local.calls]

#print axioms Localized.Ytosk.Inverse.Horizontal.Local.upper
#print axioms Localized.Ytosk.Inverse.Horizontal.Local.calls

end Ytosk.Inverse.Regularity

