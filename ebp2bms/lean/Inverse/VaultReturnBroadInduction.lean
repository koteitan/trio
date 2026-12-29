import Inverse.VaultReturnBroadProofs

/-! # Simultaneous induction on comparisons with low restarts -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| Transport.recheck [
    ``complete_of_segment_cases,
    ``StableSlot.frame,
    ``StableSlot.active,
    ``Chase.branchStep,
    ``Chase.transfer,
    ``LowSpan.traceable,
    ``LowCut.span]


#print axioms Broad.complete_of_segment_cases
#print axioms Broad.StableSlot.frame
#print axioms Broad.StableSlot.active
#print axioms Broad.Chase.branchStep
#print axioms Broad.Chase.transfer
#print axioms Broad.LowSpan.traceable
#print axioms Broad.LowCut.span
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
