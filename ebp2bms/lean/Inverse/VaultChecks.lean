import Inverse.VaultJointTest
import Inverse.VaultRiseCut

/-! # Regression tests above the contiguous cut, for both kinds of boundary -/
namespace Ytosk.Inverse.Incline.Projection.Checks
open T

private def p : Mat := [(0,0,0),(1,1,1),(2,1,1)]
private def off : Mat := p ++ [(2,0,0),(1,1,1)]
private def on : Mat := p ++ [(2,1,0),(1,1,1)]
private def diag : Mat := [(2,1,0)]
private def tree : Mat := [(2,0,0),(3,1,0)]
private def pair : Mat := [(2,0,0),(2,0,0)]

#guard [off,on].all (fun P => [diag,tree,pair].all (fun R =>
  Locate.accepts (P ++ R) && Search.lex Vault.Replay.Rise.roof.1 (P ++ R)))
#guard Free.found (off ++ tree) && Free.found (off ++ pair)
#guard Free.Cap.found (off ++ diag)
#guard Joint.found (on ++ tree) && Joint.found (on ++ pair)
#guard Joint.found (on ++ diag) && Joint.found (on ++ [(2,1,1)] ++ diag)
#guard !(Free.Cap.found (on ++ diag)) && !(Joint.found (off ++ diag))

private def checkIndex (n : Nat) : Bool :=
  let M := off ++ diag
  let N := on ++ diag
  let y := evaluate (expand N (n+2))
  decide (evaluate (expand M (n+1)) = fs (evaluate M) (natT n)) &&
    lt (fs (evaluate N) (natT n)) y && lt y (fs (evaluate N) (natT (n+1)))

#guard (List.range 4).all checkIndex

end Ytosk.Inverse.Incline.Projection.Checks
