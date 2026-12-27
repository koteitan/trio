import Inverse.VaultDelay
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.Horizontal.Delay.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(2,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(2,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(3,0,0)]
]
#guard sample.all found
#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)

private def early (M : Mat) (n : Nat) :=
  decide (evaluate (expand M (n+2)) = fs (evaluate M) (natT (n+1)))

#guard sample.all (fun M => (List.range 2).all (early M))
end Ytosk.Inverse.Horizontal.Delay.Examples

