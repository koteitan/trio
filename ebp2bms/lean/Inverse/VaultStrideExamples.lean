import Inverse.VaultStrideCases
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.ThirdRow.Stride.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(2,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(1,1,0),(2,2,1),(3,2,1)],
  [(0,0,0),(1,1,1),(2,1,1),(2,0,0),(1,1,1),(2,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(2,1,0),(3,2,1),(4,2,1)],
  [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(2,1,0),(3,2,1),(4,2,1)],
  [(0,0,0),(1,1,1),(2,1,1),(2,1,1),(2,0,0),(1,1,1),(2,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(2,1,0),(3,2,1),(4,2,1),(4,2,1)],
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(1,1,1),(2,1,1),(2,1,1),(2,1,1),(2,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(2,1,0),(3,2,1),(4,2,1),(4,2,1),(4,2,1)]
]
#guard sample.all found
#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)
private def shifted : Mat := [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(2,1,0),(3,2,1),(4,2,1)]
#guard evaluate (expand shifted 2) = fs (evaluate shifted) (natT 3)
#guard evaluate (expand shifted 2) ≠ fs (evaluate shifted) (natT 2)

end Ytosk.Inverse.ThirdRow.Stride.Examples

