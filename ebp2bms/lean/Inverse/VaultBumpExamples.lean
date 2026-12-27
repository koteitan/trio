import Inverse.VaultBumpsCases
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.Horizontal.Bumps.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(4,0,0),(5,1,1),(5,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(4,0,0),(5,1,1),(5,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(1,1,1),(2,1,1),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(4,0,0),(5,1,1),(5,1,1),(5,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(3,2,1),(3,2,0),(4,3,1),(4,3,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(4,0,0),(3,2,0),(4,3,1),(4,3,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(4,0,0),(5,1,1),(5,1,1),(5,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(1,1,0),(2,2,1),(3,2,1),(4,0,0)],
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(2,1,0),(3,2,1),(4,2,1),(5,0,0)]
]
#guard sample.all (fun M => found M || ThirdRow.Rising.found M)
#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)
end Ytosk.Inverse.Horizontal.Bumps.Examples

