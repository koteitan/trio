import Inverse.VaultSocketCases
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.Socket.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(4,1,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(3,1,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(2,1,0),(3,1,0)],
  [(0,0,0),(1,1,1),(2,1,1),(2,1,0),(3,1,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(4,1,0),(5,1,0),(6,1,0)]
]

#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)
#guard sample.all Path.found

private def early (M : Mat) (n : Nat) :=
  let x := evaluate M
  let y := evaluate (expand M (n+2))
  !(lt y (fs x (natT n))) && lt y x

#guard sample.all (fun M => (List.range 3).all (early M))

end Ytosk.Inverse.Socket.Examples

