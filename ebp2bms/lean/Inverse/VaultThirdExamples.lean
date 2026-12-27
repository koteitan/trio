import Inverse.VaultThirdExact
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.ThirdRow.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,0),(3,0,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(2,0,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(2,1,0),(1,1,1)]
]
#guard (sample.take 5).all High.found
#guard (sample.drop 5).all Moving.found
#guard (sample.take 5).all fun M => (List.range 3).all fun n =>
  decide (evaluate (expand M (n+2)) = Incline.stage (High.arg M (M.length-1)) n)
#guard (sample.drop 5).all fun M => (List.range 3).all fun n =>
  decide (evaluate (expand M (n+2)) = fs (evaluate M) (natT (n+2)))
#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)
end Ytosk.Inverse.ThirdRow.Examples

