import Inverse.VaultRisingCases
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.ThirdRow.Rising.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,0),(3,0,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,1),(3,2,1)],
  [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(2,0,0),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,0,0),(4,1,1),(4,1,1)],
  [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(2,1,1),(1,1,1)],
  [(0,0,0),(1,1,1),(2,1,0),(3,0,0),(4,1,1),(4,1,1),(4,1,1)]
]
#guard sample.all found
#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)
private def matrices : List Mat := [
  [(0,0,0),(1,1,1),(2,1,1),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,2,0),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0)],
  [(0,0,0),(1,1,1),(2,1,1),(1,1,1),(2,1,1)]]
#guard matrices.all Locate.accepts
#guard matrices.all (fun M => [1,2].all (fun n =>
  decide (evaluate (expand M (n+3)) = Recurrence.sequence M n)))
end Ytosk.Inverse.ThirdRow.Rising.Examples

