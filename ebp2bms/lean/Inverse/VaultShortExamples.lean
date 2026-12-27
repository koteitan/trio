import Inverse.VaultShortTest
import Inverse.VaultRiseCut

namespace Ytosk.Inverse.Horizontal.Short.Examples
open T

private def sample : List Mat := [
  [(0,0,0),(1,1,1),(2,1,0),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(2,1,0),(2,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(2,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(4,0,0)],
  [(0,0,0),(1,1,1),(2,1,1),(2,1,0),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(2,1,0),(3,0,0)],
  [(0,0,0),(1,1,1),(2,1,0),(3,1,0),(3,1,0),(2,1,0),(3,0,0)]
]
#guard sample.all found
#guard sample.all (fun M => Locate.accepts M && Search.lex Vault.Replay.Rise.roof.1 M)

private def early (M : Mat) (n : Nat) :=
  let x := evaluate M
  let y := evaluate (expand M (n+2))
  let p := M.length-1
  let r := (par M 0 p).getD 0
  let k := index M r (p-r) (n+2)
  !(lt y (fs x (natT (k-1)))) && lt y (fs x (natT k))

#guard sample.all (fun M => (List.range 2).all (early M))

end Ytosk.Inverse.Horizontal.Short.Examples

