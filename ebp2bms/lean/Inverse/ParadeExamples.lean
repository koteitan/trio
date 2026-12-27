import Inverse.ParadeCut

namespace Ytosk.Inverse.ParadeExamples
open T Mountain Parade

#guard Parade.segment.run? (writeTerm Parade.ceiling) == some [(0,0,0),(1,1,1),(2,0,0)]
#guard Parade.segment.run? (writeTerm (term 0)) == some [(0,0,0)]
#guard Parade.segment.run? (writeTerm (term 4)) ==
  some [(0,0,0),(1,1,1),(1,1,1),(1,1,1),(1,1,1)]
#guard Parade.segment.run? (writeTerm (psi z (ledge 2 1 2) z)) ==
  some [(0,0,0),(1,1,1),(1,1,1),(1,1,0),(2,2,1),(2,2,1),(2,2,0),(3,3,1),(3,3,1)]
#guard Parade.segment.run? (writeTerm (psi z (ledge 2 1 0) z)) ==
  some [(0,0,0),(1,1,1),(1,1,1),(1,1,0),(2,2,1),(2,2,1),(2,2,0)]
#guard Parade.segment.run? (writeTerm (psi z (psi wT two z) z)) == none

end Ytosk.Inverse.ParadeExamples
