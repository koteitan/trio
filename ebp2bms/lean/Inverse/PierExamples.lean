import Inverse.PierGaps

namespace Ytosk.Inverse.PierExamples
open T Mountain

#guard Beacon.segment.run? (writeTerm (Beacon.tower 3)) ==
  some [(0,0,0),(1,1,1),(2,0,0),(3,1,1),(4,0,0),(5,1,1)]
#guard Beacon.segment.run? (writeTerm Beacon.ceiling) ==
  some [(0,0,0),(1,1,1),(2,1,0)]
#guard Beacon.segment.run? (writeTerm PierCut.ceiling) == none
#guard PierCut.segment.run? (writeTerm PierCut.ceiling) ==
  some [(0,0,0),(1,1,1),(2,1,0),(1,1,0),(2,2,1),(3,1,0)]
#guard PierCut.segment.run? (writeTerm (Pier.tower Pier.endArg 2)) ==
  some (expand PierCut.summit.1 2)
#guard PierCut.segment.run? (writeTerm (psi z (upper (Om two)) z)) == none

end Ytosk.Inverse.PierExamples
