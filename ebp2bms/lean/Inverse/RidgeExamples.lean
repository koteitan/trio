import Inverse.RidgePath

namespace Ytosk.Inverse.RidgeExamples
open T Witness Levels

#guard segment.run? (writeTerm (ceiling Lift.W)) == some [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(3,3,0)]
#guard segment.run? (writeTerm (Woods.ceiling Lift.W)) == some Woods.summit
#guard segment.run? (writeTerm (Low.val Lift.W (node 1 (Om two)))) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(3,2,0)]
#guard segment.run? (writeTerm (Low.val Lift.W (node 1 (node 1 wT)))) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(3,2,0),(4,0,0),(5,0,0)]
#guard segment.run? (writeTerm (Low.val Lift.W (app (Om two) (Om one)))) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(2,1,0)]
#guard segment.run? (writeTerm (Ridge.ceiling Lift.W)) == none
#guard evaluate Ridge.summit.1 == Ridge.ceiling Lift.W
#guard evaluate (Ridge.step 5).1 == Low.val Lift.W (Om (natT 5))
#guard evaluate (Ridge.step 8).1 == Low.val Lift.W (Om (natT 8))
#guard searchFrom (Low.val Lift.W (Om (natT 6))) SRO 16 == some (highM.1 ++ stairs 6)
#guard searchFrom (Ridge.ceiling Lift.W) SRO 10 == some Ridge.summit.1

end Ytosk.Inverse.RidgeExamples
