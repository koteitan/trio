import Inverse.RidgeGaps

namespace Ytosk.Inverse.NormalExamples
open T Witness Ridge Levels

#guard Ridge.segment.run? (writeTerm (Ridge.ceiling Lift.W)) == some Ridge.summit.1
#guard Ridge.segment.run? (writeTerm (After.ceiling Lift.W)) == some After.summit
#guard Ridge.segment.run? (writeTerm (Low.val Lift.W (Om (natT 6)))) ==
  some (highM.1 ++ stairs 6)
#guard Ridge.segment.run? (writeTerm (Low.val Lift.W (towerAt 2 3))) ==
  some (child 2 3).1
#guard Ridge.segment.run? (writeTerm (Low.val Lift.W (app (Om (natT 5)) wT))) ==
  some (highM.1 ++ stairs 5 ++ [(2,0,0),(3,0,0)])
#guard Ridge.segment.run? (writeTerm (psi z (app Lift.W (Om two)) z)) == none

end Ytosk.Inverse.NormalExamples
