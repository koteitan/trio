import Inverse.WoodGaps

namespace Ytosk.Inverse.WoodExamples
open T Witness Woods

#guard segment.run? (writeTerm (ceiling Lift.W)) == some [(0,0,0),(1,1,1),(1,1,0),(2,2,0)]
#guard segment.run? (writeTerm (psi z (app Lift.W (height 4)) z)) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,1,0),(3,1,0),(4,1,0)]
#guard segment.run? (writeTerm (psi z (app Lift.W (height 6)) z)) == some (highM.1 ++ branch 1 6)
#guard Low.segment.run? (writeTerm (psi z (app Lift.W (height 3)) z)) == none
#guard segment.run? (writeTerm (psi z (app Lift.W
    (app (Low.part (mulT (Om one) 2)) (Low.part wT))) z)) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,1,0),(2,1,0),(1,1,0),(2,0,0),(3,0,0)]
#guard segment.run? (writeTerm (psi z (app Lift.W (Low.part (Low.part E0))) z)) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,1,0),(3,0,0),(4,1,0)]
#guard segment.run? (writeTerm (Low.ceiling Lift.W)) == some Low.summit
#guard segment.run? (writeTerm (Markers.top 0)) == none

end Ytosk.Inverse.WoodExamples
