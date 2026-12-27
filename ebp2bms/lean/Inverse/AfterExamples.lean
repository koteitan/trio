import Inverse.AfterCut

namespace Ytosk.Inverse.AfterExamples
open T Witness After

#guard segment.run? (writeTerm (ceiling Lift.W)) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(3,3,0),(2,1,0)]
#guard segment.run? (writeTerm (After.val Lift.W wT)) ==
  some [(0,0,0),(1,1,1),(1,1,0),(2,2,0),(3,3,0),(2,0,0),(3,0,0)]
#guard segment.run? (writeTerm (Levels.ceiling Lift.W)) == some Levels.summit
#guard segment.run? (writeTerm (Ridge.ceiling Lift.W)) == none
#guard evaluate (Ridge.child 2 3).1 == Low.val Lift.W (Levels.towerAt 2 3)
#guard evaluate (Ridge.child 4 1).1 == evaluate (Ridge.step 6).1
#guard evaluate (Ridge.child 4 0).1 == evaluate (Ridge.step 5).1

end Ytosk.Inverse.AfterExamples
