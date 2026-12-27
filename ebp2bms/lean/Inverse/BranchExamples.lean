import Inverse.Gates

namespace Ytosk.Inverse.BranchExamples
open T Witness Markers Groups

#guard Low.segment.run? (writeTerm (Low.ceiling Lift.W)) == some [(0,0,0),(1,1,1),(1,1,0),(2,1,0)]
#guard Low.segment.run? (writeTerm Powers.ceiling) == some Powers.summit
#guard Low.segment.run? (writeTerm (Low.val Lift.W (app wT one))) ==
    some [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(3,0,0),(2,0,0)]
#guard Low.segment.run? (writeTerm (Low.val Lift.W E0)) ==
    some [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(3,1,0)]
#guard Low.segment.run? (writeTerm (Low.val Lift.W (psi z Lift.W z))) ==
    some [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(3,1,1)]
#guard Low.segment.run? (writeTerm (Low.tower Lift.W 2)) ==
    some (expand Low.summit 2)
#guard Low.segment.run? (writeTerm (Low.tower Lift.W 3)) ==
    some (expand Low.summit 3)
#guard Low.segment.run? (writeTerm (psi z (Low.arg Lift.W E0 2) z)) ==
    some [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(3,1,0),(1,1,0),(2,0,0),(3,1,0)]
#guard Low.segment.run? (writeTerm (top 0)) == none

#guard evaluate (pack 0 [[],[]]) == F 0 (omega (natT 3))
#guard evaluate (pack 0 [[(0,0,0)],[]]) == F 0 (omega (app wT one))
#guard evaluate (pack 1 [[(0,0,0)],[(0,0,0)]]) == F 1 (omega (mulT wT 2))
#guard evaluate (expand (pack 0 [[(0,0,0)],[]]) 3) == F 0 (mulT (omega wT) 3)
#guard evaluate (stem 1) == F 1 wT
#guard evaluate (expand (stem 2) 3) == F 2 (natT 3)
end Ytosk.Inverse.BranchExamples
