import Inverse.Criterion

namespace Ytosk.Inverse.RankExamples
open T Witness Powers Criterion

#guard Powers.segment.run? (writeTerm Powers.ceiling) == some Powers.summit
#guard Powers.segment.run? (writeTerm (Powers.val Lift.W 3)) ==
    some [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(2,0,0),(2,0,0)]
#guard Powers.segment.run? (writeTerm (psi z (Powers.arg Lift.W 1 2) z)) ==
    some [(0,0,0),(1,1,1),(1,1,0),(2,0,0),(1,1,0),(2,0,0)]
#guard search (Common.marker 1) 3 == some (expand SRO 2)
#guard probe high highM.1 1 2 12

#guard probe (Common.marker 0) (expand SRO 1) 0 1 12
#guard probe (Common.marker 0) (expand SRO 1) 1 2 15
#guard probe (Common.marker 1) (expand SRO 2) 1 2 15
end Ytosk.Inverse.RankExamples
