import Inverse.Principal

namespace Ytosk.Inverse.PrincipalExamples
open T Principal Markers Third

#guard power [] == [(0,0,0)]
#guard power [(0,0,0)] == [(0,0,0),(1,0,0)]
#guard power [(0,0,0),(0,0,0)] == [(0,0,0),(1,0,0),(1,0,0)]
#guard power [(0,0,0),(1,1,0)] == [(0,0,0),(1,1,0)]
#guard power [(0,0,0),(1,1,0),(0,0,0)] == [(0,0,0),(1,1,0),(1,0,0)]
#guard power [(0,0,0),(1,1,0),(1,0,0)] == [(0,0,0),(1,1,0),(1,0,0),(2,1,0),(2,0,0)]
#guard logarithm [(0,0,0),(1,1,0),(1,0,0),(2,1,0),(2,0,0)] == [(0,0,0),(1,1,0),(1,0,0)]
#guard logarithm [(0,0,0),(1,1,0),(1,0,0)] == [(0,0,0),(1,1,0),(0,0,0)]
#guard Logarithm.exponent (Om one) == E0
#guard Logarithm.exponent (app (Om one) one) == app E0 one
#guard Logarithm.exponent (app (Om one) (psi z (app (Om one) one) z)) ==
    psi z (app (Om one) one) z
#guard evaluate (Third.C 0 0 2).1 == F 0 (mulT wT 2)
#guard evaluate (Third.C 1 1 2).1 == F 1 (F 1 (mulT wT 2))
end Ytosk.Inverse.PrincipalExamples
