import Inverse.VaultIndirectTest

/-! # Direct computations of the indirect certificate -/
namespace Ytosk.Inverse.ThirdRow.Indirect.Examples

def insideIndex : Mat := [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1)]
def insideArgument : Mat := [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(2,1,0),(1,1,1),(2,1,1)]
def nonzero : Mat := [(0,0,0),(1,1,1),(2,1,1),(2,1,0),(3,2,1),(4,2,1),(4,2,0),(3,2,1),(4,2,1)]

#guard test insideIndex 0 5 4
#guard test insideArgument 0 6 5
#guard test nonzero 3 5 7

end Ytosk.Inverse.ThirdRow.Indirect.Examples
