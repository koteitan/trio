import Inverse.Cofinal

/-! Executable checks of the interval converter, including both boundaries. -/
namespace Ytosk.Inverse.Interval
open Googology.Notation.ExBuchholz
open Term

#guard run? .nil == some []
#guard run? (numeral 3) == some (List.replicate 3 (0,0,0))
#guard run? Term.tw == some [(0,0,0), (1,0,0)]
#guard run? (.cons .nil t1 (numeral 2)) == some [(0,0,0), (1,0,0), (0,0,0), (0,0,0)]
#guard run? (.cons .nil tW Term.tw) == some [(0,0,0), (1,1,0), (0,0,0), (1,0,0)]
#guard run? (psi .nil (psi (numeral 3) .nil)) == some (diag2 3)
#guard run? Witness.high.1 == some [(0,0,0), (1,1,1)]

-- The successor of the upper endpoint, an uncountable term, and a
-- nonstandard sum 1 + omega all lie outside the converter's domain.
#guard run? (.cons .nil (psi Term.tw .nil) t1) == none
#guard run? tW == none
#guard run? (.cons .nil .nil Term.tw) == none

end Ytosk.Inverse.Interval
