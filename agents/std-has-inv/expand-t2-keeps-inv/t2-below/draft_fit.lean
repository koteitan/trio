/- Check (not part of the build): `t2Below_of_seedG_absW` fits the hypothesis `hBXU2` of `translation_order_res30`. -/
import Ytosk.V3ABlwCore

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF

example (hS : T2AtV3 (fun M ρ => T2BelowSeedAtG M ρ)) (hA : T2AtV3 (fun M ρ => T2BelowAbsAtW M ρ)) :=
  fun hDI hF hAbsU hSeeds hQR hQN =>
    @translation_order_res30 hDI hF hAbsU hSeeds hQR hQN (t2Below_of_seedG_absW hS hA)

end Ytosk.ABlw
