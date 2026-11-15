/-
**S2 and S3 at a step from their two narrower residuals each（2026-11-16、agents/…/t0-seeds）。**

- `t0SeedS2_of_comp`: `StepCtx3`・`DropInputsV3`・`T0S2CompW`（弱く変わる子での成分の形）・`T0SeedAbsGW`（`g` で落とす側が破れる所での吸収）
  から S2（`T0SeedS2`）。
- `t0SeedS3_of_comp`: `StepCtx3`・`T0S3CompW`（弱い落としでの成分の形）・`T0SeedAbsPW`（`p` で落とす側が破れる所での吸収）
  から S3（`T0SeedS3`）。
-/
import Ytosk.V3AT0S3Comp

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
  (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
  (he1 : entry M 1 (r + L) = 0)
include C hlen hL hp he1

/-- **S2 at a step** from the drop inputs, the component form at a weakly changed child of `r`, and the
absorption at `g` where the drop side fails. -/
theorem t0SeedS2_of_comp (R : DropInputsV3 M ρ rk) (hc : T0S2CompW M ρ r L) (ha : T0SeedAbsGW M ρ r L) :
    T0SeedS2 M ρ r L :=
  t0SeedS2_of C hlen hL hp he1
    (t0S2Sum_of_W C hlen hL hp he1 R (t0S2SumW_of_comp C hlen hL hp he1 hc))
    (t0SeedAbsG_of_W C hlen hL hp he1 ha)

/-- **S3 at a step** from the component form at a weak drop at `r`, and the absorption at `pp` where the drop
side fails. -/
theorem t0SeedS3_of_comp (hc : T0S3CompW M ρ r L) (ha : T0SeedAbsPW M ρ r L) : T0SeedS3 M ρ r L :=
  t0SeedS3_of C hlen hL hp he1 (t0S3Sum_of_comp C hlen hL hp he1 hc) (t0SeedAbsP_of_W C hlen hL hp he1 ha)

end

end Ytosk.AT0

#print axioms Ytosk.AT0.t0SeedS2_of_comp
#print axioms Ytosk.AT0.t0SeedS3_of_comp
