/-
**Step monotonicity of `v` at every expansion step (agent Sib, 2026-11-16).**

`StepMonoV3`: at a step `M → N = M[n]` (`n ≥ 2`, last column `x` not `(0,0,0)`), `v_N(i) ≤ v_M(i)` for every
`i < x`.  The three types of the last column are `stepMonoV3_t0` (`V3ASibMono0`), `stepMonoV3_t1`
(`V3ASibMonoN`), `stepMonoV3_t2` (`V3ASibMono2`); each needs only the residuals of the engine of its type.
-/
import Ytosk.V3ASibMonoN

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **`StepMonoV3` from the residuals of the three engines.** -/
theorem stepMonoV3_all (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) : StepMonoV3 := by
  intro M ρ rk C hz n hn σ rkN IN i hi
  have hs : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
      TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow; split_ifs <;> simp
  rcases hs with h0 | h1 | h2
  · exact stepMonoV3_t0 hAbsU hSeeds M ρ rk C hz h0 n hn σ rkN IN i hi
  · exact stepMonoV3_t1 hF hQR hQN M ρ rk C hz h1 n hn σ rkN IN i hi
  · exact stepMonoV3_t2 hBXU2 M ρ rk C hz h2 n hn σ rkN IN i hi

#print axioms stepMonoV3_all

end Ytosk.ASib
