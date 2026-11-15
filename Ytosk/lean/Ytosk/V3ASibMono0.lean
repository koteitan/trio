/-
**Step monotonicity of `v` at `t = 0` (agent Sib, 2026-11-15).**

For `t = 0` the valuation of `N = M[n]` is explicit (`t0_vals`): before `r` a call off the dependency set keeps
its value, a `v`-call on the set drops (`T0DFU0`, from the `t = 0` residuals), and on the first copy
`r ≤ i < x` the values of `v` are those of `M` (`tau_v_x`).  So `σ.v i ≤ ρ.v i` for every `i < x`.
With `stepMonoV3_t2` the residual `StepMonoSibV3` is left only at the steps of type `t = 1`.
-/
import Ytosk.V3ASibMono2

namespace Ytosk.ASib
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **Step monotonicity of `v` at a step of type `t = 0`**, from the `t = 0` residuals. -/
theorem stepMonoV3_t0 (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ)) :
    ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 0 →
      ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i := by
  intro M ρ rk C hz hs n hn2 σ rkN IN i hi
  obtain ⟨r, L, hlen, hL, hp, he1, hexp⟩ := t0_shapeS C.S hz hs
  have hCN := IN.cons
  have hRN := IN.rank
  rw [hexp n] at hCN hRN
  have S := C.S
  have I := C.I
  have hn : 1 ≤ n := by omega
  have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hoff := chg_off hlen I.cons I.good I1.cons I1.rank
  have hvD := t0_vals hlen hL hp hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hn2 (depLike_depX M (r + L))
    (read_not_dep hlen hL hp S.r0p S.z2 S.sibDec S.z1c S.uat S.uab) I.cons I.good I1.cons
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  have hlN : (TRIO.gexp M r L 0 0 n).length = r + n * L := lenN0 hlen hn
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hiN : i < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  rcases Nat.lt_or_ge i r with hir | hir
  · by_cases hd : DepX M (r + L) false i
    · have hDF := t0DF_of_seed_inputsU hAbsU hSeeds C r L hlen hL hp he1
      exact le_of_lt ((hDF n hn2 σ hCN i hir).2 hd).lt
    · rw [(hvD i hiN).2 (fun h => hd h.2), tau_v_lt hir]
  · rw [(hvD i hiN).2 (fun h => by omega), tau_v_x hn2 (by omega)]

/-- **`StepMonoSibV3` at the steps of type `t = 1`.** -/
def StepMonoSib1 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 1 →
    ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      w < M.length - 1 → σ.v w ≤ ρ.v w

/-- `StepMonoSibV3` from its part at `t = 1`; the parts at `t = 0` and `t = 2` are proved. -/
theorem stepMonoSibV3_of_1 (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (h1 : StepMonoSib1) : StepMonoSibV3 := by
  intro M ρ rk C hz n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx
  have hs : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
      TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow; split_ifs <;> simp
  rcases hs with hs | hs | hs
  · exact stepMonoV3_t0 hAbsU hSeeds M ρ rk C hz hs n hn σ rkN IN w hwx
  · exact h1 M ρ rk C hz hs n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx
  · exact stepMonoV3_t2 hBXU2 M ρ rk C hz hs n hn σ rkN IN w hwx

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals, step monotonicity at the pairs for `t = 1`, and the copy
pairs.** -/
theorem hSibColV3_of_route3 (h1 : StepMonoSib1) (hCopyU : SibCopyU4) : HSibColV3 :=
  hSibColV3_of_route hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (stepMonoSibV3_of_1 hAbsU hSeeds hBXU2 h1) hCopyU

end

#print axioms stepMonoV3_t0
#print axioms hSibColV3_of_route3

end Ytosk.ASib
