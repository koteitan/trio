/-
**t = 1, q ≠ r: the inputs at one source (agent T1, 2026-11-16).**

The statements of `V3AT1QnInn`–`V3AT1QnKids` for a single step context:

- `qnInputs_of_res6`: `QnInputsV3` at a source from `HFrameV3` and `QnRes6V3` at that source.
- `qnInputs_of_noCand`: if no `v` call of `D` has the bump term `o(r)`, `QnInputsV3` holds at the source, from
  `HFrameV3` alone.  (A bad call is such a call, so there is no bad call either.)
- `qnInputs_of_clean`: if there is no bad call at the seed, `QnInputsV3` holds at the source from `HFrameV3` and
  `QnUpgR`.
- `expOut1_of_res6`: the `t = 1` step `ExpOutV3 1` from `HFrameV3`, `HQRInputsStepV3` and `HQNRes6V3`.
-/
import Ytosk.V3AT1QnKids

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- **`QnInputsV3` at one source** from the frame lemma and `QnRes6V3` at that source. -/
theorem qnInputs_of_res6 (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) {r L : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (F : QnRes6V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br) :
    QnInputsV3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br := by
  have hlast : M.length - 1 = r + L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
    have := anc0_e0_lt hA (by omega); omega
  have hFr := WfExQ3.frameAtN_of_glob hF C.std hlen hL h1 hx2
  have hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r :=
    fun _ _ hB => bad_before C hlen h1 hx2 hqr hro hB
  -- the witness residual and `kids` from `QnUpgR`
  have hwit : ∀ m, QnWit M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) := by
    intro m
    apply qnWit_of_V C hlen h1 hx2 hqr hro
    intro c i mm s y a hc hdc hi hdi hbs hm hA' ho hsp hla hns hO hl ha hW hV hlt
    have hU := F.upgR ⟨i, by omega, by rw [← hlast]; exact hdi, hW⟩
    exact qnWitV_of_upgR C hlen h1 hx2 hqr hro hU _ c i mm s y a hc hdc hi hdi hbs hm hA' ho hsp hla hns hO hl
      ha hW hV hlt
  have hkids : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k :=
    fun _ i hB => kids_of_upgR C hlen h1 hx2 hqr hro (F.upgR ⟨i, hB.1, hB.2.1, hB.2.2.2.2.2.1⟩) hB
  have hin := fun m => tpLoSXIn_of_wit C.S hlen hx2 hq h1 (hwit m) (hBr m) (hkids m)
  by_cases hc : ∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i
  · have Bd := F.bad hc
    exact ⟨hin, Bd.vlt, hBr, hkids, Bd.window, Bd.rest,
      stepT1B_of_carry hlen hL hd0e C.S h1 hx2 C.I.rank hFr Bd.carry⟩
  · have hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i := fun i hi => hc ⟨i, hi⟩
    have hvlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
        vOpt ρ (par M 1 i) < ρ.o r :=
      fun _ i hB => absurd (bad_seed C hlen h1 hx2 hqr hro hB) (hclean i)
    have hwin : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
        ∀ q ∈ summands (vOpt ρ (par M 1 i)),
          ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r → Lhd z q (ρ.o r) :=
      fun _ i hB => absurd (bad_seed C hlen h1 hx2 hqr hro hB) (hclean i)
    have hrest := rest_clean (d0 := entry M 0 (r + L) - entry M 0 r) C hlen h1 hx2 hqr hro hclean
    have hchain := qn_chain_o_r C hlen hL hd0e h1 hx2 hqr hro hin hvlt hkids hwin hrest
    have hfm := qn_chain_fm C hlen hL hd0e h1 hx2 hqr hro hin hvlt hkids hwin hrest hclean
    have hcarry : StepT1Carry M r L (entry M 0 (r + L) - entry M 0 r) ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
        (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))) := by
      intro n hn ρP σ hCP hGP hPP hCN hGN ho hv
      exact carry_clean C hlen hL hd0e h1 hx2 hqr hro hchain hfm hn hCP hGP hPP hCN hGN
        (fun i hB => hclean i (bad_seed C hlen h1 hx2 hqr hro hB)) ho hv
    exact ⟨hin, hvlt, hBr, hkids, hwin, hrest, stepT1B_of_carry hlen hL hd0e C.S h1 hx2 C.I.rank hFr hcarry⟩

/-- **A source without bad calls at the seed**: `QnInputsV3` from the frame lemma and `QnUpgR`. -/
theorem qnInputs_of_clean (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) {r L : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i)
    (hU : QnUpgR M ρ (r + L) r) :
    QnInputsV3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br :=
  qnInputs_of_res6 hF C hlen hL h1 hx2 hqr hro
    ⟨fun _ => hU, fun ⟨i, hi⟩ => absurd hi (hclean i)⟩

/-- **A source where no `v` call of `D` has the bump term `o(r)`**: `QnInputsV3` from the frame lemma alone. -/
theorem qnInputs_of_noCand (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) {r L : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hno : ∀ i, i < r + L → DepX M (r + L) false i → bumpW M ρ i ≠ ρ.o r) :
    QnInputsV3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br :=
  qnInputs_of_res6 hF C hlen hL h1 hx2 hqr hro
    ⟨fun ⟨i, hi, hdi, hW⟩ => absurd hW (hno i hi hdi),
      fun ⟨i, hB⟩ => absurd hB.2.2.2.2.2.1 (hno i hB.1 hB.2.1)⟩

/-- **The `t = 1` step** (`ExpOutV3 1`) from the frame lemma, the `q = r` inputs and the narrowed `q ≠ r`
residual `HQNRes6V3`. -/
theorem expOut1_of_res6 (hF : HFrameV3) (hQR : HQRInputsStepV3) (hQN : HQNRes6V3) : ExpOutV3 1 :=
  expOut1_of_step_inputs hF hQR (hQN_of_res6 hF hQN)

#print axioms qnInputs_of_res6
#print axioms qnInputs_of_clean
#print axioms qnInputs_of_noCand
#print axioms expOut1_of_res6

end Ytosk.AT1
