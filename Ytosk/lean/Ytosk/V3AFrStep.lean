/-
**frame-holds (agents/std-has-inv/frame-holds): the frame fields at the step where they are read.**

The only theorem below the two top theorems that reads a frame field of `Inv3V3` is `V3Main.qn_carrierV3` (the
expansion step `t = 1`, `q ≠ r`): it reads `tp1`, `tplosx`, `adsx`, `aus` of the matrix `M` that is expanded.
- `QNFrameInputs`: these four facts as an input of that step (with `StepCtx3 M ρ rk` at hand).
- `qn_carrierV3_of_inputs`: `qn_carrierV3` with the four facts as explicit hypotheses; no frame field of
  `C.I` is read.
- `qnFrameInputs_of_inv`: the invariant gives the input (so the input form is not stronger than `HFrameV3`).
- `SeedGeE`, `seedGeE_of_ctx`: at such a step the seed `o_{M.take x}(r)` is at least `ψ_μ(Ω_{μ+1})`
  (from `seed_arg_ge`).
- `tp1WLeafG_of_pfx`: the limit part of `TP1WLeafG` follows from the shape form `TP1LeafPfx`.
-/
import Ytosk.V3AFrSplit
import Ytosk.V3QNCarrierV3

namespace Ytosk.AFr
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main

/-- **The frame facts read by the step `t = 1`, `q ≠ r`**, at the matrix that is expanded. -/
def QNFrameInputs (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  TP1C M ρ ∧ TPLoSX M ρ rk ∧ AbsDSX M ρ rk ∧ AbsUS M ρ rk

/-- The invariant contains the input. -/
theorem qnFrameInputs_of_inv {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3V3 M ρ rk) :
    QNFrameInputs M ρ rk :=
  ⟨I.tp1, I.tplosx, I.adsx, I.aus⟩

/-- **`qn_carrierV3` with the frame facts as explicit hypotheses.** The proof is that of
`V3Main.qn_carrierV3`; the four facts replace `I.tp1`, `I.tplosx`, `I.adsx`, `I.aus`. -/
theorem qn_carrierV3_of_inputs {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hQ : QNFrameInputs M ρ rk)
    {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hin : ∀ m, WfQnH3.TPLoSXIn M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m))
    (hVlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r)
    (hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r)
    (hKr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k)
    (hRwin : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r))
    (hRest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2))))
    (hPsB : WfQnA8.StepT1B PnV3 M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))) :
    ∀ n, 2 ≤ n → ∃ σ rkN, Inv3V3 (TRIO.gexp M r L d0 0 n) σ rkN ∧
      root (TRIO.gexp M r L d0 0 n) σ < root M ρ := by
  have S := C.S
  have I := C.I
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hnr := not_depX_v_r1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2
  have hnx : ¬ DepX M (r + L) false (r + L) := by
    intro hd
    cases hd with
    | vpar _ hp hm => rw [h1] at hp; cases hp; exact hnr hm
    | vupg _ _ hu _ => have := upg_succ_lt hu; omega
    | vbump _ h2 _ _ _ _ => exact h2 hx2
  have hdep := dep_anc_x S.uat S.z2 S.r12 S.bumpE2 hlen hx2 hA
  have hlt := dep_strict02 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good I1.cons I1.rank
    hdrop hx2 hq hnx true r hdep (by omega)
  intro n hn
  obtain ⟨σ, rkN, hCN, hRN, hGN, hPN, hot, hltN⟩ :=
    WfQnA18.t1_main_vlocSX3 hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
      S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 hqr I.cons I.good I.rank I.vs I.fc I.fo hQ.1
      hQ.2.1 hQ.2.2.1 hQ.2.2.2 I.kd I.td hdrop (ne_of_lt hlt) rfl hro I.rootS I.rootP I1.good
      hin hVlt hBr hKr hRwin hRest PnV3 ⟨rk, I1⟩ hPsB n hn
  obtain ⟨rkV3, J⟩ := hPN
  exact ⟨σ, rkV3, J, hltN⟩

/-! ## The seed of the frame `q ≠ r` -/

/-- `E_μ = ψ_μ(Ω_{μ+1})`. -/
def etaE (μ : T) : T := psi μ (psi (succ μ) z z) z

/-- **The seed is at least `E_μ`** (frame `t = 1`, `q ≠ r`). -/
def SeedGeE (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z → etaE μ ≤ (drop1 M (M.length - 1) rk).o r

/-- A nonzero term whose summands are all at least `θ` is at least `θ`. -/
theorem le_of_allGeT {θ : T} : ∀ {t : T}, t ≠ z → AllGeT θ t → θ ≤ t
  | z, h, _ => absurd rfl h
  | psi a b c, _, h => by
    have h1 : ¬ psi a b z < θ := h (psi a b z) (by simp [summands])
    exact le_trans (not_lt.mp h1) (le_psi_rest (z_le c))

/-- **The seed bound at a step of the induction.** -/
theorem seedGeE_of_ctx {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) :
    SeedGeE M ρ rk := by
  intro r μ b h1 h0 h2 hro
  have S := C.S
  have I := C.I
  have hrx : r < M.length - 1 := par_lt M 1 _ r h1
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  rw [hL] at h1 h0 h2 ⊢
  have hlen : r + L + 1 = M.length := by omega
  have hrM : r < M.length := by omega
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hcnt := hcnt_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat
  have hRk1 : Rk (M.take (r + L)) rk := rk_take (by omega) I.rank hcnt
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rk) := cons_of_rk hRk1
  have hpath := hpath_of_par1 h1 hA (by omega)
  have hv1r : (drop1 M (r + L) rk).v r = ρ.v r :=
    base_v_r hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good hC1 hRk1 hA (by omega) h0 hpath
  have hvr : ρ.v r = μ := by
    obtain ⟨y0, hy0⟩ := o_psi_sub I.cons hrM
    rw [hro] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (I.good.ot_v r hrM)]
  have hotv : ∀ i, i < r + L → isOT ((drop1 M (r + L) rk).v i) = true := fun i hi => (hdrop i hi).2.2
  have hoto : ∀ i, i < r + L → isOT ((drop1 M (r + L) rk).o i) = true := fun i hi => (hdrop i hi).1.2.1
  obtain ⟨σ, hs, hσz, hσge⟩ := seed_arg_ge hlen S.r0p S.z2 S.sibDec S.z1c S.uab h1 h0 hC1 hRk1 hotv hoto
    (by rw [hv1r, hvr])
  rw [hs]
  exact le_psi_arg (le_of_allGeT hσz hσge)

/-! ## The limit part of `TP1WLeafG` -/

/-- The successor part of `TP1WLeafG`: there is no successor leaf `Ω_k` whose state side is below `k`. -/
def TP1WSucc (N : Mat) (σ : Valn) : Prop :=
  ∀ i, i < N.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), CL N i = L ++ c :: R → ∀ s y,
    σ.o c = psi s y z → stB σ i L ≠ z →
    lt (stB σ i L) y = true → lt (psi (σ.v i) z z) (psi s y z) = true →
    (split y (psi (succ s) z z)).2 = z → cof y = .omega → OHole y →
    ∀ t' k, CPairG s (stB σ i L) y t' k → isSucc k = true → t' < k → psi t' z z < one

/-- **`TP1WLeafG`** from its successor part and the shape form of the limit leaves. -/
theorem tp1WLeafG_of_pfx {N : Mat} {σ : Valn} (hS : TP1WSucc N σ) (hP : TP1LeafPfx N σ) : TP1WLeafG N σ := by
  intro i hi L c R hcl s y hcy hB hlt htr hlo hcof hOy
  refine ⟨hS i hi L c R hcl s y hcy hB hlt htr hlo hcof hOy, ?_⟩
  intro k hp hk hOk hsk
  obtain ⟨t, rfl⟩ := hP i hi L c R hcl s y hcy hB hlt htr hlo hOy k hp hk hOk hsk
  have ht : t ≠ z := by
    rintro rfl
    rw [app_z_right] at hsk
    exact lt_irrefl' _ hsk
  exact lt_fsD_app ht hOk (by simp [one])

#print axioms qn_carrierV3_of_inputs
#print axioms seedGeE_of_ctx
#print axioms tp1WLeafG_of_pfx

end Ytosk.AFr
