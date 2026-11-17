/-
**Step monotonicity of `v` at `t = 1`, case `q ≠ r` (agent Sib, 2026-11-16).**

In the induction on `n` of the engine of `t = 1`, `q ≠ r` (`WfQnA8.t1_chainB`) the valuation `σ` of `M[n]` is,
before `x`: equal to `ρ` off the dependency set `DepX M x false`; equal to `fsD (ρ.v g) ζ < ρ.v g` on the set off
the closure of the bad calls (`hok` at the hole `hHole`); and `◁`-below `ρ` on the closure (`engine_t1B`).  So
`σ.v g ≤ ρ.v g` for every `g < x`.  The chain returns only the first of the three.  This file repeats the chain
and its wrappers (`WfQnA8.t1_chainB`, `WfQnA9.t1_mainB`, `WfQnA10.t1_main2B`, `WfQnA11.t1_main_structB`,
`WfQnA12.t1_main_dropG2B`, `WfQnA18.t1_main_vlocSX3`, `V3Main.qn_carrierV3`) with the conjunct
`∀ g, g < r + L → ρN.v g ≤ ρ.v g` kept (the copies were made by a script; the proofs are the same except for the
new conjunct), and derives `StepMonoSib1N` and `HSibColV3` from the other order residuals.
-/
import Ytosk.V3ASibMono1

namespace Ytosk.ASib
set_option linter.unusedVariables false

section
open T Ytosk Ytosk.WfQnE3 Ytosk.WfQnA8
variable {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hA : Anc0 M r (r + L)) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
include hlen hL hA hd0e

/-- **All `n ≥ 2`** (`t = 1`, `q ≠ r`) with the true valuation of `M[n]`. -/
theorem t1_chainBm (hpath : ∀ s, Anc0 M r s → Anc0 M s (r + L) → s ≠ r → s ≠ r + L →
      entry M 1 r < entry M 1 s) (hx2 : entry M 2 (r + L) = 0)
    (hxnb : ∀ n, 2 ≤ n → ∀ c, par M 0 (r + L) = some c →
      col (TRIO.gexp M r L d0 0 n) (r + L) ≠ bump (TRIO.gexp M r L d0 0 n) c)
    (hz2 : entry M 2 r ≤ 1)
    (hiu : ∀ n, 2 ≤ n → ∀ c, c < r + L → isUpg (TRIO.gexp M r L d0 0 n) c = isUpg M c)
    (hiux : ∀ n, 2 ≤ n → isUpg (TRIO.gexp M r L d0 0 n) (r + L) = false)
    (hnd : ∀ n, 2 ≤ n → ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → ¬ DepX M (r + L) false g)
    (hndN : ∀ n, 2 ≤ n → ∀ a, a < (n - 1) * L → ∀ g, g < r + L →
      (par (TRIO.gexp M r L d0 0 n) 1 (r + L + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 n) (r + L + a) = some g) → ¬ DepX M (r + L) false g)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (h1 : par M 1 (r + L) = some r) (hqr : par M 0 (r + L) ≠ some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ)
    (hTD : BumpTermDec M ρ) (hKD : BumpKidsDec M ρ)
    {μ br vr seed : T}
    (hrot : isOT (psi vr br z) = true) (hcb : cof br = .big μ) (hμr : μ = vr) (hbr : br ≠ z)
    (hS : ∀ a', ¬ lt vr a' = true → isOT (psi a' br z) = true → SeedOK a' br μ seed)
    (hHx : HoleT μ br vr (ρ.o (r + L)))
    (hox : ∀ ζ, fsD (ρ.o (r + L)) ζ = ζ)
    (hro : ρ.o r = psi vr br z) (hrD : DepX M (r + L) true r)
    {B : Nat → Nat → Prop} (hB : ∀ n i, B n i → DepX M (r + L) false i)
    (hrB : ∀ n, 2 ≤ n → ¬ DepXB M (B n) true r)
    (hO : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) true i → ¬ DepXB M (B n) true i →
      OLocal M (r + L) ρ (gamS μ br seed (n - 2)) μ vr br i)
    (hV : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) false i → ¬ DepXB M (B n) false i →
      VLocal M (r + L) ρ (gamS μ br seed (n - 2)) μ i)
    (hHole : ∀ b i, DepX M (r + L) b i → i < r + L → HoleT μ br vr (valB ρ b i))
    {Rt : Nat} (hRA : Anc0 M Rt (r + L))
    (hR0c : col M Rt = (0, 0, 0)) (hRlast : ∀ j, Rt < j → j ≤ r + L → entry M 0 j ≠ 0)
    (hRd : DepX M (r + L) true Rt)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hsR : ∀ m, Single (fsD (ρ.o Rt) (gamS μ br seed m)))
    -- the base `M[1] = M.take x`
    {ρ1 : Valn} {rk1 : Bool → Nat → Nat}
    (hC1 : Cons (TRIO.gexp M r L d0 0 1) ρ1) (hR1 : Rk (TRIO.gexp M r L d0 0 1) rk1)
    (hr1 : ρ1.o r = seed)
    (hPv1 : ∀ g, g ≤ r → ∀ a, a < L →
      (par (TRIO.gexp M r L d0 0 1) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 1) (r + a) = some g) → ρ.v g = ρ1.v g)
    (hOS : ∀ i, i < r + L → DepX M (r + L) true i → OShape M (r + L) i)
    (hgam : ∀ m, gamS μ br seed m ≤ ρ.o (r + L) ∧ gamS μ br seed m ≠ z)
    (hgS : ∀ m, ∃ a X, gamS μ br seed m = psi a X z)
    (hG1 : Good3 (TRIO.gexp M r L d0 0 1) ρ1)
    -- the engine residuals at each level, for the true valuation `σ` of `M[n]`
    (hRes : ResT1B M r L d0 ρ μ br seed B)
    (Pn : Mat → Valn → Prop) (hP1 : Pn (TRIO.gexp M r L d0 0 1) ρ1)
    (hPsB : StepT1B Pn M r L d0 ρ μ br seed B) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ ρN.o r = gamS μ br seed (n - 1) ∧
      (∀ g, g < r + L → ¬ DepX M (r + L) false g → ρN.v g = ρ.v g) ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  have hx : r + L + 1 = M.length := hlen
  obtain ⟨q, hq⟩ := par0_of_anc hA (by have := par_lt M 1 (r + L) r h1; omega)
  have hμ : ¬ lt μ vr = true := by rw [hμr]; exact lt_irrefl' _
  have step : ∀ n, 2 ≤ n → ∀ ρP rkP, Cons (TRIO.gexp M r L d0 0 (n - 1)) ρP →
      Rk (TRIO.gexp M r L d0 0 (n - 1)) rkP → Good3 (TRIO.gexp M r L d0 0 (n - 1)) ρP →
      Pn (TRIO.gexp M r L d0 0 (n - 1)) ρP → ρP.o r = gamS μ br seed (n - 2) →
      (∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
        (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
          upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → ρ.v g = ρP.v g) →
      ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
        Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ ρN.o r = gamS μ br seed (n - 1) ∧
        (∀ g, g < r + L → ¬ DepX M (r + L) false g → ρN.v g = ρ.v g) ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
        isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧
        root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
    intro n hn ρP rkP hCP hRP hGP hPP hPr hPv
    set ζ := gamS μ br seed (n - 2) with hζ
    have hlN := len_N (d0 := d0) (n := n) hlen hn
    have hlP := len_P (d0 := d0) (n := n) hlen
    have hxNl : r + L < (TRIO.gexp M r L d0 0 n).length := by
      rw [hlN]; have := Nat.mul_le_mul_right L (show 1 ≤ n - 1 by omega); simp at this; omega
    have hxN : (shiftV ρP L).o (r + L) = fsD (ρ.o (r + L)) ζ := by
      show ρP.o (r + L - L) = _; rw [show r + L - L = r by omega, hox]; exact hPr
    have hagree : ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
        (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
          upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) →
        (glueZ M (r + L) ρ (shiftV ρP L) (fun _ => ζ)).v g = ρP.v g := by
      intro g hg a ha hr
      rw [glueZ_v_lt ρ _ _ (by omega) (hnd n hn g hg a ha hr)]
      exact hPv g hg a ha hr
    have hRN := rk_N_t1 hlen hL hA hd0e hn hpath hx2 (hxnb n hn) hz2 (hiu n hn) (hiux n hn) (hnd n hn)
      hRM hRP
    have hCN := cons_of_rk hRN
    set σ := rhsIt (TRIO.gexp M r L d0 0 n) (rkBound (TRIO.gexp M r L d0 0 n)
      (rkN M (r + L) L rkM rkP (rkBound M rkM) (rkBound M rkM + rkBound (TRIO.gexp M r L d0 0 (n - 1)) rkP)))
      with hσ
    have hE := WfQnH5.t1_E1B hlen hL hA hd0e hn hpath hx2 (hxnb n hn) (hiu n hn) (hiux n hn) hRM (hB n)
      (hndN n hn) hz2 hC hG hCP hagree hCN hRN hrot hcb hμr hbr hS hHx hxN (hO n hn) (hV n hn)
    obtain ⟨hSeedB, hVSN, hHard, hAbsW⟩ := hRes n hn ρP σ hCP hGP hPr hCN hE.1 hE.2
    have hok : ∀ t, isOT t = true → HoleT μ br vr t → isOT (fsD t ζ) = true ∧ fsD t ζ < t :=
      fun t hot hH => hok_of_holeT hrot hcb hμ hS hot hH (n - 2)
    have hOTD : ∀ b j, j < r + L → DepX M (r + L) b j → isOT (fsD (valB ρ b j) ζ) = true := by
      intro b j hj hd
      apply (hok _ _ (hHole b j hd hj)).1
      cases b
      · exact hG.ot_v j (by omega)
      · exact hG.ot_o j (by omega)
    have hOTout : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L d0 0 n).length → isOT (valB σ b j) = true := by
      intro b j hj hjN
      cases b
      · show isOT (σ.v j) = true
        rw [hE.2 j hjN (fun h => by omega), glueZ_v_ge _ _ _ hj]
        exact hGP.ot_v _ (by rw [hlP]; rw [hlN] at hjN; omega)
      · show isOT (σ.o j) = true
        rw [hE.1 j hjN (fun h => by omega), glueZ_o_ge _ _ _ hj]
        exact hGP.ot_o _ (by rw [hlP]; rw [hlN] at hjN; omega)
    have hEng := WfQnA3.engine_t1B hlen hL hd0e hn hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hqr hq (hB n) hC hG hCN hRM
      hF hFO hVS hTD hKD hE.1 hE.2 hOTD hOTout hSeedB hVSN hHard hAbsW
    have hleD : ∀ c, c < r + L → DepX M (r + L) true c → fsD (ρ.o c) ζ ≤ ρ.o c ∧ fsD (ρ.o c) ζ ≠ z := by
      intro c hc hd
      have hH : HoleT μ br vr (ρ.o c) := by simpa only [valB, cond_true] using hHole true c hd hc
      have hk := hok _ (hG.ot_o c (by omega)) hH
      refine ⟨hk.2.le, single_ne_z ?_⟩
      exact single_fsD (o_psi_form hC (by omega)) (holeT_not_succ hH)
        (fun s y he hy => not_succ_arg_of_holeT hy (by rw [← he]; exact hH)) (hgS (n - 2)) hk.1
    have hlex : ρP.o r ≤ ρ.o (r + L) ∧ ρP.o r ≠ z := by rw [hPr]; exact hgam (n - 2)
    have hGN := WfQnA7.good3_N_t1B hlen hL hA hd0e hn hpath hx2 (hxnb n hn) hz2 (hiu n hn) (hiux n hn) (hB n)
      hC hG hCN hGP hOS hE.1 hE.2 hOTD hleD hEng hlex
    refine ⟨σ, _, hCN, hRN, hGN, hPsB n hn ρP σ hCP hGP hPP hCN hGN hE.1 hE.2, ?_, ?_, ?_, ?_⟩
    · -- the value at `r`
      rw [hE.1 r (by omega) (fun h => hrB n hn h.2), glueZ_o_dep ρ _ _ (by omega) hrD, hro,
        fsD_here hbr hcb, ← hμr]
      rw [show n - 1 = (n - 2) + 1 by omega]; rfl
    · intro g hg hd
      rw [hE.2 g (by omega) (fun h => hd (DepXB.sub (hB n) h.2))]
      exact glueZ_v_lt ρ _ _ hg hd
    · intro g hg
      by_cases hd : DepX M (r + L) false g
      · by_cases hb : DepXB M (B n) false g
        · have hlt : σ.v g < ρ.v g := (hEng false g hb hg).1.1
          exact le_of_lt hlt
        · rw [hE.2 g (by omega) (fun h => hb h.2), glueZ_v_dep ρ _ _ hg hd]
          have hH : HoleT μ br vr (ρ.v g) := hHole false g hd hg
          exact le_of_lt (hok _ (hG.ot_v g (by omega)) hH).2
      · rw [hE.2 g (by omega) (fun h => hd (DepXB.sub (hB n) h.2)), glueZ_v_lt ρ _ _ hg hd]
    · -- the root
      have hRx : Rt < r + L := by
        rcases Nat.eq_or_lt_of_le hRA.le with h | h
        · exfalso
          have h1' : entry M 0 (r + L) ≠ 0 := by
            have := anc0_interval hA (r + L) (by omega) (Nat.le_refl _); omega
          have hR0e : entry M 0 Rt = 0 := by unfold entry; unfold col at hR0c; rw [hR0c]; rfl
          rw [h] at hR0e; exact h1' hR0e
        · exact h
      have hRt : HoleT μ br vr (ρ.o Rt) := by simpa only [valB, cond_true] using hHole true Rt hRd hRx
      have hlt := (hok _ (hG.ot_o Rt (by omega)) hRt).2
      exact WfQnL7.root_N_E3 (Z := fun _ => ζ) hlen hL hA hd0e hn hRA hR0c hRlast hRd hsM hpM (hB n) hE.1
        (hsR (n - 2)) hlt
        (fun hb => WfQnH8.e3_root hCN hRx hxNl.le
          (fun b i hD hi => hEng b i (WfQnH8.depS_iff.mp hD) hi) hb)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact step 2 (le_refl _) ρ1 rk1 hC1 hR1 hG1 hP1 hr1 (fun g hg a ha hr => hPv1 g hg a (by omega) hr)
  | succ n hn ih =>
    obtain ⟨ρP, rkP, hCP, hRP, hGP, hPP, hPr, hPd, _⟩ := ih
    apply step (n + 1) (by omega) ρP rkP (by simpa using hCP) (by simpa using hRP) (by simpa using hGP)
      (by simpa using hPP)
      (by rw [show n + 1 - 2 = n - 1 by omega]; exact hPr)
    intro g hg a ha hr
    exact (hPd g (by omega) (hnd (n + 1) (by omega) g hg a ha hr)).symm

end

section
open T Ytosk Ytosk.WfQnE3 Ytosk.WfQnA9
variable {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hA : Anc0 M r (r + L)) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
include hlen hL hA hd0e

theorem t1_mainBm (hpath : ∀ s, Anc0 M r s → Anc0 M s (r + L) → s ≠ r → s ≠ r + L →
      entry M 1 r < entry M 1 s) (hx2 : entry M 2 (r + L) = 0)
    (hxnb : ∀ n, 2 ≤ n → ∀ c, par M 0 (r + L) = some c →
      col (TRIO.gexp M r L d0 0 n) (r + L) ≠ bump (TRIO.gexp M r L d0 0 n) c)
    (hz2 : entry M 2 r ≤ 1)
    (hiu : ∀ n, 2 ≤ n → ∀ c, c < r + L → isUpg (TRIO.gexp M r L d0 0 n) c = isUpg M c)
    (hiux : ∀ n, 2 ≤ n → isUpg (TRIO.gexp M r L d0 0 n) (r + L) = false)
    (hnd : ∀ n, 2 ≤ n → ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → ¬ DepX M (r + L) false g)
    (hqr : par M 0 (r + L) ≠ some r)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (h1 : par M 1 (r + L) = some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ)
    (hTD : BumpTermDec M ρ) (hKD : BumpKidsDec M ρ)
    {μ br vr seed : T}
    (hrot : isOT (psi vr br z) = true) (hcb : cof br = .big μ) (hμr : μ = vr) (hbr : br ≠ z)
    (hS : ∀ a', ¬ lt vr a' = true → isOT (psi a' br z) = true → SeedOK a' br μ seed)
    (hseed : ∃ σ, seed = psi μ σ z)
    (hoxv : ρ.o (r + L) = psi (succ μ) z z)
    (hro : ρ.o r = psi vr br z) (hrD : DepX M (r + L) true r)
    (hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt μ (ρ.v i) = true)
    (hOS : ∀ i, i < r + L → DepX M (r + L) true i → OShape M (r + L) i)
    {B : Nat → Nat → Prop} (hB : ∀ n i, B n i → DepX M (r + L) false i)
    (hrB : ∀ n, 2 ≤ n → ¬ DepXB M (B n) true r)
    (hV : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) false i → ¬ DepXB M (B n) false i →
      VLocal M (r + L) ρ (gamS μ br seed (n - 2)) μ i)
    (hTPL : ∀ n, 2 ≤ n → WfQnH3.TPLB M (r + L) ρ (B n) μ (gamS μ br seed (n - 2)))
    (hbrl : last br ≠ psi (succ μ) z z)
    (hndN : ∀ n, 2 ≤ n → ∀ a, a < (n - 1) * L → ∀ g, g < r + L →
      (par (TRIO.gexp M r L d0 0 n) 1 (r + L + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 n) (r + L + a) = some g) → ¬ DepX M (r + L) false g)
    (hS2 : ∀ i k, i ≤ r → DepX M (r + L) false i → entry M 2 i = 0 → upg M i = some k → k ≤ r)
    (hS3 : ∀ i j k, i ≤ r → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepX M (r + L) true k → k ≤ r)
    (hW : ∀ m i L' c R, i < r + L → DepX M (r + L) true i → children M i = L' ++ c :: R → Counted M i c →
      DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → lt (preState M ρ i L') y = true →
      lt (psi (ρ.v i) z z) (psi s y z) = true →
      lt (preState M ρ i L') (fsD y (gamS μ br seed m)) = true)
    {Rt : Nat} (hRA : Anc0 M Rt (r + L))
    (hR0c : col M Rt = (0, 0, 0)) (hRlast : ∀ j, Rt < j → j ≤ r + L → entry M 0 j ≠ 0)
    (hRd : DepX M (r + L) true Rt)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    {ρ1 : Valn} {rk1 : Bool → Nat → Nat}
    (hC1 : Cons (TRIO.gexp M r L d0 0 1) ρ1) (hR1 : Rk (TRIO.gexp M r L d0 0 1) rk1)
    (hr1 : ρ1.o r = seed)
    (hPv1 : ∀ g, g ≤ r → ∀ a, a < L →
      (par (TRIO.gexp M r L d0 0 1) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 1) (r + a) = some g) → ρ.v g = ρ1.v g)
    (hG1 : Good3 (TRIO.gexp M r L d0 0 1) ρ1)
    (hRes : WfQnA8.ResT1B M r L d0 ρ μ br seed B)
    (Pn : Mat → Valn → Prop) (hP1 : Pn (TRIO.gexp M r L d0 0 1) ρ1) (hPsB : WfQnA8.StepT1B Pn M r L d0 ρ μ br seed B) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ ρN.o r = gamS μ br seed (n - 1) ∧
      (∀ g, g < r + L → ¬ DepX M (r + L) false g → ρN.v g = ρ.v g) ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  have hx : r + L + 1 = M.length := hlen
  have hrx : r < r + L := by omega
  have hμot : isOT μ = true := isOT_cof_mu (isOT_arg hrot) hcb
  have hHx : HoleT μ br vr (ρ.o (r + L)) := Or.inl (by rw [hoxv]; exact cof_omega_succ μ)
  have hox : ∀ ζ, fsD (ρ.o (r + L)) ζ = ζ := fun ζ => by
    rw [hoxv]; exact fsD_leaf (isSucc_succ μ) (succ_ne_z μ)
  have hμ : ¬ lt μ vr = true := by rw [hμr]; exact lt_irrefl' _
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hH0 := WfQnH3.hole0 hx hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hoxv hF1 hOS
    hS2 hS3
  have hζ : ∀ m, ∃ X, gamS μ br seed m = psi μ X z := by
    intro m
    cases m with
    | zero => exact hseed
    | succ k => exact ⟨_, rfl⟩
  have hO : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) true i → ¬ DepXB M (B n) true i →
      OLocal M (r + L) ρ (gamS μ br seed (n - 2)) μ vr br i := fun n hn =>
    WfQnH3.olocal_t1B hx hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hoxv hF1
      hOS hS2 hS3 hqr (hTPL n hn) hbrl (hζ _)
      (fun t hot hH => (hok_of_holeT hrot hcb hμ hS hot hH (n - 2)).1) (hW (n - 2))
  have hRx : Rt < r + L := by
    rcases Nat.eq_or_lt_of_le hRA.le with h | h
    · exfalso
      have h1' : entry M 0 (r + L) ≠ 0 := by
        have := anc0_interval hA (r + L) (by omega) (Nat.le_refl _); omega
      have hR0e : entry M 0 Rt = 0 := by unfold entry; unfold col at hR0c; rw [hR0c]; rfl
      rw [h] at hR0e; exact h1' hR0e
    · exact h
  have hHole : ∀ b i, DepX M (r + L) b i → i < r + L → HoleT μ br vr (valB ρ b i) :=
    fun b i hd hi => (hH0 b i hd (Or.inl hi)).1
  have hsR : ∀ m, Single (fsD (ρ.o Rt) (gamS μ br seed m)) := by
    intro m
    have hHR : HoleT μ br vr (ρ.o Rt) := by simpa only [valB, cond_true] using hHole true Rt hRd hRx
    obtain ⟨X, hX⟩ := hζ m
    exact single_fsD (o_psi_form hC (by omega)) (holeT_not_succ hHR)
      (fun s y he hy => not_succ_arg_of_holeT hy (by rw [← he]; exact hHR)) ⟨μ, X, hX⟩
      (hok_of_holeT hrot hcb hμ hS (hG.ot_o Rt (by omega)) hHR m).1
  exact t1_chainBm hlen hL hA hd0e hpath hx2 hxnb hz2 hiu hiux hnd hndN hR0 hZ2 hSD hZ1 hUAT hUAB h1 hqr
    hC hG hRM hF hFO hVS hTD hKD hrot hcb hμr hbr hS hHx hox hro hrD hB hrB hO hV hHole hRA hR0c hRlast hRd
    hsM hpM hsR hC1 hR1 hr1 hPv1 hOS
    (fun m => ⟨by rw [hoxv]; exact (gamS_lt_om hrot hcb hμ (hS vr (lt_irrefl' vr) hrot) m).le,
      by obtain ⟨X, hX⟩ := hζ m; rw [hX]; simp⟩)
    (fun m => by obtain ⟨X, hX⟩ := hζ m; exact ⟨μ, X, hX⟩) hG1 hRes Pn hP1 hPsB
end

section
open T Ytosk Ytosk.WfQnE3 Ytosk.WfQnA10
variable {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hA : Anc0 M r (r + L)) (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
include hlen hL hA hd0e

theorem t1_main2Bm (hpath : ∀ s, Anc0 M r s → Anc0 M s (r + L) → s ≠ r → s ≠ r + L →
      entry M 1 r < entry M 1 s) (hx2 : entry M 2 (r + L) = 0)
    (hxnb : ∀ n, 2 ≤ n → ∀ c, par M 0 (r + L) = some c →
      col (TRIO.gexp M r L d0 0 n) (r + L) ≠ bump (TRIO.gexp M r L d0 0 n) c)
    (hz2 : entry M 2 r ≤ 1)
    (hiu : ∀ n, 2 ≤ n → ∀ c, c < r + L → isUpg (TRIO.gexp M r L d0 0 n) c = isUpg M c)
    (hiux : ∀ n, 2 ≤ n → isUpg (TRIO.gexp M r L d0 0 n) (r + L) = false)
    (hnd : ∀ n, 2 ≤ n → ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → ¬ DepX M (r + L) false g)
    (hqr : par M 0 (r + L) ≠ some r)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (h1 : par M 1 (r + L) = some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ)
    (hTD : BumpTermDec M ρ) (hKD : BumpKidsDec M ρ)
    {μ br vr : T}
    (hrot : isOT (psi vr br z) = true) (hcb : cof br = .big μ) (hμr : μ = vr) (hbr : br ≠ z)
    (hoxv : ρ.o (r + L) = psi (succ μ) z z)
    (hro : ρ.o r = psi vr br z) (hrD : DepX M (r + L) true r)
    (hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt μ (ρ.v i) = true)
    (hOS : ∀ i, i < r + L → DepX M (r + L) true i → OShape M (r + L) i)
    -- the base: the evaluation of `M.take x`
    (hcnt : ∀ i c, i < r + L → c ∈ children (M.take (r + L)) i → Counted (M.take (r + L)) i c →
      Counted M i c)
    (hv1 : (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).v r = vr)
    (hs1ot : isOT ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) = true)
    (hs1lhd : Lhd z ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) (ρ.o r))
    (hPv1 : ∀ g, g ≤ r → ∀ a, a < L →
      (par (TRIO.gexp M r L d0 0 1) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 1) (r + a) = some g) →
      ρ.v g = (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).v g)
    {B : Nat → Nat → Prop} (hB : ∀ n i, B n i → DepX M (r + L) false i)
    (hrB : ∀ n, 2 ≤ n → ¬ DepXB M (B n) true r)
    (hV : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) false i → ¬ DepXB M (B n) false i →
      VLocal M (r + L) ρ (gamS μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) (n - 2)) μ i)
    (hTPL : ∀ n, 2 ≤ n → WfQnH3.TPLB M (r + L) ρ (B n) μ (gamS μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) (n - 2)))
    (hbrl : last br ≠ psi (succ μ) z z)
    (hndN : ∀ n, 2 ≤ n → ∀ a, a < (n - 1) * L → ∀ g, g < r + L →
      (par (TRIO.gexp M r L d0 0 n) 1 (r + L + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 n) (r + L + a) = some g) → ¬ DepX M (r + L) false g)
    (hS2 : ∀ i k, i ≤ r → DepX M (r + L) false i → entry M 2 i = 0 → upg M i = some k → k ≤ r)
    (hS3 : ∀ i j k, i ≤ r → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepX M (r + L) true k → k ≤ r)
    (hW : ∀ m i L' c R, i < r + L → DepX M (r + L) true i → children M i = L' ++ c :: R → Counted M i c →
      DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → lt (preState M ρ i L') y = true →
      lt (psi (ρ.v i) z z) (psi s y z) = true →
      lt (preState M ρ i L')
        (fsD y (gamS μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) m)) = true)
    {Rt : Nat} (hRA : Anc0 M Rt (r + L))
    (hR0c : col M Rt = (0, 0, 0)) (hRlast : ∀ j, Rt < j → j ≤ r + L → entry M 0 j ≠ 0)
    (hRd : DepX M (r + L) true Rt)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hG1 : Good3 (M.take (r + L)) (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)))
    (hRes : WfQnA8.ResT1B M r L d0 ρ μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) B)
    (Pn : Mat → Valn → Prop) (hP1 : Pn (M.take (r + L)) (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)))
    (hPsB : WfQnA8.StepT1B Pn M r L d0 ρ μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) B) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  set M1 := M.take (r + L) with hM1
  set ρ1 := rhsIt M1 (rkBound M1 rkM) with hρ1
  have hR1 : Rk M1 rkM := rk_take (by omega) hRM hcnt
  have hC1 : Cons M1 ρ1 := cons_of_rk hR1
  have hg1 : TRIO.gexp M r L d0 0 1 = M1 := gexp_one_eq hlen
  have hrM1 : r < M1.length := by rw [hM1, List.length_take]; omega
  -- the seed
  obtain ⟨σ, hs1⟩ := o_psi_sub hC1 hrM1
  have hvot : isOT vr = true := isOT_sub hrot
  rw [hv1, sf_ot hvot, ← hμr] at hs1
  -- the seed condition
  have hro' : ρ.o r = psi μ br z := by rw [hro, hμr]
  have hlhd : Lhd z (psi μ σ z) (psi μ br z) := by rw [← hs1, ← hro']; exact hs1lhd
  have hσb : σ < br := by
    have := hlhd.1; rw [psi_lt_psi_z_iff] at this
    rcases this with h | ⟨_, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  have hsot : isOT (psi μ σ z) = true := by rw [← hs1]; exact hs1ot
  have hrot' : isOT (psi μ br z) = true := by rw [hμr]; exact hrot
  have hμ' : ¬ lt μ μ = true := lt_irrefl' μ
  have hS : ∀ a', ¬ lt vr a' = true → isOT (psi a' br z) = true → SeedOK a' br μ (ρ1.o r) := by
    intro a' ha' hot'
    rw [hs1]
    exact seedOK_of_lhd_top hot' hcb (by rw [hμr]; exact ha') hsot hσb hlhd
  intro n hn
  obtain ⟨ρN, rkN, hCN, hRN, hGN, hPN, _, _, hmono, hot, hlt⟩ :=
    t1_mainBm hlen hL hA hd0e hpath hx2 hxnb hz2 hiu hiux hnd hqr hR0 hZ2 hSD hZ1 hUAT hUAB h1 hC hG hRM
      hF hFO hVS hTD hKD hrot hcb hμr hbr hS ⟨σ, hs1⟩ hoxv hro hrD hF1 hOS hB hrB hV hTPL hbrl hndN hS2 hS3 hW
      hRA hR0c hRlast hRd hsM hpM
      (ρ1 := ρ1) (rk1 := rkM) (by rw [hg1]; exact hC1) (by rw [hg1]; exact hR1) rfl
      (fun g hg a ha h => hPv1 g hg a ha h) (by rw [hg1]; exact hG1) hRes Pn (by rw [hg1]; exact hP1) hPsB n hn
  exact ⟨ρN, rkN, hCN, hRN, hGN, hPN, hmono, hot, hlt⟩

end

section
open T Ytosk Ytosk.WfQnE3 Ytosk.WfQnA11

theorem t1_main_structBm {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (hR12 : R12 M) (hBE : BumpE2 M) (hR01 : R01 M) (h00 : entry M 0 0 = 0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hVS : VSmallF M ρ)
    (hTD : BumpTermDec M ρ) (hKD : BumpKidsDec M ρ)
    {μ br vr : T}
    (hrot : isOT (psi vr br z) = true) (hcb : cof br = .big μ) (hμr : μ = vr) (hbr : br ≠ z)
    (hoxv : ρ.o (r + L) = psi (succ μ) z z) (hro : ρ.o r = psi vr br z)
    (hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt μ (ρ.v i) = true)
    (hv1 : (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).v r = vr)
    (hs1ot : isOT ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) = true)
    (hs1lhd : Lhd z ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) (ρ.o r))
    (hPv1 : ∀ g, g ≤ r → ∀ a, a < L →
      (par (TRIO.gexp M r L d0 0 1) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 1) (r + a) = some g) →
      ρ.v g = (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).v g)
    {B : Nat → Nat → Prop} (hB : ∀ n i, B n i → DepX M (r + L) false i)
    (hrB : ∀ n, 2 ≤ n → ¬ DepXB M (B n) true r)
    (hV : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) false i → ¬ DepXB M (B n) false i →
      VLocal M (r + L) ρ (gamS μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) (n - 2)) μ i)
    (hTPL : ∀ n, 2 ≤ n → WfQnH3.TPLB M (r + L) ρ (B n) μ (gamS μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) (n - 2)))
    (hbrl : last br ≠ psi (succ μ) z z)
    (hW : ∀ m i L' c R, i < r + L → DepX M (r + L) true i → children M i = L' ++ c :: R → Counted M i c →
      DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → lt (preState M ρ i L') y = true →
      lt (psi (ρ.v i) z z) (psi s y z) = true →
      lt (preState M ρ i L')
        (fsD y (gamS μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) m)) = true)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hG1 : Good3 (M.take (r + L)) (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)))
    (hRes : WfQnA8.ResT1B M r L d0 ρ μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) B)
    (Pn : Mat → Valn → Prop) (hP1 : Pn (M.take (r + L)) (rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)))
    (hPsB : WfQnA8.StepT1B Pn M r L d0 ρ μ br ((rhsIt (M.take (r + L)) (rkBound (M.take (r + L)) rkM)).o r) B) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r ≠ r + L := by omega
  obtain ⟨q, hq⟩ := par0_of_anc hA hrx
  have hpath := hpath_of_par1 h1 hA hrx
  obtain ⟨Rt, hRA, hRt0, hRlast⟩ := root_t1 hR01 hR12 h00 (r + L)
  have hnd := hnd_t1 hlen hL hA hd0e hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2
  exact t1_main2Bm hlen hL hA hd0e hpath hx2
    (hxnb_t1 hlen hL hA hd0e hZ2 hZ1 h1) (hZ2 r)
    (fun n hn => hiu_t1 hlen hL hA hd0e hpath hx2 (hZ2 r) hn)
    (fun n hn => hiux_t1 hlen hL hA hd0e hpath hx2 (hZ2 r) hn)
    hnd hqr hR0 hZ2 hSD hZ1 hUAT hUAB h1 hC hG hRM hF hFO hVS hTD hKD hrot hcb hμr hbr hoxv hro
    (dep_anc_x hUAT hZ2 hR12 hBE hlen hx2 hA) hF1
    (hOS_t1 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq)
    (hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT) hv1 hs1ot hs1lhd hPv1 hB hrB hV hTPL hbrl
    (fun n hn => WfQnH1.hndN_of_hnd' hlen hL hA hd0e hn hpath (hZ2 r) (hnd n hn))
    (hS2_t1 hR0 hA hrx) (hS3_t1 h1 hA hrx hlen hR0 hZ2 hSD hZ1) hW
    hRA hRt0 hRlast (dep_anc_x hUAT hZ2 hR12 hBE hlen hx2 hRA) hsM hpM hG1 hRes Pn hP1 hPsB

end

section
open T Ytosk Ytosk.WfQnE3 Ytosk.WfQnA12

theorem t1_main_dropG2Bm {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (hR12 : R12 M) (hBE : BumpE2 M) (hR01 : R01 M) (h00 : entry M 0 0 = 0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ)
    -- the remaining hypotheses of the drop lemma
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rkM) i ∧ PV2 M ρ (drop1 M (r + L) rkM) i)
    (hne : (drop1 M (r + L) rkM).o r ≠ ρ.o r)
    {μ br vr : T}
    (hcb : cof br = .big μ) (hμr : μ = vr) (hbr : br ≠ z) (hro : ρ.o r = psi vr br z)
    (hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt μ (ρ.v i) = true)
    {B : Nat → Nat → Prop} (hB : ∀ n i, B n i → DepX M (r + L) false i)
    (hrB : ∀ n, 2 ≤ n → ¬ DepXB M (B n) true r)
    (hV : ∀ n, 2 ≤ n → ∀ i, i < r + L → DepX M (r + L) false i → ¬ DepXB M (B n) false i →
      VLocal M (r + L) ρ (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2)) μ i)
    (hTPL : ∀ n, 2 ≤ n → WfQnH3.TPLB M (r + L) ρ (B n) μ (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2)))
    (hbrl : last br ≠ psi (succ μ) z z)
    (hW : ∀ m i L' c R, i < r + L → DepX M (r + L) true i → children M i = L' ++ c :: R → Counted M i c →
      DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → lt (preState M ρ i L') y = true →
      lt (psi (ρ.v i) z z) (psi s y z) = true →
      lt (preState M ρ i L') (fsD y (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hG1 : Good3 (M.take (r + L)) (drop1 M (r + L) rkM))
    (hRes : WfQnA8.ResT1B M r L d0 ρ μ br ((drop1 M (r + L) rkM).o r) B)
    (Pn : Mat → Valn → Prop) (hP1 : Pn (M.take (r + L)) (drop1 M (r + L) rkM))
    (hPsB : WfQnA8.StepT1B Pn M r L d0 ρ μ br ((drop1 M (r + L) rkM).o r) B) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r ≠ r + L := by omega
  have hr : r < r + L := by omega
  have hcnt := hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT
  have hRk1 : Rk (M.take (r + L)) rkM := rk_take (by omega) hRM hcnt
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rkM) := cons_of_rk hRk1
  have hpath := hpath_of_par1 h1 hA hrx
  have hv : (drop1 M (r + L) rkM).v r = ρ.v r :=
    base_v_r hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hA hrx hqr hpath
  have hrM : r < M.length := by omega
  have hvr : ρ.v r = vr := by
    obtain ⟨y0, hy0⟩ := o_psi_sub hC hrM
    rw [hro] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (hG.ot_v r hrM)]
  have hrot : isOT (psi vr br z) = true := by rw [← hro]; exact hG.ot_o r hrM
  have hoxv : ρ.o (r + L) = psi (succ μ) z z := by
    rw [o_last_t1 hlen hC hG h1 (by have := par1_entry_lt h1; omega) hx2, hvr, hμr]
  obtain ⟨hlhd, hot⟩ := base_seed hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hr (hdrop r hr).1 hv hne
  apply t1_main_structBm hlen hL hd0e hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE hR01 h00 h1 hx2 hqr hC hG hRM
    hF hFO hVS hTD hKD hrot hcb hμr hbr hoxv hro hF1 (by rw [← hvr]; exact hv) hot hlhd _ hB hrB hV hTPL hbrl
    hW hsM hpM hG1 hRes Pn hP1 hPsB
  intro g hg a ha h
  rw [gexp_one_eq hlen] at h
  exact base_v_read hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hg ha h

end

section
open T Ytosk Ytosk.WfQnE3 Ytosk.WfBad Ytosk.WfQnE2 Ytosk.WfQnA18

theorem t1_main_vlocSX3m {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
    (hR12 : R12 M) (hBE : BumpE2 M) (hR01 : R01 M) (h00 : entry M 0 0 = 0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {ρ : Valn} {rkM : Bool → Nat → Nat}
    (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
    (hVS : VSmallF M ρ) (hF : FrameClosed M ρ) (hFO : FrameOT M ρ) (hPH : PH3cG M ρ)
    (hLeafS : ∀ i (Lc : List Nat) (c : Nat) (R : List Nat), i < r + L → DepX M (r + L) true i →
      CL M i = Lc ++ c :: R → DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → stB ρ i Lc ≠ z →
      lt (stB ρ i Lc) y = true → lt (psi (ρ.v i) z z) (psi s y z) = true →
      (split y (psi (succ s) z z)).2 = z → OHole y →
      ∀ k, CPairG s (stB ρ i Lc) y s k → isSucc k = false → OHole k → s < k →
        s < fsD k ((drop1 M (r + L) rkM).o r))
(hTPLX : TPLoSX M ρ rkM) (hADX : AbsDSX M ρ rkM) (hAUS : AbsUS M ρ rkM)
    (hKD : BumpKidsDec M ρ) (hTD : BumpTermDec M ρ) (hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rkM) i ∧ PV2 M ρ (drop1 M (r + L) rkM) i)
    (hne : (drop1 M (r + L) rkM).o r ≠ ρ.o r)
    {μ br vr : T} (hμr : μ = vr) (hro : ρ.o r = psi vr br z)
    (hsM : ∀ i ∈ roots M, Single (ρ.o i)) (hpM : ((roots M).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hG1 : Good3 (M.take (r + L)) (drop1 M (r + L) rkM))
    -- the residuals of the bad closure
    (hin : ∀ m, WfQnH3.TPLoSXIn M ρ r μ (gamS μ br ((drop1 M (r + L) rkM).o r) m))
    (hVlt : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r)
    (hBr : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i → i < r)
    (hKr : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k)
    (hRwin : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS μ br ((drop1 M (r + L) rkM).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r))
    (hRest : WfQnA15.ResT1Bv M r L d0 ρ μ br ((drop1 M (r + L) rkM).o r)
      (fun n => BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2))))
    (Pn : Mat → Valn → Prop) (hP1 : Pn (M.take (r + L)) (drop1 M (r + L) rkM))
    (hPsB : WfQnA8.StepT1B Pn M r L d0 ρ μ br ((drop1 M (r + L) rkM).o r)
      (fun n => BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2)))) :
    ∀ n, 2 ≤ n → ∃ ρN rkN, Cons (TRIO.gexp M r L d0 0 n) ρN ∧ Rk (TRIO.gexp M r L d0 0 n) rkN ∧
      Good3 (TRIO.gexp M r L d0 0 n) ρN ∧ Pn (TRIO.gexp M r L d0 0 n) ρN ∧ (∀ g, g < r + L → ρN.v g ≤ ρ.v g) ∧
      isOT (root (TRIO.gexp M r L d0 0 n) ρN) = true ∧ root (TRIO.gexp M r L d0 0 n) ρN < root M ρ := by
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := by omega
  have hrM : r < M.length := by omega
  have hvr : ρ.v r = vr := by
    obtain ⟨y0, hy0⟩ := o_psi_sub hC hrM
    rw [hro] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (hG.ot_v r hrM)]
  have hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt μ (ρ.v i) = true := by
    intro i h2 h3 h4 h5
    rw [hμr, ← hvr]
    exact hF1_t1 hlen hR0 hZ2 hSD hZ1 hUAT hUAB h1 hC hG hRM i h2 h3 h4 h5
  have hox : ρ.o (r + L) = psi (succ μ) z z := by
    rw [o_last_t1 hlen hC hG h1 (by have := par1_entry_lt h1; omega) hx2, hvr, hμr]
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hOS := hOS_t1 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq
  -- the base `M.take x`
  have hcnt := hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT
  have hRk1 : Rk (M.take (r + L)) rkM := rk_take (by omega) hRM hcnt
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rkM) := cons_of_rk hRk1
  have hpath := hpath_of_par1 h1 hA (by omega)
  have hv1r : (drop1 M (r + L) rkM).v r = ρ.v r :=
    base_v_r hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hA (by omega) hqr hpath
  have hv1 : (drop1 M (r + L) rkM).v r = μ := by rw [hv1r, hvr, hμr]
  have hotv : ∀ i, i < r + L → isOT ((drop1 M (r + L) rkM).v i) = true :=
    fun i hi => (hdrop i hi).2.2
  have hoto : ∀ i, i < r + L → isOT ((drop1 M (r + L) rkM).o i) = true :=
    fun i hi => (hdrop i hi).1.2.1
  -- the seed
  obtain ⟨σ, hs, hσz, hσge⟩ := seed_arg_ge hlen hR0 hZ2 hSD hZ1 hUAB h1 hqr hC1 hRk1 hotv hoto hv1
  have hsot : isOT (psi μ σ z) = true := by rw [← hs]; exact hoto r hrx
  obtain ⟨hseedΩ, hseedfix⟩ := seed_fix hsot hσz hσge
  rw [← hs] at hseedΩ hseedfix
  -- `b_r`
  have hcof0 := t1_cof0 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hox hF1 hOS
  have hcof : ∀ b i, DepX M (r + L) b i → r < i → (i < r + L ∨ (i = r + L ∧ b = true)) →
      cof (valB ρ b i) = .big μ := fun b i hD hri hp => (hcof0 b i hD hri hp).1
  obtain ⟨hcb, hbr⟩ := hcb_of_cof hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hOS hcof h1 hx2 hqr hR12 hBE hro
  have hbrl := last_br_of_cof hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hOS hcof h1 hx2 hqr hR12 hBE hro
  have hrot : isOT (psi vr br z) = true := by rw [← hro]; exact hG.ot_o r hrM
  have hμ : ¬ lt μ vr = true := by rw [hμr]; exact lt_irrefl' _
  -- the seed condition
  obtain ⟨hlhd0, _⟩ := base_seed hlen hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hrx (hdrop r hrx).1 hv1r hne
  have hlhd : Lhd z (psi μ σ z) (psi μ br z) := by
    rw [← hs]; rw [hro, ← hμr] at hlhd0; exact hlhd0
  have hσb : σ < br := by
    have := hlhd.1; rw [psi_lt_psi_z_iff] at this
    rcases this with h | ⟨_, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  have hS : ∀ a', ¬ lt vr a' = true → isOT (psi a' br z) = true →
      SeedOK a' br μ ((drop1 M (r + L) rkM).o r) := by
    intro a' ha' hot'
    rw [hs]
    exact seedOK_of_lhd_top hot' hcb (by rw [hμr]; exact ha') hsot hσb hlhd
  have hHx : HoleT μ br vr (ρ.o (r + L)) := Or.inl (by rw [hox]; exact cof_omega_succ μ)
  have hS2 := hS2_t1 hR0 hA (by omega)
  have hS3 := hS3_t1 h1 hA (by omega) hlen hR0 hZ2 hSD hZ1
  have hlast : M.length - 1 = r + L := by omega
  have hroμ : ρ.o r = psi μ br z := by simpa only [← hμr] using hro
  have hseedle : ∀ m, (drop1 M (r + L) rkM).o r ≤
      gamS μ br ((drop1 M (r + L) rkM).o r) m := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih => exact le_trans ih (gamS_mono hrot hcb hμ (hS vr (lt_irrefl' _) hrot) m).le
  -- `VLocal` off the closure, at every level
  have hVm : ∀ m i, i < r + L → DepX M (r + L) false i →
      ¬ DepXB M (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m)) false i →
      VLocal M (r + L) ρ (gamS μ br ((drop1 M (r + L) rkM).o r) m) μ i := by
    intro m
    have hζfix := gamS_fix hrot hcb hμ (hS vr (lt_irrefl' _) hrot) hbrl hseedfix hseedΩ m
    have hζΩ := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
    have hok : ∀ t, isOT t = true → HoleT μ br vr t →
        isOT (fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true ∧
        fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m) < t :=
      fun t hot hH => hok_of_holeT hrot hcb hμ hS hot hH m
    have hADζ := WfQnE2.hADζX_of_absDSX hADX (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ
      (by simpa only [hlast] using hseedle m)
    have hAUζ := hAUζ_of_absUS hAUS (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ
      (by simpa only [hlast] using hseedle m)
    have hTPLc := WfQnH3.tplB_of_tpLoSX hTPLX (hin m) (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ (by simpa only [hlast] using hox)
      (by simpa only [hlast] using hseedle m)
    simp only [hlast] at hADζ hAUζ hTPLc
    cases m with
    | zero =>
      exact WfQnH2.vlocal_t1_atXB (X := σ) hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD
        hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3 hTPLc hAUζ hbrl hs hσz hζfix hζΩ hok hADζ rfl
    | succ m =>
      have hne' : gamS μ br ((drop1 M (r + L) rkM).o r) m ≠ z := by
        intro h
        have := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
        rw [h] at this
        exact T.not_lt_z _ (lt_of_lt_of_le (T.z_lt_psi _ _ _) this)
      exact WfQnH2.vlocal_t1_atXB (X := fs br (gamS μ br ((drop1 M (r + L) rkM).o r) m)) hlen hR0 hZ2 hSD
        hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3
        hTPLc hAUζ hbrl rfl (fs_ne_z_big hcb hne') hζfix hζΩ hok hADζ rfl
  have hTPLm : ∀ m, WfQnH3.TPLB M (r + L) ρ (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m)) μ
      (gamS μ br ((drop1 M (r + L) rkM).o r) m) := by
    intro m
    have hTPLc := WfQnH3.tplB_of_tpLoSX hTPLX (hin m) (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ (by simpa only [hlast] using hox)
      (by simpa only [hlast] using hseedle m)
    simpa only [hlast] using hTPLc
  -- (W) from TP1 (no `VLocal`)
  have hseed1 := seed_ge_one hlen hR0 hZ2 hSD hZ1 hUAB h1 hqr hC1 hv1
    (by rw [hμr, ← hvr]; exact hG.ot_v r hrM)
  have hH0 := WfQnH3.hole0 hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hox
    hF1 hOS hS2 hS3
  have hW : ∀ m i L' c R, i < r + L → DepX M (r + L) true i → children M i = L' ++ c :: R → Counted M i c →
      DepX M (r + L) true c → ∀ s y, ρ.o c = psi s y z → lt (preState M ρ i L') y = true →
      lt (psi (ρ.v i) z z) (psi s y z) = true →
      lt (preState M ρ i L') (fsD y (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true := by
    intro m i L' c R hi hdi hch hcnt hdc s y hcv hlt1 hlt2
    have hcM : c ∈ children M i := by rw [hch]; simp
    have hcl := (mem_children hcM).2
    obtain ⟨hHc, _⟩ := hH0 true c hdc (by
      rcases Nat.lt_or_ge c (r + L) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, rfl⟩)
    simp only [valB, cond_true] at hHc
    rw [hcv] at hHc
    have hy : y ≠ z := by
      intro h; rw [h] at hlt1; exact T.not_lt_z _ hlt1
    have hHy := holeT_arg hy hHc hcb
    have hOy := ohole_of_holeT hHy
    have hlev : holeLev y = μ := holeLev_holeT hHy
    have hseedne : (drop1 M (r + L) rkM).o r ≠ z := by
      intro h0; rw [h0] at hseed1
      exact T.not_lt_z _ (lt_of_lt_of_le (T.z_lt_psi _ _ _) hseed1)
    refine persist_of_tp1 hOy (hseedle m) ?_
    classical
    have hiM : i < M.length := by omega
    have hLd : ∀ d ∈ L', d < M.length := fun d hd => (mem_children (show d ∈ children M i by
      rw [hch]; simp [hd])).2
    rw [preState_eq hC hG.toOT hLd] at hlt1 ⊢
    have hCL : CL M i = L'.filter (fun d => decide (Counted M i d)) ++ c ::
        R.filter (fun d => decide (Counted M i d)) := by
      unfold CL; rw [hch, List.filter_append, List.filter_cons, if_pos (by simpa using hcnt)]
    by_cases hB : spArg (ρ.v i) z (sumN ((L'.filter (fun d => decide (Counted M i d))).map ρ.o)) = z
    · rw [hB]
      exact lt_of_le_of_ne (z_le _) (Ne.symm (fsD_ne_z_oh hOy hseedne))
    · refine lt_fsD_of_kindG hseedne hlt1 hOy (hPH i hiM _ c _ hCL s y hcv hB ⟨hlt1, hlt2⟩) ?_
      intro hlo hc
      refine cutNSG_ltG hseedne hc hlt1 hOy ?_ (hLeafS i _ c _ hi hdi hCL hdc s y hcv hB hlt1 hlt2 hlo hOy)
      intro t' k hp hk htk
      refine lt_of_lt_of_le (om_lt_eta ?_) hseed1
      rw [← hlev, cpairG_holeLev hp hk, ← lt_succ_iff, show succ (init k) = app (init k) one from rfl,
        init_app_one hk]
      exact htk
  have hnest : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i →
      ∀ j ∈ children M i, col M j = bump M i → ∀ k ∈ children M j,
        ¬ DepXB M (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m)) true k := fun m =>
    WfQnA17.hnest_of hlen hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hqr hq (fun i h => h.2.1) (hBr m) (hKr m)
  have hrB : ∀ n, 2 ≤ n →
      ¬ DepXB M (BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2))) true r := fun n _ =>
    WfQnA17.hrB_of hlen hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hqr hq (fun i h => h.2.1) (hBr (n - 2))
  have hna : ∀ m i, BadSet M (r + L) ρ r (gamS μ br ((drop1 M (r + L) rkM).o r) m) i →
      WfQnL6.BumpNA M (r + L) ρ (gamS μ br ((drop1 M (r + L) rkM).o r) m) i := by
    intro m i hBi
    obtain ⟨hi, hdi, _, _, h2i, _, _⟩ := id hBi
    have hζfix := gamS_fix hrot hcb hμ (hS vr (lt_irrefl' _) hrot) hbrl hseedfix hseedΩ m
    have hζΩ := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
    have hok : ∀ t, isOT t = true → HoleT μ br vr t →
        isOT (fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m)) = true ∧
        fsD t (gamS μ br ((drop1 M (r + L) rkM).o r) m) < t :=
      fun t hot hH => hok_of_holeT hrot hcb hμ hS hot hH m
    have hTPLc := WfQnH3.tplB_of_tpLoSX hTPLX (hin m) (by simpa only [hlast] using h1)
      (by simpa only [hlast] using hqr) (by simpa only [hlast] using hx2) hroμ (by simpa only [hlast] using hox)
      (by simpa only [hlast] using hseedle m)
    simp only [hlast] at hTPLc
    cases m with
    | zero =>
      exact WfQnA14.bump_naB (X := σ) hlen hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hq hC hG hKD hTD
        hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3 hTPLc hbrl hs hσz hζfix hζΩ hok i hi hdi h2i (hnest 0 i hBi)
    | succ m =>
      have hne' : gamS μ br ((drop1 M (r + L) rkM).o r) m ≠ z := by
        intro h
        have := gamS_ge_omfix (isOT_arg hrot) hcb hbrl hseedΩ m
        rw [h] at this
        exact T.not_lt_z _ (lt_of_lt_of_le (T.z_lt_psi _ _ _) this)
      exact WfQnA14.bump_naB (X := fs br (gamS μ br ((drop1 M (r + L) rkM).o r) m)) hlen hR0 hZ2 hSD
        hZ1 hUAT hUAB hx2 hq hC hG hKD hTD hrx hA hro hcb hμr hbr hHx hF1 hOS hS2 hS3
        hTPLc hbrl rfl (fs_ne_z_big hcb hne') hζfix hζΩ hok i hi hdi h2i (hnest (m + 1) i hBi)
  have hSd : SeedOK μ br μ ((drop1 M (r + L) rkM).o r) := by
    have := hS vr (lt_irrefl' vr) hrot; rwa [← hμr] at this
  have hRes := WfQnA15.resT1B_of (vr := vr) hlen hL hd0e hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 hq hC hG hroμ hcb hSd hox
    hVlt hnest hRwin hna hRest
  exact t1_main_dropG2Bm hlen hL hd0e hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE hR01 h00 h1 hx2 hqr hC hG hRM
    hVS hF hFO hKD hTD hdrop hne hcb hμr hbr hro hF1 (B := fun n => BadSet M (r + L) ρ r
      (gamS μ br ((drop1 M (r + L) rkM).o r) (n - 2)))
    (fun n i h => h.2.1) hrB (fun n _ => hVm (n - 2)) (fun n _ => hTPLm (n - 2)) hbrl hW hsM hpM hG1 hRes
    Pn hP1 hPsB

end

section
open T WfExQ1 WfExQ2 WfQnE3 WfBad Ytosk.V3Main Ytosk.V3Main.SeedPF WfQrL8

theorem stepMono_t1_qn (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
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
    ∀ n, 2 ≤ n → ∀ σ' rkN', Cons (TRIO.gexp M r L d0 0 n) σ' → Rk (TRIO.gexp M r L d0 0 n) rkN' →
      ∀ i, i < r + L → σ'.v i ≤ ρ.v i := by
  have S := C.S
  have I := C.I
  have hQ := hF M ρ rk C.std C.ne C.nonempty C.I C.pre
  have hlast : M.length - 1 = r + L := by omega
  have hLS := hQ.1 r (ρ.v r) br (by rw [hlast]; exact h1) (by rw [hlast]; exact hqr)
    (by rw [hlast]; exact hx2) hro
  rw [hlast] at hLS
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
  intro n hn σ' rkN' hCσ hRσ i hi
  obtain ⟨σ, rkN, hCN, hRN, hGN, hPN, hmono, hot, hltN⟩ :=
    t1_main_vlocSX3m hlen hL hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
      S.r12 S.bumpE2 S.r01 S.e00 h1 hx2 hqr I.cons I.good I.rank I.vs I.fc I.fo I.ph hLS
      hQ.2.1 hQ.2.2.1 hQ.2.2.2 I.kd I.td hdrop (ne_of_lt hlt) rfl hro I.rootS I.rootP I1.good
      hin hVlt hBr hKr hRwin hRest PnV3 ⟨rk, I1⟩ hPsB n hn
  have hAg := agree_of_cons hCN hCσ hRN
  have hlN := len_N (d0 := d0) hlen hn
  rw [← (hAg i (by rw [hlN]; omega)).2]
  exact hmono i hi

end

section
open T Classical WfExQ1 WfExQ2 WfQnE3 WfBad WfExQ10
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **Step monotonicity of `v` at a step of type `t = 1` with `q ≠ r`**, from the residual `HQNInputsV3`. -/
theorem stepMonoV3_t1_qn (hF : HFrameV3) (hQN : Ytosk.V3Main.HQNInputsV3) :
    ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 1 →
      par M 0 (M.length - 1) ≠ par M 1 (M.length - 1) →
      ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i := by
  intro M ρ rk C hz hs hqr n hn σ rkN IN i hi
  obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
  rw [hs] at hr
  have hrx := par_lt M 1 (M.length - 1) r hr
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  have hL0 : 0 < L := by omega
  have hx2 : entry M 2 (r + L) = 0 := by
    unfold TRIO.srow at hs
    split_ifs at hs with he2 he1
    · cases hs
    · show entry M 2 (r + L) = 0
      have : ¬ 0 < entry M 2 (M.length - 1) := he2
      rw [hL] at this; omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp := expand_eq_gexp_t1 M n (by omega) hzT (by rw [hs]; exact hr) hs
  rw [hr] at hqr
  rw [hL] at hexp hr hqr
  simp only [Nat.add_sub_cancel_left] at hexp
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) hr
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
    have := anc0_e0_lt hA (by omega); omega
  obtain ⟨br, hro⟩ := o_psi_sub C.I.cons (show r < M.length from by omega)
  rw [sf_ot (C.I.good.ot_v r (by omega))] at hro
  have F := hQN M ρ rk C r L hlen hL0 hr hx2 hqr br hro
  have hCN := IN.cons
  have hRN := IN.rank
  rw [hexp] at hCN hRN
  exact stepMono_t1_qn hF C hlen hL0 hd0e hr hx2 hqr hro F.inn F.vlt F.before F.kids F.window F.rest F.step
    n hn σ rkN hCN hRN i (by omega)

/-- **The residual `StepMonoSib1N` holds**, from `HQNInputsV3`. -/
theorem stepMonoSib1N_of_qn (hF : HFrameV3) (hQN : Ytosk.V3Main.HQNInputsV3) : StepMonoSib1N := by
  intro M ρ rk C hz hs hq n hn σ rkN IN p u w _ _ _ _ _ _ _ _ _ hwx
  exact stepMonoV3_t1_qn hF hQN M ρ rk C hz hs hq n hn σ rkN IN w hwx

/-- **Step monotonicity of `v` at every step of type `t = 1`.** -/
theorem stepMonoV3_t1 (hF : HFrameV3) (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3) :
    ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 1 →
      ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i := by
  intro M ρ rk C hz hs n hn σ rkN IN i hi
  by_cases hq : par M 0 (M.length - 1) = par M 1 (M.length - 1)
  · exact stepMonoV3_t1_qr hF hQR M ρ rk C hz hs hq n hn σ rkN IN i hi
  · exact stepMonoV3_t1_qn hF hQN M ρ rk C hz hs hq n hn σ rkN IN i hi

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : Ytosk.V3Main.HQRInputsStepV3) (hQN : Ytosk.V3Main.HQNInputsV3)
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
    (hVD : T2AtV3 (fun M _ => T2VRAK VDomN M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals.** -/
theorem hSibColV3_of_others : HSibColV3 :=
  hSibColV3_of_route7 hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (stepMonoSib1N_of_qn hF hQN)

end

end

#print axioms t1_chainBm
#print axioms stepMono_t1_qn
#print axioms stepMonoV3_t1_qn
#print axioms stepMonoSib1N_of_qn
#print axioms stepMonoV3_t1
#print axioms hSibColV3_of_others

end Ytosk.ASib
