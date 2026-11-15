/-
**Step monotonicity of `v` at `t = 1`, case `q = r` (agent Sib, 2026-11-15).**

For `t = 1`, `q = r` the chain (`QRStepChain.qr_chainV3f_step`) returns "off the dependency set `DepX M x false`,
`v_N(g) = v_M(g)`", and the residual interface `QrLocStepV3` gives `DQC η true (ρ.v i) (σ.v i) tS` on the set;
`DQC.toDQ` and `DQ.lt` give `σ.v i < ρ.v i`.  `stepMono_t1_qr` repeats `qr_carrier_stepV3` (`V3QRStepV3.lean`)
with this conclusion.  The residual `StepMonoSib1` is left at the steps of type `t = 1` with `q ≠ r`
(`StepMonoSib1N`).
-/
import Ytosk.V3ASibCopy1

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2 WfQnE3 WfBad WfQrL1 WfQrL5 WfQrL6 WfQrL8 WfQrL9 WfQrL10 WfQrL16 WfQrL18
  WfQrH5 WfQrH6 WfQrH2 WfExQ10
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

theorem stepMono_t1_qr (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hq : par M 0 (r + L) = some r)
    (hUA : UAwRA M ρ (r + L)) (hLoc : QrLocStepV3 M ρ r L d0)
    (hVSF : VSFResQ M r L d0 ρ) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Cons (TRIO.gexp M r L d0 0 n) σ → Rk (TRIO.gexp M r L d0 0 n) rkN →
      ∀ i, i < r + L → σ.v i ≤ ρ.v i := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := by omega
  have hpath := hpath_of_par1 h1 hA (by omega)
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
  have hs1 := qr_seed_lt2 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hq
    I.cons I.good I.rank hdrop
  have h3 : NoBad3 M ρ ∨ r + 2 = M.length := by
    by_cases hb : Bad2 M
    · exact Or.inr (t1qr_bad_xm1 S.r0p S.sibDec S.z1c hb hlen h1 hq hx2)
    · exact Or.inl (noBad3_of_nb2 hb I.cons)
  have hFM := frameMapT1_takeG3 S I.cons I.good I1.cons I1.rank hlen hx2 hdrop
    (fun k W hi hu hv hW => hUA r k W hi hu hv hW) (fun _ => h3)
  have hdep := qr_dep hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hq
  obtain ⟨Rt, hRA, hRt0, hRlast⟩ := root_t1 S.r01 S.r12 S.e00 (r + L)
  have hRd := dep_anc_x S.uat S.z2 S.r12 S.bumpE2 hlen hx2 hRA
  have hOS := hOS_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq
  have hVS : ∀ i, i < r + L → DepX M (r + L) false i → VShape M (r + L) i :=
    fun i hi hd => dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hd
  have hFr := WfExQ3.frameAtN_of_glob hF C.std hlen hL h1 hx2
  rw [show entry M 0 (r + L) - entry M 0 r = d0 from by omega] at hFr
  have hchain :=
    QRStepChain.qr_chainV3f_step hlen hL hA hd0e hpath hx2
      (hxnb_t1 hlen hL hA hd0e S.z2 S.z1c h1) (S.z2 r)
      (fun n hn => hiu_t1 hlen hL hA hd0e hpath hx2 (S.z2 r) hn)
      (fun n hn => hiux_t1 hlen hL hA hd0e hpath hx2 (S.z2 r) hn)
      (hnd_t1 hlen hL hA hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2)
      I.cons I.good I.rank hOS (by have := par1_entry_lt h1; omega) h1 hdep.1
      hRA hRt0 hRlast hRd I.rootS I.rootP (oShapeD_t1 S hlen hx2 hq) hVS
      (fun i A c B hi hd he => preState_ot_of_good I.good (fun d hdA => by
        have hdM : d ∈ children M i := by rw [he]; simp [hdA]
        exact (mem_children hdM).2)) hLoc
      (ρ1 := drop1 M (r + L) rk) (rk1 := rk)
      (by rw [gexp_one_eq hlen]; exact I1.cons)
      (by rw [gexp_one_eq hlen]; exact I1.rank)
      (by rw [gexp_one_eq hlen]; exact I1.good)
      ((hdrop r hrx).2.le)
      (fun g hg a ha h => by
        rw [gexp_one_eq hlen] at h
        exact base_v_read hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good I1.cons I1.rank hg ha h)
      S I hq hVSF hFr (by rw [gexp_one_eq hlen]; exact ⟨rk, I1⟩) hs1
      (by rw [gexp_one_eq hlen]; exact hFM)
  intro n hn σ rkN hCσ hRσ i hi
  obtain ⟨σ0, rk0, hC0, hR0, hG0, hP0, h_or, h_orx, h_ne, hoffv, _, _⟩ := hchain n hn
  have hAg := agree_of_cons hC0 hCσ hR0
  have hlN := len_N (d0 := d0) hlen hn
  by_cases hd : DepX M (r + L) false i
  · have hρP : ∃ ρP : Valn, Cons (TRIO.gexp M r L d0 0 (n - 1)) ρP ∧ ρP.o r < ρ.o (r + L) ∧ ρP.o r ≠ z := by
      by_cases hn3 : 3 ≤ n
      · obtain ⟨ρP, _, hCP, _, _, _, _, h2, h3, _⟩ := hchain (n - 1) (by omega)
        exact ⟨ρP, hCP, h2, h3⟩
      · have hn2 : n = 2 := by omega
        subst hn2
        have hC1 : Cons (TRIO.gexp M r L d0 0 1) (drop1 M (r + L) rk) := by
          rw [gexp_one_eq hlen]; exact I1.cons
        refine ⟨drop1 M (r + L) rk, hC1, ?_, ?_⟩
        · exact lt_trans hs1 (WfQrH5.or_lt_ox I.cons I.good hlen (by have := par1_entry_lt h1; omega) hx2 h1
            (by omega))
        · exact WfQrH5.o_ne_z_of_cons hC1 (by rw [gexp_one_eq hlen, List.length_take]; omega)
    obtain ⟨ρP, hCP, hlt, hne⟩ := hρP
    obtain ⟨_, hvD, _⟩ := hLoc n hn ρP σ hCP hlt hne hCσ
    obtain ⟨η, tS, hDQ⟩ := hvD i hi hd
    exact le_of_lt hDQ.toDQ.lt
  · rw [← (hAg i (by rw [hlN]; omega)).2, hoffv i hi hd]


structure QrInputsStepV3 (M : Mat) (ρ : Valn) (r L d0 : Nat) : Prop where
  ua : UAwRA M ρ (r + L)
  loc : QrLocStepV3 M ρ r L d0
  vsf : VSFResQ M r L d0 ρ

def HQRInputsStepV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) = some r →
      QrInputsStepV3 M ρ r L (entry M 0 (r + L) - entry M 0 r)

/-- **Step monotonicity of `v` at a step of type `t = 1` with `q = r`**, from the residual `HQRInputsStepV3`. -/
theorem stepMonoV3_t1_qr (hF : HFrameV3) (hQR : Ytosk.V3Main.HQRInputsStepV3) :
    ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 1 →
      par M 0 (M.length - 1) = par M 1 (M.length - 1) →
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
  have F := hQR M ρ rk C r L hlen hL0 hr hx2 hqr
  have hCN := IN.cons
  have hRN := IN.rank
  rw [hexp] at hCN hRN
  exact stepMono_t1_qr hF C hlen hL0 hd0e hr hx2 hqr F.ua F.loc F.vsf n hn σ rkN hCN hRN i (by omega)

/-- **`StepMonoSib1` at the steps with `q ≠ r`** (`q = P_0(x)`, `r = P_1(x)`). -/
def StepMonoSib1N : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 1 →
    par M 0 (M.length - 1) ≠ par M 1 (M.length - 1) →
    ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      w < M.length - 1 → σ.v w ≤ ρ.v w

/-- `StepMonoSib1` from its part at `q ≠ r`; the part at `q = r` is `stepMonoV3_t1_qr`. -/
theorem stepMonoSib1_of_N (hF : HFrameV3) (hQR : Ytosk.V3Main.HQRInputsStepV3) (hN : StepMonoSib1N) : StepMonoSib1 := by
  intro M ρ rk C hz hs n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx
  by_cases hq : par M 0 (M.length - 1) = par M 1 (M.length - 1)
  · exact stepMonoV3_t1_qr hF hQR M ρ rk C hz hs hq n hn σ rkN IN w hwx
  · exact hN M ρ rk C hz hs hq n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx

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
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals and step monotonicity at the pairs before the copies at the
steps of type `t = 1` with `q ≠ r`.** -/
theorem hSibColV3_of_route7 (hMonoN : StepMonoSib1N) : HSibColV3 :=
  hSibColV3_of_route6 hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (stepMonoSib1_of_N hF hQR hMonoN)

end

#print axioms stepMono_t1_qr
#print axioms stepMonoV3_t1_qr
#print axioms hSibColV3_of_route7

end Ytosk.ASib
