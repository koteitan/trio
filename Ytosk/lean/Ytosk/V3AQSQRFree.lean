/-
**The no-switch residual of the case qr is not needed (agent QS, 2026-11-15).**

`QRNoSwitchD` (the field `pf.qr` of `SeedVFResV3R21`) has one consumer: `qr_w1_of` (`V3QRW1.lean`), which proves
`X ≤ B` for `B = step V B' (o_M c)` (the state of `r` in `M` before `x`) and `X = step V B' (o_T c)` (the state of
`r` in `T = M.take x`), and uses the residual to exclude the case "`M` triggers at `c`, `T` does not".
That case needs no exclusion: there `B = H s y` with `B' < y`, and `X = B' + o_T(c) ≤ B' + o_M(c) ≤ H s y` by
`add_le_H` (`SP.lean`: when `ψ_s(y)` triggers on `b`, the new state is at least `b + ψ_s(y)`).

`qr_w1_free`: the conclusion of `qr_w1_of` without the residual.  `seedVFResV3R5_of_Q`: the bundle
`SeedVFResV3R5` (the input of `translation_order_res10`) from `SeedVFResV3R21Q`, which is `SeedVFResV3R21` without
its field `pf.qr`.  `hVF5_of_Q`: the same at every `t = 2` step.
-/
import Ytosk.V3KAG2Prefix

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **`qr_w1_of` without the no-switch residual.** -/
theorem qr_w1_free {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat} (hlen : r + L + 1 = M.length)
    (hr : par M 2 (r + L) = some r) (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hCL : CL M r = Lc ++ [r + L]) :
    ∀ τ, Cons (M.take (r + L)) τ → ¬ t2B (ρ.v r) ρ Lc < t2W1 (M.take (r + L)) (ρ.v r) τ r := by
  intro τ hτ
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hL0 : 0 < L := by omega
  have hrM : r < M.length := by omega
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hx1 : M.length - 1 = r + L := by omega
  -- `Good3` of `τ`, the drop valuation
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hcnt := counted_take_last (M := M) (by omega) I.r0p I.z2 I.sd I.z1 I.uat
  rw [hx1] at hcnt
  have hRk1 : Rk (M.take (r + L)) rk := rk_take (by omega) I.rank hcnt
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rk) := cons_of_rk hRk1
  -- `CL_T(r) = Lc`
  have hxc : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hq⟩
  have hsplit := children_split_x hlen hxc
  have hxcnt : Counted M r (r + L) := by
    have : r + L ∈ CL M r := by rw [hCL]; simp
    simpa using (List.mem_filter.mp this).2
  have hCLT : CL (M.take (r + L)) r = Lc := by
    have h1 : CL M r = ((children M r).filter (fun d => decide (d < r + L))).filter
        (fun c => decide (Counted M r c)) ++ [r + L] := by
      unfold CL; conv_lhs => rw [hsplit, List.filter_append]
      simp [hxcnt]
    rw [hCL] at h1
    have h2 := (List.append_inj' h1 rfl).1
    rw [h2]; unfold CL; rw [children_take]
    apply List.filter_congr
    intro d hd
    have hd' := List.mem_filter.mp hd
    have hdx : d < r + L := by simpa using hd'.2
    have hdr : d ≠ r := by have := (mem_children hd'.1).1; omega
    simp only [decide_eq_decide]
    constructor
    · intro h; exact hcnt r d (by omega) (by rw [children_take]; exact hd) h
    · intro h; exact counted_take_of hlen hL0 hq hdx hdr h hrx
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hVs : isOT (succ (ρ.v r)) = true := isOT_succ hVot
  have hVlt : ρ.v r < succ (ρ.v r) := lt_succ_self _
  have hBot : isOT (t2B (ρ.v r) ρ Lc) = true := by
    have := I.fo r hrM Lc (r + L) [] hCL
    exact isOT_arg this
  have hσB : sh (ρ.v r) (succ (ρ.v r)) (t2B (ρ.v r) ρ Lc) = t2B (ρ.v r) ρ Lc :=
    tame_sigmaB_std hM hS I hlen hr hq hXu hCL
  unfold t2W1
  rw [hCLT]
  rcases List.eq_nil_or_concat Lc with hnil | ⟨L', c, hLc⟩
  · subst hnil
    show ¬ _ < sh (τ.v r) (succ (ρ.v r)) z
    rw [sh_z]
    exact T.not_lt_z _
  rw [List.concat_eq_append] at hLc
  subst hLc
  have hcT : c ∈ CL (M.take (r + L)) r := by rw [hCLT]; simp
  have hcCL : c ∈ CL M r := by rw [hCL]; simp
  have hcx : c < r + L := by
    have := (mem_children (cl_mem_children hcT)).2; rw [List.length_take] at this; omega
  have hcTL : c < (M.take (r + L)).length := by rw [List.length_take]; omega
  obtain ⟨hvτ, hmap, _⟩ := frame_take (show (r + L) + 1 = M.length from hlen) I.r0p I.z2 I.sd I.z1 I.uat I.uab
    I.cons I.good hτ hRk1 hrx (L := L') (c := c) (R := []) hCLT
  -- the forms of the children
  obtain ⟨hsT, hpT⟩ := cl_vals hτ hG hrT
  obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hrM
  rw [hCLT] at hsT hpT
  rw [hCL] at hsM hpM
  simp only [List.map_append, List.map_singleton] at hsT hpT hsM hpM
  obtain ⟨s', y', hsy'⟩ := (hsT (τ.o c) (by simp)).2
  obtain ⟨s, y, hsy⟩ := (hsM (ρ.o c) (by simp)).2
  have hsT' : ∀ t ∈ L'.map τ.o ++ [psi s' y' z], Single t := by rw [← hsy']; exact hsT
  have hpT' : (L'.map τ.o ++ [psi s' y' z]).Pairwise (fun a b => b ≤ a) := by rw [← hsy']; exact hpT
  have hpM1 := (List.pairwise_append.mp hpM).1
  have hsM' : ∀ t ∈ L'.map ρ.o ++ [psi s y z], Single t := by
    intro t ht
    apply hsM t
    rw [← hsy] at ht
    exact List.mem_append_left _ ht
  have hpM' : (L'.map ρ.o ++ [psi s y z]).Pairwise (fun a b => b ≤ a) := by rw [← hsy]; exact hpM1
  have hXe : spArg (ρ.v r) z (sumN ((L' ++ [c]).map τ.o)) =
      step (ρ.v r) (spArg (ρ.v r) z (sumN (L'.map ρ.o))) s' y' z := by
    rw [List.map_append, List.map_singleton, hsy', spArg_snoc hsT' hpT', hmap]
  have hBe : t2B (ρ.v r) ρ (L' ++ [c]) = step (ρ.v r) (spArg (ρ.v r) z (sumN (L'.map ρ.o))) s y z := by
    unfold t2B
    rw [List.map_append, List.map_singleton, hsy, spArg_snoc hsM' hpM']
  set B' := spArg (ρ.v r) z (sumN (L'.map ρ.o)) with hB'def
  have hocT : isOT (psi s' y' z) = true := (hsT' _ (by simp)).1
  have hocM : isOT (psi s y z) = true := (hsM' _ (by simp)).1
  -- `o_T(c) ≤ o_M(c)`
  have hagc := agree_of_cons hτ hC1 hRk1 c hcTL
  have hle : psi s' y' z ≤ psi s y z := by
    have hD := (Ctx.drop (by omega)).1
    rw [hx1] at hD
    have hPO := (hD c hcx).1.1
    have h' : (drop1 M (r + L) rk).o c ≤ ρ.o c := by
      rcases hPO with h | ⟨h, _⟩
      · exact LhdE.le h
      · exact DRelOA.le (Or.inr h)
    rw [← hagc.1, hsy', hsy] at h'
    exact h'
  -- `X ≤ B`
  have hXB : step (ρ.v r) B' s' y' z ≤ step (ρ.v r) B' s y z := by
    by_cases htT : lt B' y' = true ∧ lt (psi (ρ.v r) z z) (psi s' y' z) = true
    · have hy' : y' ≠ z := by
        intro h0; rw [h0] at htT; exact T.not_lt_z _ htT.1
      obtain ⟨yM, hyM, hyy⟩ := t2SVc0'_of_dropV3 I Ctx hlen hr τ hτ L' c hCLT s' y' hsy' hy'
      rw [hsy] at hyM
      simp only [psi.injEq] at hyM
      obtain ⟨rfl, rfl, -⟩ := hyM
      rcases (le_iff _ _).mp hyy with hlt | heq
      · have htM := trig_mono hlt htT.1 htT.2
        unfold step
        rw [if_pos htT, if_pos htM]
        exact H_mono hocT hocM hyy
      · rw [heq]
    · unfold step
      rw [if_neg htT]
      by_cases htM : lt B' y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true
      · -- `M` triggers and `T` does not: `B' + o_T(c) ≤ B' + o_M(c) ≤ H s y` (`add_le_H`)
        rw [if_pos htM]
        exact le_trans (add_le_add_left _ hle) (add_le_H hocM htM.1)
      · rw [if_neg htM]
        exact add_le_add_left _ hle
  have hXot : isOT (spArg (ρ.v r) z (sumN ((L' ++ [c]).map τ.o))) = true := by
    have := hG.ot_o r hrT
    rw [o_cl_eq hτ hG hrT, hCLT, hvτ] at this
    exact isOT_arg this
  have hle1 : spArg (ρ.v r) z (sumN ((L' ++ [c]).map τ.o)) ≤ t2B (ρ.v r) ρ (L' ++ [c]) := by
    rw [hBe, hXe]; exact hXB
  have hle2 : sh (ρ.v r) (succ (ρ.v r)) (spArg (ρ.v r) z (sumN ((L' ++ [c]).map τ.o))) ≤
      t2B (ρ.v r) ρ (L' ++ [c]) := by
    have := sh_le_sh hVot hVs (le_of_lt hVlt) hXot hBot hle1
    rwa [hσB] at this
  rw [hvτ]
  exact fun h => lt_irrefl' _ (lt_of_lt_of_le h hle2)

#print axioms qr_w1_free

/-- **The field `qr` of `SeedPFResV3R4` holds at every step**: `QRRelR` needs no residual. -/
theorem qrRelR_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (Ctx : StepCtx3 M ρ rk) {r L : Nat} {Lc : List Nat} (hlen : r + L + 1 = M.length)
    (hr : par M 2 (r + L) = some r) (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hCL : CL M r = Lc ++ [r + L]) : QRRelR M ρ r L Lc :=
  ⟨qr_w1_free hM hS I Ctx hlen hr hq hXu hCL⟩

/-- `SeedVFResV3R21` without its field `pf.qr` (`QRNoSwitchD`). -/
structure SeedVFResV3R21Q (M : Mat) (ρ : Valn) : Prop where
  C2rP : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r
  qnDomF : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc
  C2r : ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r

theorem SeedVFResV3R21.toQ {M : Mat} {ρ : Valn} (h : SeedVFResV3R21 M ρ) : SeedVFResV3R21Q M ρ :=
  ⟨h.pf.C2r, h.qnDomF, h.C2r⟩

/-- The chain `SeedVFResV3R21 → SeedVFResV3R5` of the files `V3SibMerge` … `V3QRW1`, composed. -/
theorem seedVFResV3R5_of_R21 (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ) (hSC : T2VRASeedC M)
    (hQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc)
    (h : SeedVFResV3R21 M ρ) : SeedVFResV3R5 M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have hCanH2 : HCanonHard2 := hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)
  have h20 := seedVFResV3R20_of hSib hM hS I Ctx h
  have h19 := seedVFResV3R19_of hM hS I Ctx h20
  have h18 := seedVFResV3R18_of hM hS I Ctx h19
  have h17 := seedVFResV3R17_of hM hS I Ctx h18
  have h16 := seedVFResV3R16_of hM hS I Ctx h17
  have h15 := seedVFResV3R15_of hM hS I Ctx h16
  have h14 := seedVFResV3R14_of hM hS I Ctx h15
  have h13 := seedVFResV3R13_of hM hS I h14
  have h12 := seedVFResV3R12_of hM hS I h13
  have h11 := seedVFResV3R11_of hM hS I Ctx h12
  have h10 := seedVFResV3R10_of hM hS I Ctx h11
  have h9 := seedVFResV3R9_of hM hS I Ctx h10
  have h8 := seedVFResV3R8_of (t2BelowAtV3U_of Ctx hz h2 hB) hM hS I Ctx hz h2
    (hCanon_of_hard (hCanonHard_of_2 hCanH2)) hSC h9
  have h7 := seedVFResV3R7_of I h8 hQNd
  have h6 := seedVFResV3R6_of hM hS I Ctx h7
  exact seedVFResV3R5_of hM hS I Ctx h6

/-- **`SeedVFResV3R5` from the seed residuals without `QRNoSwitchD`.** The field `qr` of `SeedPFResV3R4` is
`qrRelR_holds`. Every other field has hypotheses that exclude the case qr (`q ≠ r`, or an upgrade to `x`), so the
field `pf.qr` of `SeedVFResV3R21` is vacuous there and the chain applies. -/
theorem seedVFResV3R5_of_Q (hSib : HSibColV2) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (Ctx : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ) (hSC : T2VRASeedC M)
    (hQNd : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc)
    (h : SeedVFResV3R21Q M ρ) : SeedVFResV3R5 M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  -- off the case qr the chain applies
  have chain : (∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
      (∀ i, upg M i ≠ some (r + L)) → False) → SeedVFResV3R5 M ρ := fun hvac =>
    seedVFResV3R5_of_R21 hSib Ctx hz h2 hB hSC hQNd
      ⟨⟨fun r L hlen hr hq hXu _ _ => (hvac r L hlen hr hq hXu).elim, h.C2rP⟩, h.qnDomF, h.C2r⟩
  -- `q ≠ r` excludes the case qr
  have vacN : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (∀ r' L', r' + L' + 1 = M.length → par M 2 (r' + L') = some r' → par M 0 (r' + L') = some r' →
        (∀ i, upg M i ≠ some (r' + L')) → False) := by
    intro r L q hlen hr hq hqr r' L' hlen' hr' hq' _
    have e : r' + L' = r + L := by omega
    rw [e] at hr' hq'
    rw [hr] at hr'
    rw [hq] at hq'
    have h1 : r = r' := Option.some.inj hr'
    have h2' : q = r' := Option.some.inj hq'
    exact hqr (by omega)
  -- an upgrade to `x` excludes the case qr
  have vacS : ∀ r L, r + L + 1 = M.length → upg M (r + L - 1) = some (r + L) →
      (∀ r' L', r' + L' + 1 = M.length → par M 2 (r' + L') = some r' → par M 0 (r' + L') = some r' →
        (∀ i, upg M i ≠ some (r' + L')) → False) := by
    intro r L hlen hux r' L' hlen' _ _ hXu'
    have e : r' + L' = r + L := by omega
    rw [e] at hXu'
    exact hXu' _ hux
  refine ⟨⟨fun r L hlen hr hq hXu Lc hLc => qrRelR_holds hM hS I Ctx hlen hr hq hXu hLc, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r L hlen hr hq hux
    exact (chain (vacS r L hlen hux)).pf.sv r L hlen hr hq hux
  · intro r L q hlen hr hq hqr hncl hun
    exact (chain (vacN r L q hlen hr hq hqr)).pf.C1 r L q hlen hr hq hqr hncl hun
  · intro r L q k hlen hr hq hqr hncl hu
    exact (chain (vacN r L q hlen hr hq hqr)).pf.C2r r L q k hlen hr hq hqr hncl hu
  · intro r L q hlen hr hq hqr Lc hLc
    exact (chain (vacN r L q hlen hr hq hqr)).qnDom r L q hlen hr hq hqr Lc hLc
  · intro r L q hlen hr hq hqr hncl hun
    exact (chain (vacN r L q hlen hr hq hqr)).cDom r L q hlen hr hq hqr hncl hun
  · intro r L q k hlen hr hq hqr hncl hu
    exact (chain (vacN r L q hlen hr hq hqr)).C2r r L q k hlen hr hq hqr hncl hu

#print axioms seedVFResV3R5_of_Q

/-- **The hypothesis `hVF5` of `translation_order_res10` from the seed residuals without `QRNoSwitchD`**
(`SeedVFResV3R21Q`) and three other hypotheses of `translation_order_res30`. -/
theorem hVF5_of_Q (hSib3 : HSibColV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hVF21Q : T2AtV3 (fun M ρ => SeedVFResV3R21Q M ρ)) :
    T2AtV3 (fun M ρ => SeedVFResV3R5 M ρ) :=
  fun M ρ rk C hz h2 => seedVFResV3R5_of_Q (hSibColV2_of_3 hSib3) C hz h2 (hBXU2 M ρ rk C hz h2)
    (hSC M ρ rk C hz h2) (hQNd M ρ rk C hz h2) (hVF21Q M ρ rk C hz h2)

#print axioms hVF5_of_Q

end Ytosk.AQS
