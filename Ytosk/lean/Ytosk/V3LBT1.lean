/-
**t = 1 の下界: `HEngPath` の証明。2026-11-15。**

`lb_engine`（V3LBEngine）を t = 1 の展開 `A[n] = gexp A r L d0 0 n` に当てはめる。
- 貼り合わせ: `true_glue_eq`（`A[n]` の値は、x より前では `A` の等式を、x 以後は `A[n-1]` の値の写しを満たす）。
  その仮定 `hagree` は `t1_core` と同じ帰納法（写しの個数）で運ぶ。
- 依存の形: `hOS_t1`・`dv_shape`。
- 葉: `o_A(x) = Ω_{v(r)+1}`（`o_last_t1`）、`o_{A[n]}(x) = o_{A[n-1]}(r)`、`v_{A[n]}(x) = v_{A[n-1]}(r) ≤ v_A(r)`
  （n − 1 = 1 は DropV3、n − 1 ≥ 2 は `v(r)` が D に入らないこと `not_depX_v_r1`）。
- 葉の親の枠の上界: 親が r（q = r）なら順序保存の残り `HQRInputsStepV3` の DQC から、
  親が r でない（q ≠ r）なら `v(r) < v(q)`（`hF1_t1`）で新しい側に引き金が立たない。
-/
import Ytosk.V3LBEngine

namespace Ytosk.LB
open T Ytosk Ytosk.WfQrL1 Ytosk.WfQrL18 Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- `OShapeD` from `OShape`: the counted child of the second alternative is in `D`. -/
theorem oShapeD_of_oShape {M : Mat} {x i : Nat} (hi : i < x) (hD : DepX M x true i)
    (h : OShape M x i) : WfQrL10.OShapeD M x i := by
  rcases h with h | ⟨hv, L, c, R, hch, hcb, hcu, hR, hLnd⟩
  · exact Or.inl h
  · refine Or.inr ⟨hv, L, c, R, hch, hcb, hcu, hR, hLnd, ?_⟩
    cases hD with
    | leaf => exact absurd hi (Nat.lt_irrefl _)
    | @ochild _ c0 hc0 hcb0 hcu0 hdc =>
      rw [hch] at hc0
      rcases List.mem_append.mp hc0 with h1 | h1
      · exact absurd hdc (hLnd c0 h1 ⟨hcb0, hcu0⟩)
      · rcases List.mem_cons.mp h1 with h2 | h2
        · rw [← h2]; exact hdc
        · rcases hR c0 h2 with h3 | h3
          · exact absurd h3 hcb0
          · exact absurd h3 hcu0
    | ov h' => exact absurd h' hv

/-- **`HEngPath`** from the lower-bound engine. -/
theorem hEngPath_of (hDV : HDropV3) (hF : HFrameV3) (hQR : HQRInputsStepV3)
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hD : Desc3) (hT : HDiagT1) : HEngPath := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A tA a b μ hcase r hr ρ rkA hC hRA n hn σ rk hCN hRN c hcA hcr
  have ht := hT A tA a b μ hcase
  obtain ⟨hAs, hS, hE, hz, _, _⟩ := hcase
  have I := sInv_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  have hr1 : par A 1 (A.length - 1) = some r := by
    have := hr; unfold BRoot at this; rw [ht] at this; exact this
  have hrx : r < A.length - 1 := par_lt A 1 _ r hr1
  obtain ⟨L, hLd⟩ : ∃ L, L = A.length - 1 - r := ⟨_, rfl⟩
  have hlen : r + L + 1 = A.length := by omega
  have hL : 0 < L := by omega
  have hxe : A.length - 1 = r + L := by omega
  have h1 : par A 1 (r + L) = some r := by rw [← hxe]; exact hr1
  have hA0 : Anc0 A r (r + L) := anc0_of_par A 1 r (r + L) h1
  obtain ⟨d0, hd0d⟩ : ∃ d0, d0 = entry A 0 (A.length - 1) - entry A 0 r := ⟨_, rfl⟩
  have hd0e : entry A 0 (r + L) = entry A 0 r + d0 := by
    have := anc0_interval hA0 (r + L) (by omega) (le_refl _)
    rw [hd0d, hxe]; omega
  have hd0' : entry A 0 (r + L) - entry A 0 r = d0 := by rw [hd0d, hxe]
  have hx2 : entry A 2 (r + L) = 0 := by rw [← hxe]; exact e2_zero_of_lastTy ht
  have hx1 : entry A 1 (r + L) ≠ 0 := by have := par1_entry_lt h1; omega
  have hrne : r ≠ r + L := by omega
  have hpath := hpath_of_par1 h1 hA0 hrne
  have hz2 : entry A 2 r ≤ 1 := I.z2 r
  have hxnb := hxnb_t1 hlen hL hA0 hd0e I.z2 I.z1c h1
  have hnd := hnd_t1 hlen hL hA0 hd0e I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h1 hx2
  have hsrow : TRIO.srow A (A.length - 1) = 1 := by rw [← WfCofH1.lastTy_eq]; exact ht
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := fun h => hz ((col_zero_iff A _).mpr h)
  have hpar : par A (TRIO.srow A (A.length - 1)) (A.length - 1) = some r := by rw [hsrow]; exact hr1
  have hexp : ∀ k, expand A k = TRIO.gexp A r L d0 0 k := by
    intro k
    rw [expand_eq_gexp_t1 A k (by omega) hzT hpar hsrow, ← hLd, ← hd0d]
  have hGA := hG A ρ rkA hAs hS hE hC hRA
  have hval : ∀ k, ∃ ρk rkk, Cons (TRIO.gexp A r L d0 0 k) ρk ∧ Rk (TRIO.gexp A r L d0 0 k) rkk := by
    intro k
    obtain ⟨_, tk, _, hvk, _, _⟩ := hD A k hAs hS hE
    obtain ⟨ρk, rkk, hCk, hRk, _⟩ := hvk
    exact ⟨ρk, rkk, by rw [← hexp]; exact hCk, by rw [← hexp]; exact hRk⟩
  -- the reads of the copies, by induction on the number of copies (as in `t1_core`)
  have Q : ∀ m, 1 ≤ m → ∀ ρP rkP, Cons (TRIO.gexp A r L d0 0 m) ρP → Rk (TRIO.gexp A r L d0 0 m) rkP →
      ∀ g, g ≤ r → ∀ a, a < m * L →
        (par (TRIO.gexp A r L d0 0 m) 1 (r + a) = some g ∨ upg (TRIO.gexp A r L d0 0 m) (r + a) = some g) →
        ρ.v g = ρP.v g := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro ρP rkP hCP hRP g hg a ha hrd
      have h1eq := gexp_one_eq (d0 := d0) hlen
      rw [h1eq] at hCP hRP hrd
      exact base_v_read hlen I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hC hGA hCP hRP hg (by omega) hrd
    | succ m hm ih =>
      intro ρP rkP hCP hRP g hg a ha hrd
      obtain ⟨ρQ, rkQ, hCQ, hRQ⟩ := hval m
      have hst := shift_step hlen hL hA0 hd0e hpath hx2 hz2 hxnb hnd hC hm hCQ (ih ρQ rkQ hCQ hRQ) hCP hRP
      have hndg := hnd (m + 1 + 1) (by omega) g hg a (by simpa using ha) (by simpa using hrd)
      exact (hst.2.1 g (by omega) hndg).symm
  rw [hexp] at hCN hRN
  rw [hxe]
  rw [hxe] at hcA
  -- `n = m + 1`, the valuation of `A[m]`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨ρP, rkP, hCP, hRP⟩ := hval m
  have hsub : m + 1 - 1 = m := by omega
  have hiu := hiu_t1 hlen hL hA0 hd0e hpath hx2 hz2 hn
  have hiux := hiux_t1 hlen hL hA0 hd0e hpath hx2 hz2 hn
  have hCP' : Cons (TRIO.gexp A r L d0 0 (m + 1 - 1)) ρP := by rw [hsub]; exact hCP
  have hagree : ∀ g, g ≤ r → ∀ a, a < (m + 1 - 1) * L →
      (par (TRIO.gexp A r L d0 0 (m + 1 - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp A r L d0 0 (m + 1 - 1)) (r + a) = some g) →
      (glueQ A (r + L) ρ (shiftV ρP L) σ.o σ.v).v g = ρP.v g := by
    intro g hg a ha hrd
    rw [glueQ_v_lt (by omega) (hnd (m + 1) hn g hg a ha hrd)]
    rw [hsub] at ha hrd
    exact Q m hm ρP rkP hCP hRP g hg a ha hrd
  obtain ⟨hag, -, hloc⟩ := true_glue_eq hlen hL hA0 hd0e hn hpath hx2 (hxnb (m + 1) hn) hz2 hiu hiux hC hCP'
    hCN hRN hagree
  have hlN := len_N (d0 := d0) (n := m + 1) hlen hn
  have hposL : 0 < (m + 1 - 1) * L := Nat.mul_pos (by omega) hL
  have hxN : (shiftV ρP L).o (r + L) = σ.o (r + L) := by
    rw [(hag (r + L) (by omega)).1, glueQ_o_ge (le_refl _)]
  have hσox : σ.o (r + L) = ρP.o r := by
    rw [← hxN]; show ρP.o (r + L - L) = ρP.o r; rw [Nat.add_sub_cancel]
  have hσvx : σ.v (r + L) = ρP.v r := by
    rw [(hag (r + L) (by omega)).2, glueQ_v_ge (le_refl _)]
    show ρP.v (r + L - L) = ρP.v r; rw [Nat.add_sub_cancel]
  -- `Good3` of `A[n]`
  have hNs : Std (TRIO.gexp A r L d0 0 (m + 1)) := by rw [← hexp]; exact Std.exp _ hAs
  have hNne : TRIO.gexp A r L d0 0 (m + 1) ≠ [] := by
    intro h; rw [h] at hlN; simp at hlN; omega
  have hGN : Good3 (TRIO.gexp A r L d0 0 (m + 1)) σ := hG _ σ rk hNs (ne_SRO_of_rk hRN) hNne hCN hRN
  -- the row-0 parent of `x`
  have hparX : ∀ x', Anc0 A r x' → r ≠ x' → ∃ q, par A 0 x' = some q ∧ Anc0 A r q := by
    intro x' h hne
    cases h with
    | refl => exact absurd rfl hne
    | step hp hab => exact ⟨_, hp, hab⟩
  obtain ⟨q, hq, hrq⟩ := hparX (r + L) hA0 hrne
  have hnvr : ¬ DepX A (r + L) false r :=
    not_depX_v_r1 hlen I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h1 hx2
  -- `v_{A[m]}(r) ≤ v_A(r)`
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hvr : ρP.v r ≤ ρ.v r := by
    rcases Nat.eq_or_lt_of_le hm with hm1 | hm2
    · subst hm1
      have h1eq := gexp_one_eq (d0 := d0) hlen
      rw [h1eq] at hCP hRP
      have hdrop := ((C0.drop (by omega)).1 r (by omega)).2
      rw [hxe] at hdrop
      have I1 := C0.pre (r + L) (by omega) (by omega)
      have e1 := (agree_of_cons I1.cons hCP I1.rank r (by rw [List.length_take]; omega)).2
      rw [← e1, ← (hag0 r (by omega)).2]
      exact hdrop.le
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨ρQ, rkQ, hCQ, hRQ⟩ := hval m'
      have hst := shift_step hlen hL hA0 hd0e hpath hx2 hz2 hxnb hnd hC (m := m') (by omega) hCQ
        (Q m' (by omega) ρQ rkQ hCQ hRQ) hCP hRP
      exact le_of_eq (hst.2.1 r (by omega) hnvr)
  -- the leaf
  have hox : ρ.o (r + L) = psi (succ (ρ.v r)) z z := o_last_t1 hlen hC hGA h1 hx1 hx2
  obtain ⟨y', hy'⟩ := o_psi_sub hCN (show r + L < (TRIO.gexp A r L d0 0 (m + 1)).length by omega)
  rw [sf_ot (hGN.ot_v (r + L) (by omega)), hσvx] at hy'
  have hlt : σ.o (r + L) < ρ.o (r + L) := by
    rw [hy', hox, psi_lt_psi_z_iff]; exact Or.inl (lt_succ_iff.mpr hvr)
  have hη : σ.o (r + L) ≠ z := by rw [hy']; simp
  have hX : RO (σ.o (r + L)) (ρ.o (r + L)) (σ.o (r + L)) := by
    refine ⟨succ (ρ.v r), z, ρP.v r, y', hox, hy', hGA.ot_o _ (by omega), hGN.ot_o _ (by omega), rfl, ?_, ?_,
      le_of_lt hlt, Or.inl hη⟩
    · rw [hox]; intro h; unfold one at h
      obtain ⟨h2, -, -⟩ := T.psi.inj h
      exact succ_ne_z _ h2
    · rw [hox, WfQrL11.fsD_om_succ]
  have hOS : ∀ i, i < r + L → DepX A (r + L) true i → WfQrL10.OShapeD A (r + L) i :=
    fun i hi hd => oShapeD_of_oShape hi hd
      (hOS_t1 hlen I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hx2 hq i hi hd)
  have hVS : ∀ i, i < r + L → DepX A (r + L) false i → VShape A (r + L) i :=
    fun i hi hd => dv_shape hlen I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hx2 hq hi hd
  have hSo : ∀ c, c ≤ r + L → DepX A (r + L) true c → Single (σ.o c) :=
    fun c hc _ => single_o hCN hGN (by omega)
  have hSv : ∀ i, i < r + L → DepX A (r + L) false i → isOT (σ.v i) = true :=
    fun i hi _ => hGN.ot_v i (by omega)
  have hLeaf : ∀ i Lc R, i < r + L → DepX A (r + L) true i → ¬ DepX A (r + L) false i →
      children A i = Lc ++ (r + L) :: R →
      σ.o i ≤ ρ.o i ∨ ∀ s' y', σ.o (r + L) = psi s' y' z → ¬ Trig (ρ.v i) (preState A ρ i Lc) s' y' := by
    intro i Lc R hi hd hvi hch
    have hxi : par A 0 (r + L) = some i := by
      have : r + L ∈ children A i := by rw [hch]; simp
      exact (mem_children_iff.mp this).2
    have hiq : i = q := by rw [hxi] at hq; exact Option.some.inj hq
    subst hiq
    by_cases hir : i = r
    · left
      subst hir
      have F := hQR A ρ0 rk0 C0 i L hlen hL h1 hx2 hxi
      rw [hd0'] at F
      have hlt0 : ρP.o i < ρ0.o (i + L) := by
        rw [(hag0 (i + L) (by omega)).1, ← hσox]; exact hlt
      have hne0 : ρP.o i ≠ z := by rw [← hσox]; exact hη
      obtain ⟨η', tS, hdq⟩ := (F.loc (m + 1) hn ρP σ hCP' hlt0 hne0 hCN).1 i (by omega) hd
      rw [← (hag0 i (by omega)).1]
      exact le_of_lt hdq.toDQ.lt
    · right
      intro s' y' hs' hT
      have hri : r < i := lt_of_le_of_ne hrq.le (Ne.symm hir)
      have hvlt : ρ.v r < ρ.v i :=
        hF1_t1 hlen I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h1 hC hGA hRA i hri hi hd hvi
      have h2 : psi (ρ.v i) z z < psi s' y' z := hT.2
      rw [hs', hox, psi_lt_psi_z_iff] at hlt
      have hs'le : s' ≤ ρ.v r := by
        rcases hlt with h | ⟨_, h⟩
        · exact lt_succ_iff.mp h
        · exact absurd h (T.not_lt_z _)
      rw [psi_lt_psi_z_iff] at h2
      rcases h2 with h | ⟨h, _⟩
      · exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hvlt (le_of_lt h)) hs'le) (lt_irrefl _)
      · rw [← h] at hs'le
        exact absurd (lt_of_lt_of_le hvlt hs'le) (lt_irrefl _)
  have hcx : c < r + L := by omega
  have hcD : DepX A (r + L) true c := dep_anc_x I.uat I.z2 I.r12 I.bumpE2 hlen hx2 hcA
  have key := lb_engine hC hGA hlen hRA hxN (fun i hi hd => (hloc i hi).1 hd)
    (fun i hi hd => (hloc i hi).2 hd) hX hOS hVS hSo hSv hLeaf (rkA true c + 1) true c
    (Nat.lt_succ_self _) (Or.inl hcx) hcD
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hLB, _⟩ := key.1
  exact hLB

end Ytosk.LB

#print axioms Ytosk.LB.hEngPath_of

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- **`HEngPath`** from the order residuals (the `t = 1` lower bound on the path). -/
theorem hEngPath_res30 : WfCofH3.HEngPath :=
  LB.hEngPath_of (hDropV3_of_inputs hDI) hF hQR
    (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    (desc3_of_order (fun hA hB hAS hBE hlt =>
      translation_order_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3
        hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP hA hB hAS hBE hlt))
    (hDiagT1_of_RP (rpType_holds
      (hGood3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)))

/-- Surjectivity with three cofinality leaves: the `t = 1` lower bound `HEngPath` is proved. -/
theorem translation_surj_res37
    (hG0 : WfCofC5.HCntAtG0) (hSt : WfCofC5.HCntStep0)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res36 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (hEngPath_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
    hG0 hSt hC hot hvN hlt

end

#print axioms hEngPath_res30
#print axioms translation_surj_res37

end Ytosk.V3Main.SeedPF
