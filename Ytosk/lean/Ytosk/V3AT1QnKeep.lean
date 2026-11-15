/-
**t = 1, q ≠ r: `QnUpgR` is an instance of a statement about every frame (agent T1, 2026-11-16).**

`KeepUpg M ρ`: let `c` be a counted child of `i` with `o(c) = ψ_{v(i)}(y)`, `y ≠ 0`, the state before `c` below
`y`, and `y` without a part below `Ω_{v(i)+1}` (the frame rewrites and the new state is `y`: the frame keeps the
argument of the child at the subscript of the column). Then `c` upgrades to `i`.

- `qnUpgR_of_keep`: `KeepUpg M ρ` gives `QnUpgR M ρ x r` at a `q ≠ r` source. The hypothesis of `QnUpgR`
  (`p = P₀(r)`, `o(p) ∈ D`, `o(p) = o(r)`) makes the frame of `r` at `p` such a frame: the counted child of `p` in
  `D` is `r` (a later child of `p` is not counted, and `r` has row 2 zero because it is a row-1 parent), the frame
  is triggered and keeps the argument `b_r` (the other case of `step_cases` gives `b_r` a last summand of
  cofinality `ω`), and `v(p) = v(r)`.
- `hQNRes6_of_keep`, `hQN_of_keep`: `HQNInputsV3` from `HFrameV3`, `HKeepUpg` (`KeepUpg` at every step context) and
  `HQNBadV3` (the four fields `vlt`, `window`, `rest`, `carry`, asked only when there is a bad call at the seed).
- `EqUpg M ρ`: a counted child `c` of `i` with `o(c) = o(i)` upgrades to `i`. `qnUpgR_of_eq`: `EqUpg M ρ` gives `QnUpgR`
  (`r` is a counted child of `P₀(r)`). `hQN_of_eq`: the same as `hQN_of_keep` with `HEqUpg`.
- `keep_of_eq`, `eq_of_keep`: at the last counted child `c` of `i`, `o(i) = o(c)` holds exactly when the frame is such
  a frame. `eqUpg_last_of_keep`: `KeepUpg` gives the statement of `EqUpg` at the last counted child.
- `qnInputs_of_clean_keep`: at a source without bad calls at the seed, `QnInputsV3` from `HFrameV3` and `KeepUpg M ρ`.
- `expOut1_of_keep`: the `t = 1` step `ExpOutV3 1` from `HFrameV3`, `HQRInputsStepV3`, `HKeepUpg`, `HQNBadV3`.

`HKeepUpg` is not a weaker statement than the field `upgR` of `HQNRes6V3`: it is a statement about all frames of
all standard matrices, of the kind of the fields of `Inv3V3` (`FC3`).
-/
import Ytosk.V3AT1QnSrc

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- **A frame that keeps the argument at the subscript of the column is the frame of an upgrading child.** -/
def KeepUpg (M : Mat) (ρ : Valn) : Prop :=
  ∀ i, i < M.length → ∀ (L : List Nat) (c : Nat) (R : List Nat), children M i = L ++ c :: R →
    Counted M i c → ∀ y, ρ.o c = psi (ρ.v i) y z → y ≠ z → lt (preState M ρ i L) y = true →
      (split y (psi (succ (ρ.v i)) z z)).2 = z → upg M c = some i

/-- **`QnUpgR` from `KeepUpg`.** -/
theorem qnUpgR_of_keep {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hK : KeepUpg M ρ) : QnUpgR M ρ (r + L) r := by
  intro p hp hD ho
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, hox, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
      lt (ρ.v r) (ρ.v i) = true :=
    fun i h2 h3 h4 h5 => hF1_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 I.cons I.good I.rank i h2 h3 h4 h5
  have hOS := hOS_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq
  have hS2 := hS2_t1 S.r0p hA (by omega)
  have hS3 := hS3_t1 h1 hA (by omega) hlen S.r0p S.z2 S.sibDec S.z1c
  have hH := WfQnH3.hole0 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq I.cons I.good I.kd I.td hrx hA hro
    hHD.cb rfl hbr hox hF1 hOS hS2 hS3
  have hpr : p < r := par_lt M 0 r p hp
  have hpM : p < M.length := by omega
  -- row 2 of `r` is zero
  have hr2 : entry M 2 r = 0 := by
    have h2 := S.z2 r
    by_contra hne
    exact no_par1_of_e2 S.z1c (show r + L < M.length by omega) (by omega) h1
  rcases hOS p (by omega) hD with ⟨_, hnc⟩ | ⟨hv, Lc, cD, R, hch, hcb, hcu, hR, hLnd⟩
  · have h0 := o_nocnt I.cons I.good hpM hnc
    rw [ho, hro] at h0
    exact absurd (T.psi.inj h0).2.1 hbr
  · have hcDm : cD ∈ children M p := by rw [hch]; simp
    have hcDM := (mem_children hcDm).2
    have hpc : par M 0 cD = some p := (mem_children_iff.mp hcDm).2
    -- `cD` is in `D`
    have hDc : DepX M (r + L) true cD := by
      cases hD with
      | leaf => omega
      | @ochild _ c0 hc0 hcb0 hcu0 hdc =>
        rw [hch] at hc0
        rcases List.mem_append.mp hc0 with h | h
        · exact absurd hdc (hLnd c0 h ⟨hcb0, hcu0⟩)
        · rcases List.mem_cons.mp h with h2 | h2
          · rw [← h2]; exact hdc
          · rcases hR c0 h2 with h3 | h3
            · exact absurd h3 hcb0
            · exact absurd h3 hcu0
      | ov h' => exact absurd h' hv
    -- `cD ≤ r`
    have hcDr : cD ≤ r := by
      by_contra hn
      have hA' : Anc0 M r cD := anc_between hA cD (by omega) (by omega)
      have := (anc0_par hA' (by omega) hpc).le
      omega
    -- `cD = r`: a later child of `p` is not counted, and `r` has row 2 zero
    have hcDeq : cD = r := by
      by_contra hne
      have hrm : r ∈ children M p := mem_children_iff.mpr ⟨by omega, hp⟩
      obtain ⟨hLs, _⟩ := sib_order (children_sorted M p) hch
      rw [hch] at hrm
      rcases List.mem_append.mp hrm with h | h
      · have := hLs r h; omega
      · rcases List.mem_cons.mp h with h | h
        · exact hne h.symm
        · rcases hR r h with h3 | h3
          · have h2 : entry M 2 r = 1 :=
              e2_of_col (show col M r = (entry M 0 p + 1, entry M 1 p, 1) from h3)
            omega
          · have hu := h3.1
            unfold isUpg at hu
            rw [List.any_eq_true] at hu
            obtain ⟨k0, _, hk0⟩ := hu
            have := upg_target_e2 (of_decide_eq_true hk0)
            omega
    rw [hcDeq] at hch hcb hcu hcDM hDc
    have hframe := o_frame I.cons I.good hpM hch hcb hcu hR hcDM
    have hcot : isOT (psi (ρ.v r) br z) = true := by rw [← hro]; exact I.good.ot_o r hcDM
    rw [hro, spArg_single, ho, hro] at hframe
    have hvk : ρ.v r = ρ.v p := (T.psi.inj hframe).1
    have hstep : br = step (ρ.v p) (preState M ρ p Lc) (ρ.v r) br z := (T.psi.inj hframe).2.1
    obtain ⟨a', _, hDiag⟩ := (hH true r hDc (Or.inl (by omega))).2 le_rfl
    have hDiag' : DiagAt a' br (ρ.v r) (psi (ρ.v r) br z) := by rw [← hro]; exact hDiag
    rcases step_cases (a := ρ.v p) (b := preState M ρ p Lc) hcot with ⟨Bq, he⟩ | ⟨_, hlo, _, hlt1, _⟩
    · exfalso
      have hc := hHD.cb
      rw [hstep, he, cof_app _ (by simp), hDiag'.cof_omega] at hc
      cases hc
    · exact hK p hpM Lc r R hch ⟨hcb, hcu⟩ br (by rw [hro, hvk]) hbr hlt1 (by rw [← hvk]; exact hlo)

/-- `KeepUpg` at every step context. -/
def HKeepUpg : Prop := ∀ M ρ rk, StepCtx3 M ρ rk → KeepUpg M ρ

/-- The four fields asked only when there is a bad call at the seed, at every `t = 1`, `q ≠ r` frame. -/
def HQNBadV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) →
          QnBadRes M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNRes6V3` from `HKeepUpg` and `HQNBadV3`.** -/
theorem hQNRes6_of_keep (hK : HKeepUpg) (hB : HQNBadV3) : HQNRes6V3 :=
  fun M ρ rk C r L hlen hL h1 hx2 hqr br hro =>
    ⟨fun _ => qnUpgR_of_keep C hlen h1 hx2 hqr hro (hK M ρ rk C),
      hB M ρ rk C r L hlen hL h1 hx2 hqr br hro⟩

/-- **`HQNInputsV3` from the frame lemma, `HKeepUpg` and `HQNBadV3`.** -/
theorem hQN_of_keep (hF : HFrameV3) (hK : HKeepUpg) (hB : HQNBadV3) : HQNInputsV3 :=
  hQN_of_res6 hF (hQNRes6_of_keep hK hB)

/-! ## The same with the values compared directly -/

/-- **A counted child with the `o` value of its parent upgrades to the parent.** -/
def EqUpg (M : Mat) (ρ : Valn) : Prop :=
  ∀ i c, c ∈ children M i → Counted M i c → ρ.o i = ρ.o c → upg M c = some i

/-- **`QnUpgR` from `EqUpg`**: `r` is a counted child of `P₀(r)`, because its row 2 is zero. -/
theorem qnUpgR_of_eq {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hE : EqUpg M ρ) :
    QnUpgR M ρ (r + L) r := by
  intro p hp _ ho
  have S := C.S
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  have hr2 : entry M 2 r = 0 := by
    have h2 := S.z2 r
    by_contra hne
    exact no_par1_of_e2 S.z1c (show r + L < M.length by omega) (by omega) h1
  have hrm : r ∈ children M p := mem_children_iff.mpr ⟨by omega, hp⟩
  refine hE p r hrm ⟨?_, ?_⟩ ho
  · intro h3
    have h2 : entry M 2 r = 1 := e2_of_col (show col M r = (entry M 0 p + 1, entry M 1 p, 1) from h3)
    omega
  · rintro ⟨hu, _⟩
    unfold isUpg at hu
    rw [List.any_eq_true] at hu
    obtain ⟨k0, _, hk0⟩ := hu
    have := upg_target_e2 (of_decide_eq_true hk0)
    omega

/-- `EqUpg` at every step context. -/
def HEqUpg : Prop := ∀ M ρ rk, StepCtx3 M ρ rk → EqUpg M ρ

/-- **`HQNInputsV3` from the frame lemma, `HEqUpg` and `HQNBadV3`.** -/
theorem hQN_of_eq (hF : HFrameV3) (hE : HEqUpg) (hB : HQNBadV3) : HQNInputsV3 :=
  hQN_of_res6 hF fun M ρ rk C r L hlen hL h1 hx2 hqr br hro =>
    ⟨fun _ => qnUpgR_of_eq C hlen h1 (hE M ρ rk C), hB M ρ rk C r L hlen hL h1 hx2 hqr br hro⟩

/-- **A source without bad calls at the seed**: `QnInputsV3` from the frame lemma and `KeepUpg` of the matrix. -/
theorem qnInputs_of_clean_keep (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) {r L : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0) (hqr : par M 0 (r + L) ≠ some r)
    {br : T} (hro : ρ.o r = psi (ρ.v r) br z)
    (hclean : ∀ i, ¬ BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i)
    (hK : KeepUpg M ρ) :
    QnInputsV3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br :=
  qnInputs_of_clean hF C hlen hL h1 hx2 hqr hro hclean (qnUpgR_of_keep C hlen h1 hx2 hqr hro hK)

/-- **The `t = 1` step** (`ExpOutV3 1`) from the frame lemma, the `q = r` inputs, `HKeepUpg` and `HQNBadV3`. -/
theorem expOut1_of_keep (hF : HFrameV3) (hQR : HQRInputsStepV3) (hK : HKeepUpg) (hB : HQNBadV3) :
    ExpOutV3 1 :=
  expOut1_of_res6 hF hQR (hQNRes6_of_keep hK hB)

/-! ## At the last counted child the two hypotheses are the same -/

/-- **At the last counted child, equal values mean a keep frame.** The other case of `step_cases` would make `y`
contain `ψ_s(y)`. -/
theorem keep_of_eq {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {i c : Nat} {L R : List Nat}
    (hi : i < M.length) (hch : children M i = L ++ c :: R) (hcb : col M c ≠ bump M i)
    (hcu : ¬ (isUpg M c = true ∧ topped M c = true))
    (hR : ∀ d ∈ R, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true))
    (ho : ρ.o i = ρ.o c) :
    ∃ y, ρ.o c = psi (ρ.v i) y z ∧ y ≠ z ∧ lt (preState M ρ i L) y = true ∧
      (split y (psi (succ (ρ.v i)) z z)).2 = z := by
  have hcm : c ∈ children M i := by rw [hch]; simp
  have hcM := (mem_children hcm).2
  have hframe := o_frame hC hG hi hch hcb hcu hR hcM
  obtain ⟨s, y, hsy⟩ := o_psi_form hC hcM
  have hcot : isOT (psi s y z) = true := by rw [← hsy]; exact hG.ot_o c hcM
  rw [hsy, spArg_single, ho, hsy] at hframe
  have hs : s = ρ.v i := (T.psi.inj hframe).1
  have hstep : y = step (ρ.v i) (preState M ρ i L) s y z := (T.psi.inj hframe).2.1
  rcases step_cases (a := ρ.v i) (b := preState M ρ i L) hcot with ⟨Bq, he⟩ | ⟨_, hlo, hyz, hlt1, _⟩
  · exfalso
    have h1 : y = app Bq (psi s y z) := hstep.trans he
    have h2 := congrArg size h1
    rw [size_app] at h2
    have := size_arg_lt s y z
    omega
  · exact ⟨y, by rw [hsy, hs], hyz, hlt1, by rw [← hs]; exact hlo⟩

/-- **At the last counted child, a keep frame gives equal values.** -/
theorem eq_of_keep {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {i c : Nat} {L R : List Nat}
    (hi : i < M.length) (hch : children M i = L ++ c :: R) (hcb : col M c ≠ bump M i)
    (hcu : ¬ (isUpg M c = true ∧ topped M c = true))
    (hR : ∀ d ∈ R, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true))
    {y : T} (hy : ρ.o c = psi (ρ.v i) y z) (hyz : y ≠ z) (hlt : lt (preState M ρ i L) y = true)
    (hlo : (split y (psi (succ (ρ.v i)) z z)).2 = z) : ρ.o i = ρ.o c := by
  have hcm : c ∈ children M i := by rw [hch]; simp
  have hcM := (mem_children hcm).2
  have hframe := o_frame hC hG hi hch hcb hcu hR hcM
  have hcot : isOT (psi (ρ.v i) y z) = true := by rw [← hy]; exact hG.ot_o c hcM
  rw [hy, spArg_single] at hframe
  have hzy : lt z y = true := by
    cases y with
    | z => exact absurd rfl hyz
    | psi a b c => simp [lt]
  have hpp : psi (ρ.v i) z z < psi (ρ.v i) y z := psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, hzy⟩)
  have htr : lt (preState M ρ i L) y = true ∧ lt (psi (ρ.v i) z z) (psi (ρ.v i) y z) = true := ⟨hlt, hpp⟩
  have hst : step (ρ.v i) (preState M ρ i L) (ρ.v i) y z = y := by
    unfold step
    rw [if_pos htr, H_eq hcot, if_pos hlo, app_z_right]
    have := split_app (psi (succ (ρ.v i)) z z) y
    rw [hlo, app_z_right] at this
    exact this
  rw [hframe, hst, hy]

/-- **`KeepUpg` gives `EqUpg` at the last counted child.** -/
theorem eqUpg_last_of_keep {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) (hK : KeepUpg M ρ)
    {i c : Nat} {L R : List Nat}
    (hi : i < M.length) (hch : children M i = L ++ c :: R) (hcb : col M c ≠ bump M i)
    (hcu : ¬ (isUpg M c = true ∧ topped M c = true))
    (hR : ∀ d ∈ R, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true))
    (ho : ρ.o i = ρ.o c) : upg M c = some i := by
  obtain ⟨y, hy, hyz, hlt, hlo⟩ := keep_of_eq hC hG hi hch hcb hcu hR ho
  exact hK i hi L c R hch ⟨hcb, hcu⟩ y hy hyz hlt hlo

#print axioms keep_of_eq
#print axioms eq_of_keep
#print axioms eqUpg_last_of_keep
#print axioms qnUpgR_of_keep
#print axioms hQN_of_keep
#print axioms qnInputs_of_clean_keep
#print axioms qnUpgR_of_eq
#print axioms hQN_of_eq
#print axioms expOut1_of_keep

end Ytosk.AT1
