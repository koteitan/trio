/-
**t = 1, q ≠ r: the witness residual in the form `V < A` (agent T1, 2026-11-15).**

- `cand_e2`: a `v` call of `D` whose bump term is `o(r)` is a bump column (row 2 nonzero).
- `cand_before`: such a column lies before `r` (`bad_before` without the window condition and the bad shape).
- `qnWit_of_V`: `QnWit` (the witness of `TPLoSXIn` is a bad call) from `QnWitV` (at the witness, `v(P₁ i) < o(r)`),
  by `WfQnA19.witness_bad`.
- `hQN_of_res3`: `HQNInputsV3` from `HFrameV3` and `HQNRes3V3` (= `HQNRes2V3` with `wit` replaced by `QnWitV`).
- `qnWitV_of_A`: `QnWitV` is needed only when `c` is a proper ancestor of `P₀(i)` (`QnWitA`): for `c = P₀(i)` the
  subscript of `o(c)` is `v(P₁ i)` itself, and it is below `o(r)` by the shape of the argument.
- `hQN_of_res4`: `HQNInputsV3` from `HFrameV3` and `HQNRes4V3` (the final bundle of this run: `wita`, `vlt`, `kids`,
  `window`, `rest`, and `carry` only with a bad call at the seed).
-/
import Ytosk.V3AT1QnCarry

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- **A candidate is a bump column**: a `v` call `i` of `D` whose bump term is `o(r)` has row 2 nonzero.
Otherwise `i` upgrades to `i + 1`, so `i` is a leaf and its bump term is `ω`, while `o(r) = ψ_μ(b_r)` with
`cof b_r = Ω_{μ+1}`. -/
theorem cand_e2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {i : Nat}
    (hi : i < r + L) (hdi : DepX M (r + L) false i) (hW : bumpW M ρ i = ρ.o r) : entry M 2 i ≠ 0 := by
  have S := C.S
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, _, _, _, _⟩ := qn_setup C hlen h1 hx2 hqr hro
  intro h0
  obtain ⟨_, _, hsh⟩ := dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hdi
  rcases hsh with ⟨_, hu, _, _⟩ | ⟨h2, _⟩
  · have hleaf := leaf_of_upg_next S.r0p hu
    have hch : children M i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have h1' := hleaf c (anc0_of_child hc)
      have h2' := (mem_children hc).1
      omega
    have hbw : bumpW M ρ i = psi z one z := by
      unfold bumpW; rw [hch]; rfl
    rw [hbw, hro] at hW
    have hbr1 : one = br := (T.psi.inj hW).2.1
    have hcb := hHD.cb
    rw [← hbr1] at hcb
    simp [cof, one] at hcb
  · exact h2 h0

/-- **A candidate lies before `r`** (`bad_before` without the window condition and the bad shape). -/
theorem cand_before {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {i : Nat}
    (hi : i < r + L) (hdi : DepX M (r + L) false i) (hW : bumpW M ρ i = ρ.o r) : i < r := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have h2i := cand_e2 C hlen h1 hx2 hqr hro hi hdi hW
  have h1i := (dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hdi).1
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hcb := hHD.cb
  by_contra hnot
  rcases Nat.eq_or_lt_of_le (show r ≤ i by omega) with heq | hlt
  · subst heq
    exact not_depX_v_r1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hdi
  · have hF1 : ∀ i, r < i → i < r + L → DepX M (r + L) true i → ¬ DepX M (r + L) false i →
        lt (ρ.v r) (ρ.v i) = true :=
      fun i h2 h3 h4 h5 => hF1_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 I.cons I.good I.rank i h2 h3 h4 h5
    have hox : ρ.o (r + L) = psi (succ (ρ.v r)) z z :=
      o_last_t1 hlen I.cons I.good h1 (by have := par1_entry_lt h1; omega) hx2
    have hOS := hOS_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq
    have hcof0 := t1_cof0 hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq I.cons I.good I.kd I.td hox hF1 hOS
    have hc : cof (ρ.v i) = .big (ρ.v r) := (hcof0 false i hdi hlt (Or.inl hi)).1
    have hiM : i < M.length := by omega
    have hv : ρ.v i = add (vOpt ρ (par M 1 i)) (psi (ρ.v r) br z) := by
      have hWot : isOT (psi (ρ.v r) br z) = true := by rw [← hro]; exact I.good.ot_o r (by omega)
      rw [(I.cons i hiM).2]
      unfold vRhs
      rw [if_neg h1i, if_neg h2i]
      have e : omega (sumN (one :: (children M i).map (bumpTerm M ρ i))) = bumpW M ρ i := rfl
      rw [e, hW, hro, sf_ot (isOT_add (vOpt_ot I.good hiM) hWot)]
    rw [hv] at hc
    obtain ⟨P, he, _⟩ := add_eq_app_prefix (vOpt ρ (par M 1 i)) (psi (ρ.v r) br z)
    rw [he, cof_app _ (by simp)] at hc
    have hs := not_succ_of_cof_big hcb
    simp [cof, hbr, hs, hcb] at hc
    exact lt_irrefl' _ hc

/-- **At a witness of `TPLoSXIn`, `v(P₁ i) < o(r)`** (the residual that gives `QnWit`). -/
def QnWitV (M : Mat) (ρ : Valn) (r : Nat) (μ ζ : T) : Prop :=
  ∀ c i m s y a, c < M.length - 1 → DepX M (M.length - 1) true c → i < M.length - 1 →
    DepX M (M.length - 1) false i → BadShape1 M i → par M 0 i = some m → Anc0 M c m →
    ρ.o c = psi s y z → (split y (psi (succ s) z z)).2 = z → last y = psi a z z → isSucc a = false →
    OHole a → holeLev y = μ → a = bumpW M ρ i → bumpW M ρ i = ρ.o r → ¬ vOpt ρ (par M 1 i) < s →
    psi (fsD a ζ) z z < psi (succ s) z z →
    vOpt ρ (par M 1 i) < ρ.o r

/-- **`QnWit` from `QnWitV`**: the witness is a bump column (`cand_e2`), `A[ζ]` is a single term (`fsD_here`), and
then the first summand of `v(P₁ i)` lies in the window (`WfQnA19.witness_bad`). -/
theorem qnWit_of_V {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {ζ : T}
    (h : QnWitV M ρ r (ρ.v r) ζ) : QnWit M ρ r (ρ.v r) ζ := by
  have S := C.S
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hlast : M.length - 1 = r + L := by omega
  intro c i m s y a hc hdc hi hdi hbs hm hAcm ho hsp hla hns hO hl ha hW hV hlt
  have hV' := h c i m s y a hc hdc hi hdi hbs hm hAcm ho hsp hla hns hO hl ha hW hV hlt
  rw [hlast] at hi hdi ⊢
  have h1i := (dv_shape hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hdi).1
  have h2i := cand_e2 C hlen h1 hx2 hqr hro hi hdi hW
  exact WfQnA19.witness_bad hi hdi hbs h1i h2i ha hW hV hlt hV'
    ⟨_, _, by rw [hro, fsD_here hbr hHD.cb]⟩

/-- `QnRes2V3` with `wit` replaced by `QnWitV`. -/
structure QnRes3V3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  witv : ∀ m, QnWitV M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m)
  vlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r
  kids : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) →
    StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- The narrowed residual at every actual `t = 1`, `q ≠ r` frame. -/
def HQNRes3V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnRes3V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNInputsV3` from the frame lemma and `HQNRes3V3`.** -/
theorem hQN_of_res3 (hF : HFrameV3) (h : HQNRes3V3) : HQNInputsV3 :=
  hQN_of_res2 hF (fun M ρ rk C r L hlen hL h1 hx2 hqr br hro =>
    let F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
    ⟨fun m => qnWit_of_V C hlen h1 hx2 hqr hro (F.witv m), F.vlt, F.kids, F.window, F.rest, F.carry⟩)

/-- **`QnWitV` at a proper ancestor**: the residual `QnWitV` asked only when `c` is not `P₀(i)` itself. -/
def QnWitA (M : Mat) (ρ : Valn) (r : Nat) (μ ζ : T) : Prop :=
  ∀ c i m s y a, c < M.length - 1 → DepX M (M.length - 1) true c → i < M.length - 1 →
    DepX M (M.length - 1) false i → BadShape1 M i → par M 0 i = some m → Anc0 M c m → c ≠ m →
    ρ.o c = psi s y z → (split y (psi (succ s) z z)).2 = z → last y = psi a z z → isSucc a = false →
    OHole a → holeLev y = μ → a = bumpW M ρ i → bumpW M ρ i = ρ.o r → ¬ vOpt ρ (par M 1 i) < s →
    psi (fsD a ζ) z z < psi (succ s) z z →
    vOpt ρ (par M 1 i) < ρ.o r

/-- **`QnWitV` from `QnWitA`.**  For `c = P₀(i) = P₁(i)` the subscript of `o(c)` is `v(P₁ i)`, and it is below `a = o(r)`
because the argument of `o(c)` has no part below `Ω_{s+1}` and ends with `Ω_a`. -/
theorem qnWitV_of_A {M : Mat} {ρ : Valn} {r : Nat} {μ ζ : T} (hC : Cons M ρ) (hG : Good3 M ρ)
    (h : QnWitA M ρ r μ ζ) : QnWitV M ρ r μ ζ := by
  intro c i m s y a hc hdc hi hdi hbs hm hAcm ho hsp hla hns hO hl ha hW hV hlt
  by_cases hcm : c = m
  · subst hcm
    obtain ⟨m', _, hm', hp1, _⟩ := hbs
    rw [hm] at hm'
    have hmm : c = m' := Option.some.inj hm'
    subst hmm
    have hcM : c < M.length := by omega
    obtain ⟨y', hy'⟩ := o_psi_sub hC hcM
    rw [ho, sf_ot (hG.ot_v c hcM)] at hy'
    have hs : s = ρ.v c := (T.psi.inj hy').1
    have hyz : y ≠ z := by
      intro h0; rw [h0] at hla; simp [last] at hla
    have hge := last_ge_of_lo_z hsp hyz
    rw [hla, psi_lt_psi_z_iff] at hge
    have hsa : s < a := by
      by_contra hn
      exact hge (Or.inl (lt_succ_iff.mpr (not_lt.mp hn)))
    rw [hp1]
    show ρ.v c < ρ.o r
    rw [← hs, ← hW, ← ha]
    exact hsa
  · exact h c i m s y a hc hdc hi hdi hbs hm hAcm hcm ho hsp hla hns hO hl ha hW hV hlt

/-- `QnRes3V3` with `witv` replaced by `QnWitA` (asked only at proper ancestors of `P₀(i)`). -/
structure QnRes4V3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  wita : ∀ m, QnWitA M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m)
  vlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r
  kids : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : (∃ i, BadSet M (r + L) ρ r ((drop1 M (r + L) rk).o r) i) →
    StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- The narrowed residual at every actual `t = 1`, `q ≠ r` frame (the final form of this run). -/
def HQNRes4V3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnRes4V3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNInputsV3` from the frame lemma and `HQNRes4V3`.** -/
theorem hQN_of_res4 (hF : HFrameV3) (h : HQNRes4V3) : HQNInputsV3 :=
  hQN_of_res3 hF (fun M ρ rk C r L hlen hL h1 hx2 hqr br hro =>
    let F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
    ⟨fun m => qnWitV_of_A C.I.cons C.I.good (F.wita m), F.vlt, F.kids, F.window, F.rest, F.carry⟩)

#print axioms cand_e2
#print axioms cand_before
#print axioms qnWit_of_V
#print axioms hQN_of_res3
#print axioms qnWitV_of_A
#print axioms hQN_of_res4

end Ytosk.AT1
