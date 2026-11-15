/-
**t = 1, q ≠ r: `HQNInputsV3` from a narrower bundle (agent T1, 2026-11-15).**

Of the seven fields of `QnInputsV3`, one is proved and two are reduced.

0. `before` (a bad call lies before `r`): proved, `bad_before`.  `i = r` is excluded because `v(r)` is not in `D`
   (`not_depX_v_r1`); `r < i` because the values of `D` after `r` have cofinality `Ω_{μ+1}` (`t1_cof0`), while the
   last summand of `v(i)` is `o(r) = ψ_μ(b_r)`, of cofinality `ω`.

1. `inn` (the closure claim `TPLoSXIn`): a call `c` where the low-part comparison fails at `ζ` and a `TPLoSX`
   witness `i` exists lies in the closure `DepXB` of the bad calls at `ζ`.  It is split into
   - `QnWit`: the witness `i` is itself a bad call (`BadSet`); by `WfQnA19.witness_bad` this is `v(P₁ i) < o(r)` and
     row 2 of `i` nonzero;
   - the climb (`climb`, proved): if `i` is a bad call with `i < r` and its bump grandchildren in `D` at or after `r`
     (`bad_before` and the field `kids`), then every call of `D` at a column that is not a proper row-0 descendant of `i` lies
     in the closure of the bad calls.  Reason: `x` is a proper descendant of `i`; a dependency leaves the subtree of
     `i` only through `o(i) → o(P₀ i)`, and `o(i)` is reached only from `v(i)` because `i` has no counted child.
2. `step` (`StepT1B PnV3`, all 23 fields of `Inv3V3` at `M[n]`): reduced to `StepT1Carry` (the 8 fields of
   `CarryV3` and `RootP`).  `cons`, `good` are hypotheses of the step, `rank` is `rk_gexp_t1`, `rootS` is
   `rootS_of_good`, and the 8 frame fields with `tp1`, `tp1w` come from `HFrameV3` (`frameAtN_of_glob`), because
   `M[n]` is standard.

`hQN_of_res`: `HQNInputsV3` from `HFrameV3` and `HQNResV3`.
-/
import Ytosk.V3QRStepV3
import Ytosk.WfQnA19

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- **A bad call lies before `r`** (field `before` of `QnInputsV3`).  `i = r` is excluded because `v(r)` is not in
`D`; `r < i` because the values of `D` after `r` have cofinality `Ω_{μ+1}` (`t1_cof0`), while the last summand of
`v(i)` is `o(r) = ψ_μ(b_r)`, of cofinality `ω`. -/
theorem bad_before {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {ζ : T} {i : Nat}
    (hB : BadSet M (r + L) ρ r ζ i) : i < r := by
  have S := C.S
  have I := C.I
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hrx : r < r + L := par_lt M 1 (r + L) r h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  obtain ⟨hi, hdi, _, h1i, h2i, hW, _⟩ := hB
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
    have hcof : ∀ b i, DepX M (r + L) b i → r < i → (i < r + L ∨ (i = r + L ∧ b = true)) →
        cof (valB ρ b i) = .big (ρ.v r) := fun b i hD hri hp => (hcof0 b i hD hri hp).1
    obtain ⟨hcb, hbr⟩ := hcb_of_cof hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good hOS hcof h1 hx2 hqr
      S.r12 S.bumpE2 hro
    have hc := hcof false i hdi hlt (Or.inl hi)
    have hiM : i < M.length := by omega
    have hv : ρ.v i = add (vOpt ρ (par M 1 i)) (psi (ρ.v r) br z) := by
      have hWot : isOT (psi (ρ.v r) br z) = true := by rw [← hro]; exact I.good.ot_o r (by omega)
      rw [(I.cons i hiM).2]
      unfold vRhs
      rw [if_neg h1i, if_neg h2i]
      have e : omega (sumN (one :: (children M i).map (bumpTerm M ρ i))) = bumpW M ρ i := rfl
      rw [e, hW, hro, sf_ot (isOT_add (vOpt_ot I.good hiM) hWot)]
    have hc' : cof (ρ.v i) = .big (ρ.v r) := hc
    rw [hv] at hc'
    obtain ⟨P, he, _⟩ := add_eq_app_prefix (vOpt ρ (par M 1 i)) (psi (ρ.v r) br z)
    rw [he, cof_app _ (by simp)] at hc'
    have hs := not_succ_of_cof_big hcb
    simp [cof, hbr, hs, hcb] at hc'
    exact lt_irrefl' _ hc'

/-- **The climb.** `i`: a column of `B` with no counted child, row 2 nonzero, counted at its parent `m`, and `x` a
proper row-0 descendant of `i`.  Every call of `D` is at a proper descendant of `i` or in the closure of `B`. -/
theorem climb {M : Mat} {x i m : Nat} {B : Nat → Prop} (hBi : B i) (hm : par M 0 i = some m)
    (hCLi : CL M i = []) (hcnt : Counted M m i) (h2i : entry M 2 i ≠ 0)
    (hix : Anc0 M i x) (hne : x ≠ i) :
    ∀ {b : Bool} {c : Nat}, DepX M x b c → (Anc0 M i c ∧ c ≠ i) ∨ DepXB M B b c := by
  intro b c h
  induction h with
  | leaf => exact Or.inl ⟨hix, hne⟩
  | @ochild i' c hc hcb hcu _ ih =>
    rcases ih with ⟨hA, hci⟩ | hB
    · have hp : par M 0 c = some i' := (mem_children_iff.mp hc).2
      have hAi : Anc0 M i i' := anc0_par hA (fun h => hci h.symm) hp
      by_cases hii : i' = i
      · exfalso
        subst hii
        have hmem : c ∈ CL M i' := by
          unfold CL
          exact List.mem_filter.mpr ⟨hc, decide_eq_true ⟨hcb, hcu⟩⟩
        rw [hCLi] at hmem
        exact absurd hmem (List.not_mem_nil)
      · exact Or.inl ⟨hAi, hii⟩
    · exact Or.inr (DepXB.ochild hc hcb hcu hB)
  | ov _ ih => exact ih.imp id DepXB.ov
  | @vpar i' m' h1 hp _ ih =>
    rcases ih with ⟨hA, _⟩ | hB
    · have h2 : Anc0 M m' i' := anc0_of_par M 1 m' i' hp
      have hlt := par_lt M 1 i' m' hp
      have hle := hA.le
      exact Or.inl ⟨hA.trans h2, by omega⟩
    · exact Or.inr (DepXB.vpar h1 hp hB)
  | @vupg i' k' h1 h2 hu _ ih =>
    rcases ih with ⟨hA, hki⟩ | hB
    · obtain ⟨_, _, _, _, hcase⟩ := upg_spec hu
      have hle := hA.le
      rcases hcase with hk | ⟨hAk, hlt⟩
      · by_cases hii : i' = i
        · exact absurd (hii ▸ h2) h2i
        · exact Or.inl ⟨anc_between hA i' (by omega) (by omega), hii⟩
      · exact Or.inl ⟨hA.trans hAk, by omega⟩
    · exact Or.inr (DepXB.vupg h1 h2 hu hB)
  | @vbump i' j' k' h1 h2 hj hjb hk _ ih =>
    rcases ih with ⟨hA, hki⟩ | hB
    · have hpk : par M 0 k' = some j' := (mem_children_iff.mp hk).2
      have hpj : par M 0 j' = some i' := (mem_children_iff.mp hj).2
      have hAj : Anc0 M i j' := anc0_par hA (fun h => hki h.symm) hpk
      by_cases hji : j' = i
      · exfalso
        subst hji
        rw [hm] at hpj
        have : m = i' := Option.some.inj hpj
        subst this
        exact hcnt.1 hjb
      · have hAi : Anc0 M i i' := anc0_par hAj (fun h => hji h.symm) hpj
        by_cases hii : i' = i
        · subst hii; exact Or.inr (DepXB.leaf hBi)
        · exact Or.inl ⟨hAi, hii⟩
    · exact Or.inr (DepXB.vbump h1 h2 hj hjb hk hB)

/-- **The witness of `TPLoSXIn` is a bad call** (the residual that replaces the closure claim). -/
def QnWit (M : Mat) (ρ : Valn) (r : Nat) (μ ζ : T) : Prop :=
  ∀ c i m s y a, c < M.length - 1 → DepX M (M.length - 1) true c → i < M.length - 1 →
    DepX M (M.length - 1) false i → BadShape1 M i → par M 0 i = some m → Anc0 M c m →
    ρ.o c = psi s y z → (split y (psi (succ s) z z)).2 = z → last y = psi a z z → isSucc a = false →
    OHole a → holeLev y = μ → a = bumpW M ρ i → bumpW M ρ i = ρ.o r → ¬ vOpt ρ (par M 1 i) < s →
    psi (fsD a ζ) z z < psi (succ s) z z →
    BadSet M (M.length - 1) ρ r ζ i

/-- **`TPLoSXIn` from `QnWit` and the positions of the bad calls.** -/
theorem tpLoSXIn_of_wit {M : Mat} {ρ : Valn} {r x : Nat} {μ ζ : T} (S : SInv M) (hx : x + 1 = M.length)
    (hx2 : entry M 2 x = 0) {q : Nat} (hq : par M 0 x = some q) (h1 : par M 1 x = some r)
    (hwit : QnWit M ρ r μ ζ)
    (hBr : ∀ i, BadSet M x ρ r ζ i → i < r)
    (hKr : ∀ i, BadSet M x ρ r ζ i → ∀ j ∈ children M i, col M j = bump M i →
      ∀ k ∈ children M j, DepX M x true k → r ≤ k) :
    WfQnH3.TPLoSXIn M ρ r μ ζ := by
  have hlast : M.length - 1 = x := by omega
  intro c i m s y a hc hdc hi hdi hbs hm hAcm ho hsp hla hns hO hl ha hW hV hlt
  have hB := hwit c i m s y a hc hdc hi hdi hbs hm hAcm ho hsp hla hns hO hl ha hW hV hlt
  rw [hlast] at hc hdc hi hdi hB ⊢
  have hir : i < r := hBr i hB
  have hrx : r < x := par_lt M 1 x r h1
  have h2i : entry M 2 i ≠ 0 := hB.2.2.2.2.1
  obtain ⟨_, _, hsh⟩ := dv_shape hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hq hi hdi
  rcases hsh with ⟨h0, _⟩ | ⟨_, Lc, K, j, k, hch, hjb, hchj, hdk, _, _⟩
  · exact absurd h0 h2i
  have hj : j ∈ children M i := by rw [hch]; simp
  have hk : k ∈ children M j := by rw [hchj]; simp
  have hrk : r ≤ k := hKr i hB j hj hjb k hk hdk
  have hAik : Anc0 M i k := (anc0_of_child hj).trans (anc0_of_child hk)
  have hAir : Anc0 M i r := anc_between hAik r (by omega) hrk
  have hAix : Anc0 M i x := hAir.trans (anc0_of_par M 1 r x h1)
  obtain ⟨m', Lm, hm', _, hCLi, hCLm, _⟩ := hbs
  rw [hm] at hm'
  have hmm : m = m' := Option.some.inj hm'
  subst hmm
  have hcnt : Counted M m i := by
    have hmem : i ∈ CL M m := by rw [hCLm]; simp
    unfold CL at hmem
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  rcases climb (B := BadSet M x ρ r ζ) hB hm hCLi hcnt h2i hAix (by omega) hdc with ⟨hA, _⟩ | h
  · exfalso
    have h3 := hA.le
    have h4 := hAcm.le
    have h5 := par_lt M 0 i m hm
    omega
  · exact h

/-- **The carried part of the step**: `WfQnA8.StepT1B` with the conclusion `PnV3` replaced by the 8 carried fields
and the order of the roots. -/
def StepT1Carry (M : Mat) (r L d0 : Nat) (ρ : Valn) (μ br seed : T) (B : Nat → Nat → Prop) : Prop :=
  ∀ n, 2 ≤ n → ∀ ρP σ : Valn, Cons (TRIO.gexp M r L d0 0 (n - 1)) ρP →
    Good3 (TRIO.gexp M r L d0 0 (n - 1)) ρP → PnV3 (TRIO.gexp M r L d0 0 (n - 1)) ρP →
    Cons (TRIO.gexp M r L d0 0 n) σ → Good3 (TRIO.gexp M r L d0 0 n) σ →
    (∀ i, i < (TRIO.gexp M r L d0 0 n).length → ¬ (i < r + L ∧ DepXB M (B n) true i) →
      σ.o i = (glueZ M (r + L) ρ (shiftV ρP L) (fun _ => gamS μ br seed (n - 2))).o i) →
    (∀ i, i < (TRIO.gexp M r L d0 0 n).length → ¬ (i < r + L ∧ DepXB M (B n) false i) →
      σ.v i = (glueZ M (r + L) ρ (shiftV ρP L) (fun _ => gamS μ br seed (n - 2))).v i) →
    CarryV3 (TRIO.gexp M r L d0 0 n) σ ∧ RootP (TRIO.gexp M r L d0 0 n) σ

/-- **`StepT1B PnV3` from the carried part and the frame fields of `M[n]`.** -/
theorem stepT1B_of_carry {M : Mat} {r L d0 : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (S : SInv M)
    (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    {ρ : Valn} {rkM : Bool → Nat → Nat} (hRM : Rk M rkM) (hFr : FrameAtN M r L d0)
    {μ br seed : T} {B : Nat → Nat → Prop} (h : StepT1Carry M r L d0 ρ μ br seed B) :
    WfQnA8.StepT1B PnV3 M r L d0 ρ μ br seed B := by
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  intro n hn ρP σ hCP hGP hPP hCN hGN ho hv
  obtain ⟨K, hP⟩ := h n hn ρP σ hCP hGP hPP hCN hGN ho hv
  obtain ⟨rk, hR⟩ := rk_gexp_t1 hlen hL hA hd0e S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h1 hx2 hRM n (by omega)
  obtain ⟨F, hTP, hTPW⟩ := hFr n hn σ rk hCN hR hGN
  exact ⟨rk, inv3V3_of_parts hCN hGN hR (rootS_of_good hCN hGN) hP K F hTP hTPW⟩

/-- `QnInputsV3` without `before`, with the closure claim `inn` replaced by `QnWit` and the step `step` by its
carried part. -/
structure QnResV3 (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (r L d0 : Nat) (br : T) : Prop where
  wit : ∀ m, QnWit M ρ r (ρ.v r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m)
  vlt : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → vOpt ρ (par M 1 i) < ρ.o r
  kids : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → ∀ j ∈ children M i,
      col M j = bump M i → ∀ k ∈ children M j, DepX M (r + L) true k → r ≤ k
  window : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), ¬ q < fsD (ρ.o r) (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) → q < ρ.o r →
        Lhd z q (ρ.o r)
  rest : WfQnA15.ResT1Bv M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))
  carry : StepT1Carry M r L d0 ρ (ρ.v r) br ((drop1 M (r + L) rk).o r)
      (fun n => BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) (n - 2)))

/-- The narrowed residual at every actual `t = 1`, `q ≠ r` frame. -/
def HQNResV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → ∀ r L, r + L + 1 = M.length → 0 < L →
    par M 1 (r + L) = some r → entry M 2 (r + L) = 0 → par M 0 (r + L) ≠ some r →
      ∀ br, ρ.o r = psi (ρ.v r) br z →
        QnResV3 M ρ rk r L (entry M 0 (r + L) - entry M 0 r) br

/-- **`HQNInputsV3` from the frame lemma and the narrowed residual.** -/
theorem hQN_of_res (hF : HFrameV3) (h : HQNResV3) : HQNInputsV3 := by
  intro M ρ rk C r L hlen hL h1 hx2 hqr br hro
  have F := h M ρ rk C r L hlen hL h1 hx2 hqr br hro
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by
    have := anc0_e0_lt hA (by omega); omega
  have hFr := WfExQ3.frameAtN_of_glob hF C.std hlen hL h1 hx2
  have hBr : ∀ m i, BadSet M (r + L) ρ r (gamS (ρ.v r) br ((drop1 M (r + L) rk).o r) m) i → i < r :=
    fun _ _ hB => bad_before C hlen h1 hx2 hqr hro hB
  exact ⟨fun m => tpLoSXIn_of_wit C.S hlen hx2 hq h1 (F.wit m) (hBr m) (F.kids m),
    F.vlt, hBr, F.kids, F.window, F.rest,
    stepT1B_of_carry hlen hL hd0e C.S h1 hx2 C.I.rank hFr F.carry⟩

#print axioms bad_before
#print axioms climb
#print axioms tpLoSXIn_of_wit
#print axioms stepT1B_of_carry
#print axioms hQN_of_res

end Ytosk.AT1
