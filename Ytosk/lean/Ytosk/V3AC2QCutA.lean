/-
**V3AC2QCutA (2026-11-16): case C2, `v_N(q) ◁ v_M(q)` and the cut at the subscript `v_M(q)`.**

`V3AC2QCutL.lean` proves the two C2 targets about `r` from the residual `C2QCutL`: the state `X′` of `r` before `q`
in `M[n]` is the state `X_M` of `r` in `M` with one subterm `ψ_a(x) + c` replaced by `Ω_{s′}` (`s′ = v_N(q)`), where
`s′ = a` or `s′ ◁ a`.  Measured: the replaced subscript is always `a = v_M(q)`.

Here the condition on the subscript is proved for `a = v_M(q)`:
- `qnS_lhdE`: `v_N(q) = qnS` is equal to, or `◁`, `v_M(q)`, from the invariant of `M` alone (no open lemma).
  `v_M(q) = v(r) + ω^{S+1}` and `qnS = v(r) + ω^S` (the bump term `1` of the last column `x`, as in `C2_vw_le`).
  `ω^S ⊴ ω^{S+1}` by `brelS_tail`, `brelS_omega`.  A summand of `v(r)` that is absorbed by `ω^{S+1}` and not by `ω^S`
  is `ω^S` itself (`omega_succ_form`: the two powers are `ψ_k(A)` and `ψ_k(A + 1)`), so `v_strong` applies.

So the residual becomes a statement without `◁`:
- `CutA s a₀`, `CutAN s a₀`: the cut that replaces a subterm `ψ_{a₀}(x) + c` with the given subscript `a₀`;
- `C2QCutA`: the low part of `X_M` at `Ω_{s′+1}` is `0`, and `CutAN s′ (v_M(q)) X_M X′`;
- `c2QCutL_of_A`: `C2QCutL` from `C2QCutA`.

Entry points (the types of the hypotheses of `translation_order_res30`):
- `hC2R4_of_cutA`: `hC2R4` from `C2QCutA`;
- `hC2r_QPF_of_below_cutA`, `hC2r_QVF_of_below_cutA`: the fields `C2r` from `T2BelowAtV3U2` and `C2QCutA`;
- `hVF21_of_below_cutA`: `hVF21` from its two other fields, `T2BelowAtV3U2` and `C2QCutA`.
`V3AC2QCutB.lean` proves the first field of `C2QCutA` from the sibling hypothesis `HSibColV3` (residual `C2QCutB`).
-/
import Ytosk.V3AC2QCutL

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-! ## `v_N(q) ⊴ v_M(q)` -/

/-- **`ω^S` and `ω^{S+1}`** have the same subscript and the arguments `A`, `A + 1`. -/
theorem omega_succ_form {S : T} (hS : isOT S = true) (hSz : S ≠ z) :
    ∃ k A, omega S = psi k A z ∧ omega (app S one) = psi k (succ A) z := by
  have hS1 : isOT (app S one) = true := by rw [← add_one_eq_app]; exact isOT_add hS rfl
  cases S with
  | z => exact absurd rfl hSz
  | psi s b c =>
    by_cases hE : psi s b c < E0
    · have hE1 : psi s b (app c one) < E0 := lt_E0_rest hE
      exact ⟨z, psi s b c, omega_small hE, omega_small hE1⟩
    · have hE1 : ¬ psi s b (app c one) < E0 :=
        not_lt_E0_mono (show psi s b c ≤ psi s b (app c one) from le_app_self (psi s b c) one) hE
      have h1 := omega_big hS hE
      have h2 := omega_big (s := s) (b := b) (c := app c one) hS1 hE1
      by_cases hlo : (split b (psi (succ s) z z)).2 = z
      · rw [if_pos hlo] at h1 h2
        refine ⟨s, _, h1, ?_⟩
        show omega (psi s b (app c one)) = _
        rw [h2]
        show _ = psi s (app (app _ c) one) z
        rw [app_assoc]
      · rw [if_neg hlo] at h1 h2
        refine ⟨s, _, h1, ?_⟩
        show omega (psi s b (app c one)) = _
        rw [h2]
        show _ = psi s (app (app _ (psi s b c)) one) z
        rw [app_assoc]
        rfl

/-- **`v_N(q)` is equal to, or `◁`, `v_M(q)`** (`q = P_0(x) ≠ r`): `v_M(q) = v(r) + ω^{S+1}`, `v_N(q) = qnS =
v(r) + ω^S`.  From the invariant of `M` alone. -/
theorem qnS_lhdE {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) : LhdE (qnS M ρ r L q) (ρ.v q) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 q r hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨Txb, _, _, _, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at Txb
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have he2q : entry M 2 q = 1 := I.be q (r + L) hxq Txb
  have he1q : entry M 1 (r + L) = entry M 1 q :=
    e1_of_col (show col M (r + L) = (entry M 0 q + 1, entry M 1 q, 1) from Txb)
  have h1lt := (par2_facts I.z2 (show r + L < M.length by omega) hr).2
  have hp1q : par M 1 q = some r := par1_of_child hpq (by omega)
  have hsplit := split_last_max _ _ (children_sorted M q) hxq
    (fun d hd => by have := (mem_children hd).2; omega)
  set Lq := (children M q).filter (fun d => decide (d < r + L)) with hLqd
  have hbx : bumpTerm M ρ q (r + L) = one := by
    unfold bumpTerm; rw [if_pos Txb, children_last (by omega)]; rfl
  have hqM : q < M.length := by omega
  have hv := (I.cons q hqM).2
  unfold vRhs at hv
  rw [if_neg (by omega), if_neg (by omega), hp1q, hsplit, List.map_append, List.map_singleton, hbx] at hv
  change ρ.v q = sf (add (ρ.v r) (omega (sumN (one :: (Lq.map (bumpTerm M ρ q) ++ [one]))))) at hv
  set S := sumN (one :: Lq.map (bumpTerm M ρ q)) with hSdef
  have hOT : ∀ t ∈ one :: Lq.map (bumpTerm M ρ q), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm I.good q d
  have hSot : isOT S = true := isOT_sumN _ hOT
  have hS1 : sumN (one :: (Lq.map (bumpTerm M ρ q) ++ [one])) = sf (add S one) := by
    simp only [hSdef, sumN, List.foldl_cons, List.foldl_append, List.foldl_nil]
  rw [hS1] at hv
  have hA1 : isOT (add S one) = true := isOT_add hSot rfl
  rw [sf_ot hA1] at hv
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r (by omega)
  have hW : isOT (add (ρ.v r) (omega (add S one))) = true := isOT_add hVot (isOT_omega hA1)
  rw [sf_ot hW] at hv
  -- `v_M(q) = v(r) + ω^{S+1}`, `qnS = v(r) + ω^S`
  have hSz : S ≠ z := sumN_one_cons_ne_z (fun t ht => hOT t (List.mem_cons_of_mem _ ht))
  rw [hv]
  show LhdE (add (ρ.v r) (omega S)) (add (ρ.v r) (omega (add S one)))
  rw [add_one_eq_app]
  obtain ⟨k, A, hf1, hf2⟩ := omega_succ_form hSot hSz
  have hSot1 : isOT (app S one) = true := by rw [← add_one_eq_app]; exact hA1
  have hrel : LhdE (omega S) (omega (app S one)) :=
    brelS_lhdE (brelS_omega hSot hSot1 (brelS_tail brelS_refl hSz))
  have hW' : Single (omega S) := ⟨isOT_omega hSot, k, A, hf1⟩
  have hW1 : Single (omega (app S one)) := ⟨isOT_omega hSot1, k, succ A, hf2⟩
  refine v_strong hVot hW' hW1 hrel ?_
  intro r' hr' hge hlt
  -- a summand between `ω^S` and `ω^{S+1}` is `ω^S`
  obtain ⟨k', e, rfl⟩ := mem_summands hr'
  rw [hf1] at hge
  rw [hf2] at hlt
  have he : psi k' e z = omega S := by
    rcases psi_lt_psi_z_iff.mp hlt with h | ⟨rfl, h⟩
    · exact absurd (psi_lt_psi_z_iff.mpr (Or.inl h)) hge
    · have h1 : e ≤ A := lt_succ_iff.mp h
      have h2 : ¬ e < A := fun h' => hge (psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, h'⟩))
      rw [hf1, le_antisymm h1 (not_lt.mp h2)]
  rw [he]
  rcases hrel with heq | hl
  · exfalso
    rw [hf1, hf2] at heq
    simp only [psi.injEq] at heq
    exact absurd heq.2.1 (ne_of_lt (lt_succ_self A))
  · exact hl

#print axioms omega_succ_form
#print axioms qnS_lhdE

/-! ## The cut at a given subscript -/

/-- **The G3 cut that replaces a subterm with the subscript `a₀`** (inner grammar): `t` is `h` with a subterm
`ψ_{a₀}(x) + c` replaced by `Ω_s`. -/
inductive CutA (s a₀ : T) : T → T → Prop
  | here {x c : T} : CutA s a₀ (psi a₀ x c) (psi s z z)
  | sub {a x c t : T} : CutA s a₀ a t → CutA s a₀ (psi a x c) (psi t z z)
  | arg {a x c t : T} : le s a = true → CutA s a₀ x t → CutA s a₀ (psi a x c) (psi a t z)
  | rest {a x c t : T} : le s a = true → CutA s a₀ c t → CutA s a₀ (psi a x c) (psi a x t)

/-- The same cut in the state grammar: a top-level summand itself is not the position. -/
inductive CutAN (s a₀ : T) : T → T → Prop
  | sub {a x c t : T} : CutA s a₀ a t → CutAN s a₀ (psi a x c) (psi t z z)
  | arg {a x c t : T} : CutA s a₀ x t → CutAN s a₀ (psi a x c) (psi a t z)
  | rest {a x c t : T} : CutAN s a₀ c t → CutAN s a₀ (psi a x c) (psi a x t)

theorem cutL_of_cutA {s a₀ h t : T} (hl : s = a₀ ∨ Lhd z s a₀) (hc : CutA s a₀ h t) : CutL s h t := by
  induction hc with
  | here => exact CutL.here hl
  | sub _ ih => exact CutL.sub ih
  | arg hsa _ ih => exact CutL.arg hsa ih
  | rest hsa _ ih => exact CutL.rest hsa ih

theorem cutLN_of_cutAN {s a₀ h t : T} (hl : s = a₀ ∨ Lhd z s a₀) (hc : CutAN s a₀ h t) : CutLN s h t := by
  induction hc with
  | sub h => exact CutLN.sub (cutL_of_cutA hl h)
  | arg h => exact CutLN.arg (cutL_of_cutA hl h)
  | rest _ ih => exact CutLN.rest ih

/-- **Residual (C2): the state before `q` in `M[n]` is the state of `r` in `M` with the subterm at the subscript
`v_M(q)` replaced by `Ω_{s′}`.**  `X′` is the state after the counted children `CL M r` with their values in `M[n]`,
`X_M` the state with their values in `M`, `s′ = qnS = v_N(q)`.  The low part of `X_M` at `Ω_{s′+1}` is `0`, and
`CutAN s′ (v_M(q)) X_M X′`. -/
def C2QCutA (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).2 = z ∧
      CutAN (qnS M ρ r L q) (ρ.v q) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)))
        (spArg (ρ.v r) z (sumN ((CL M r).map σ.o)))

/-- **`C2QCutL` from `C2QCutA`**: the condition on the replaced subscript is `qnS_lhdE`. -/
theorem c2QCutL_of_A {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hA : C2QCutA M ρ r L q) : C2QCutL M ρ r L q := by
  intro n hn σ hCN hGN
  obtain ⟨hlo, hc⟩ := hA n hn σ hCN hGN
  exact ⟨hlo, cutLN_of_cutAN (qnS_lhdE C.std C.ne (coreW C.S C.I) hlen hr hq hqr) hc⟩

#print axioms cutL_of_cutA
#print axioms cutLN_of_cutAN
#print axioms c2QCutL_of_A

/-! ## Entry points -/

/-- **`C2QCutL` at every C2 configuration** from the residual `C2QCutA`. -/
theorem hL_of_A (hA : T2AtV3 (fun M ρ => C2At C2QCutA M ρ)) : T2AtV3 (fun M ρ => C2At C2QCutL M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QCutL_of_A C hlen hr hq hqr (hA M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The hypothesis `hC2R4`** of `translation_order_res30` from the residual `C2QCutA` alone. -/
theorem hC2R4_of_cutA (hA : T2AtV3 (fun M ρ => C2At C2QCutA M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  hC2R4_of_cutL (hL_of_A hA)

/-- **The field `C2r` of `SeedPFResV3R19`** from the open lemma `T2BelowAtV3U2` and the residual `C2QCutA`. -/
theorem hC2r_QPF_of_below_cutA (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hA : T2AtV3 (fun M ρ => C2At C2QCutA M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_below_cutL hBXU2 (hL_of_A hA)

/-- **The field `C2r` of `SeedVFResV3R21`** from the open lemma `T2BelowAtV3U2` and the residual `C2QCutA`. -/
theorem hC2r_QVF_of_below_cutA (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hA : T2AtV3 (fun M ρ => C2At C2QCutA M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_below_cutL hBXU2 (hL_of_A hA)

/-- **The hypothesis `hVF21`** from its two other fields, the open lemma `T2BelowAtV3U2` and the residual
`C2QCutA`. -/
theorem hVF21_of_below_cutA (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hA : T2AtV3 (fun M ρ => C2At C2QCutA M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below_cutL hBXU2 (hL_of_A hA) hqr hqn

#print axioms hL_of_A
#print axioms hC2R4_of_cutA
#print axioms hC2r_QPF_of_below_cutA
#print axioms hC2r_QVF_of_below_cutA
#print axioms hVF21_of_below_cutA

end Ytosk.AC2
