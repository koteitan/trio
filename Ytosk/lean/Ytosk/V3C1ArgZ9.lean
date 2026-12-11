/-
**The C1 chain without the level field** (2026-12-11).

The field of `nn` in `ArgChZ2` (`v_T(b) = v_M(b)`, or `P_1(b) = c`, or row 2 of `b` is `0` and `v(k) ≤ v(c)` for every
target `k` of `b`) holds at every stop of the chain from `c₀` (`lev_field_Z9`):
* row 2 of `b` nonzero: `P_1(b) = c` (`par1_of_rowJ`); row 2 zero without an upgrade: no target;
* `v(b)` off `D = DepS M {v(q)}`: `v_T(b) = v_M(b)` (`c1_off`);
* `v(b)` in `D`: the target is `q` or `b + 1` (`c1_depv_e2zero`).  At `q`, `P_1(b) = r` and `v(q) ≤ v(c₀) ≤ v(c)`
  (`c1_upg_target`, `HSibColV3`, as in `argZ2_of_Z4`).  At `b + 1`, let `m = P_1(b)`; `b + 1` is a child of `m`.
  If `m` is at or above `c₀` then `m = r` (row 0 grows by `1` along the path from `r` to `x`), as before.  If `m = c`,
  `P_1(b) = c`.  Otherwise `m` lies on the chain strictly above `c`; let `c'` be the child of `m` on the path to `b`.
  `P_1(b) = m` gives `e1(b) ≤ e1(c')`, `R1S` gives `e1(c') ≤ e1(m) + 1 ≤ e1(b)`, and `SibDec` gives
  `col(b + 1) ≤ col(c')`; with `Z2`, `col(c') = col(b + 1) = (e0(m) + 1, e1(b), 1)`.  The same-column siblings
  `c' < b + 1` have `v(b + 1) ≤ v(c')` (`sibColW_far`), and `v(c') ≤ v(c)` along the chain (`v_le_of_trig`).
So the chain `ArgChZ9` has no level field; the leaf `C1ArgChZ9` keeps only the field `B < arg_T(b)` of the `tt`
frames.  Top theorems `translation_order_res89`, `translation_surj_res99`.
-/
import Ytosk.V3C1ArgZ8

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- An ancestor of `b` other than `b` is an ancestor of the parent of `b`. -/
theorem anc0_par_inv {M : Mat} {a b c : Nat} (h : Anc0 M a b) (hne : a ≠ b) (hp : par M 0 b = some c) :
    Anc0 M a c := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp' hA =>
    rw [hp] at hp'
    cases hp'
    exact hA

/-- **The chain of frames below `c₀` without the level field.** -/
inductive ArgChZ9 (N M : Mat) (τ ρ : Valn) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ9 N M τ ρ c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) → ArgChZ9 N M τ ρ c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ9 N M τ ρ b → ArgChZ9 N M τ ρ c

section
variable {N M : Mat} {τ ρ : Valn} {r q x c0 : Nat} (hX : SInvX M) (hJ : RowJ M) (hSD : SibDec M)
  (hW : SibColW M ρ) (hlen : x + 1 = M.length) (hqx : par M 0 x = some q) (hpq0 : par M 0 q = some r)
  (hnq : ¬ Counted M r q) (hAx : Anc0 M r x) (hpc0 : par M 0 c0 = some r)
  (hoff : ∀ i, i < x → ¬ DepS M (SVq q) false i → τ.v i = ρ.v i)
  (hdv : ∀ b, b < x → b ≠ q → entry M 2 b = 0 → DepS M (SVq q) false b →
    upg M b = some q ∨ (upg M b = some (b + 1) ∧ DepS M (SVq q) false (b + 1)))
  (hp1q : ∀ b, upg M b = some q → par M 1 b = some r)
  (H : ∀ b k, Anc0 M c0 b → par M 1 b = some r → upg M b = some k → ρ.v k ≤ ρ.v c0)
include hX hJ hSD hW hlen hqx hpq0 hnq hAx hpc0 hoff hdv hp1q H

/-- **The level field at a stop of the chain from `c₀`.** -/
theorem lev_field_Z9 {c b : Nat} (hAc : Anc0 M c0 c) (hmono : ∀ a, Anc0 M c0 a → Anc0 M a c → ρ.v a ≤ ρ.v c)
    (hcq : c ≠ q) (hbm : b ∈ CL M c) :
    τ.v b = ρ.v b ∨ par M 1 b = some c ∨ (entry M 2 b = 0 ∧ ∀ k, upg M b = some k → ρ.v k ≤ ρ.v c) := by
  have hbc : par M 0 b = some c := (mem_children_iff.mp (cl_mem_children hbm)).2
  have hAb : Anc0 M c0 b := Anc0.step hbc hAc
  have hbq : b ≠ q := by
    intro hbq'
    subst hbq'
    have hcr : c = r := Option.some.inj (hbc.symm.trans hpq0)
    subst hcr
    exact hnq (of_decide_eq_true (List.mem_filter.mp hbm).2)
  have hbx : b < x := by
    have := (mem_children (cl_mem_children hbm)).2
    rcases Nat.lt_or_ge b x with h | h
    · exact h
    · exfalso
      have hbx' : b = x := by omega
      subst hbx'
      exact hcq (Option.some.inj (hbc.symm.trans hqx))
  have hvc0 : ρ.v c0 ≤ ρ.v c := hmono c0 (Anc0.refl c0) hAc
  by_cases h2 : entry M 2 b = 0
  swap
  · exact Or.inr (Or.inl (par1_of_rowJ hX hJ hbm h2))
  rcases Option.eq_none_or_eq_some (upg M b) with hu | ⟨k0, hu⟩
  · exact Or.inr (Or.inr ⟨h2, fun k hk => by rw [hu] at hk; cases hk⟩)
  by_cases hD : DepS M (SVq q) false b
  swap
  · exact Or.inl (hoff b hbx hD)
  rcases hdv b hbx hbq h2 hD with hq' | ⟨hu1, -⟩
  · exact Or.inr (Or.inr ⟨h2, fun k hk => le_trans (H b k hAb (hp1q b hq') hk) hvc0⟩)
  obtain ⟨m, hm1b, hm1k, hcolk, -⟩ := upg_spec hu1
  obtain ⟨hAmb, hmb, he1mb, hbetw⟩ := par1_facts hm1b
  by_cases hmc : m = c
  · exact Or.inr (Or.inl (hmc ▸ hm1b))
  refine Or.inr (Or.inr ⟨h2, fun k hk => ?_⟩)
  obtain rfl := Option.some.inj (hu1.symm.trans hk)
  have h0k := e0_of_col hcolk
  have h1k := e1_of_col hcolk
  have h2k := e2_of_col hcolk
  have hkM : b + 1 < M.length := upg_lt (by omega) hu1
  obtain ⟨hAmk, -, -, -⟩ := par1_facts hm1k
  have hpk : par M 0 (b + 1) = some m := by
    cases hAmk with
    | refl => omega
    | step hp hA =>
      have := par0_eq_of_anc hX hp hA h0k
      rw [this] at hp
      exact hp
  have hkch : b + 1 ∈ children M m := mem_children_iff.mpr ⟨hkM, hpk⟩
  by_cases hc0m : Anc0 M c0 m
  · -- `m` on the chain strictly above `c`: the sibling `c'` of `b + 1` on the path to `b`
    obtain ⟨c', hpc', hAc'b⟩ := anc0_child hAmb (by omega)
    have hc'b : c' ≠ b := by
      intro h
      subst h
      exact hmc (Option.some.inj (hpc'.symm.trans hbc))
    have hAc'c : Anc0 M c' c := anc0_par_inv hAc'b hc'b hbc
    have hv' : ρ.v c' ≤ ρ.v c := hmono c' (Anc0.step hpc' hc0m) hAc'c
    have hc'le := hAc'b.le
    have hc'ch : c' ∈ children M m := mem_children_iff.mpr ⟨by omega, hpc'⟩
    have hc'm : c' ≠ m := by have := par_lt M 0 _ _ hpc'; omega
    have he1 : entry M 1 b ≤ entry M 1 c' := hbetw c' (Anc0.step hpc' (Anc0.refl m)) hAc'b hc'm hc'b
    have hr1 : entry M 1 c' ≤ entry M 1 m + 1 := hX.r1s c' m hpc'
    have hr0 : entry M 0 c' = entry M 0 m + 1 := hX.r0p c' m hpc'
    have hsib : colLe (col M (b + 1)) (col M c') := AQS.sib_colLe hSD hc'ch hkch (by omega)
    have hz1 := hX.z2 c'
    have hz2 := hX.z2 (b + 1)
    simp only [colLe, col_eq_entries] at hsib
    have hcol : col M c' = col M (b + 1) := by
      rw [col_eq_entries, col_eq_entries]
      have e0 : entry M 0 c' = entry M 0 (b + 1) := by omega
      have e1 : entry M 1 c' = entry M 1 (b + 1) := by omega
      have e2 : entry M 2 c' = entry M 2 (b + 1) := by omega
      rw [e0, e1, e2]
    exact le_trans (AC2.sibColW_far hW hSD (b + 1 - c') c' (b + 1) (le_refl _) hc'ch hkch (by omega) hcol) hv'
  · -- `m` above `c₀`: then `m = r`
    have hmc0 : Anc0 M m c0 := (anc0_total hAb hAmb).resolve_left hc0m
    have hmc0' : m ≠ c0 := fun h => hc0m (h ▸ Anc0.refl _)
    have hmr : Anc0 M m r := anc0_par_inv hmc0 hmc0' hpc0
    have hmr' : m = r := by
      by_contra hne
      have hlt : m < r := lt_of_le_of_ne hmr.le hne
      have h1 := anc0_interval hmr r hlt (le_refl _)
      have hrc0 := par_lt M 0 _ _ hpc0
      have hc0b := hAb.le
      have h2' := anc0_interval hAx (b + 1) (by omega) (by omega)
      omega
    rw [hmr'] at hm1b
    exact le_trans (H b (b + 1) hAb hm1b hu1) hvc0

/-- **`ArgChZ2` from `ArgChZ9`** along the chain from `c₀`: `v` does not decrease along the chain. -/
theorem argZ2_of_Z9 :
    ∀ {c : Nat}, ArgChZ9 N M τ ρ c →
      (Anc0 M c0 c ∧ (∀ a, Anc0 M c0 a → Anc0 M a c → ρ.v a ≤ ρ.v c) ∧ c ≠ q) → ArgChZ2 N M τ ρ c := by
  intro c h
  induction h with
  | nil h => intro _; exact ArgChZ2.nil h
  | @nn c b pre hM' hn =>
    rintro ⟨hAc, hmono, hcq⟩
    exact ArgChZ2.nn hM' hn (lev_field_Z9 hX hJ hSD hW hlen hqx hpq0 hnq hAx hpc0 hoff hdv hp1q H hAc hmono hcq
      (by rw [hM']; simp))
  | @tt c b pre hM' ht hF3 _ ih =>
    rintro ⟨hAc, hmono, hcq⟩
    have hbm : b ∈ CL M c := by rw [hM']; simp
    have hbc : par M 0 b = some c := (mem_children_iff.mp (cl_mem_children hbm)).2
    refine ArgChZ2.tt hM' ht hF3 (ih ⟨Anc0.step hbc hAc, fun a ha1 ha2 => ?_, ?_⟩)
    · by_cases hab : a = b
      · rw [hab]
      · exact le_trans (hmono a ha1 (anc0_par_inv ha2 hab hbc)) (v_le_of_trig ht)
    · intro hbq'
      subst hbq'
      have hcr : c = r := Option.some.inj (hbc.symm.trans hpq0)
      subst hcr
      exact hnq (of_decide_eq_true (List.mem_filter.mp hbm).2)
end

/-- **Residual (t2, C1):** `C1ArgChZ8` with the chain `ArgChZ9` (no level field). -/
def C1ArgChZ9 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ pre b, CL M r = pre ++ [b] →
      ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT (M.take (r + L)) τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v r) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true) ∧
      ArgChZ9 (M.take (r + L)) M τ ρ b

/-- **`C1ArgChZ2` from `C1ArgChZ9` and `HSibColV3`.** -/
theorem c1ArgChZ2_of_Z9 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib : HSibColV3)
    (h : C1ArgChZ9 M ρ) : C1ArgChZ2 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  have I := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std C.std C.ne
  by_cases hnil : CL M r = []
  · exact ArgChZ2.nil hnil
  obtain ⟨Lc, c0, hcl⟩ : ∃ Lc c0, CL M r = Lc ++ [c0] :=
    ⟨(CL M r).dropLast, (CL M r).getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
  have hpq0 : par M 0 q = some r := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hnq := c1_q_uncounted hlen hq hqr hpq0 hncl
  have hc0m : c0 ∈ CL M r := by rw [hcl]; simp
  have hc0ch : c0 ∈ children M r := cl_mem_children hc0m
  by_cases ht : ChTrig (ρ.v r) (spArg (ρ.v r) z (sumN (Lc.map ρ.o))) (ρ.v c0) (argT M ρ c0)
  swap
  · exact ArgChZ2.nn hcl ht (Or.inr (Or.inl (c1_par1_child C.std C.ne I hlen hr hq hqr hncl c0 hc0ch)))
  obtain ⟨hB, hZ⟩ := h r L hlen hr q hq hqr hncl hun τ hτ Lc c0 hcl ht
  have hc0q : c0 ≤ q := c1_child_le_q hX hlen hq hpq0 hc0ch
  have hU := sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib M ρ rk C.std C.ne I.cons I.rank I.good)
  have hW := sibColW_of_U hX I.cons I.good hU
  have hcc := c1_child_col C.std C.ne I hlen hr hq hqr hncl
  have H : ∀ b k, Anc0 M c0 b → par M 1 b = some r → upg M b = some k → ρ.v k ≤ ρ.v c0 := by
    intro b k hAb hp1 hu
    rcases c1_upg_target hX hlen hq hpq0 hc0ch hAb hp1 hu with rfl | ⟨hk, h1, h2⟩
    · exact le_refl _
    · exact AC2.sibColW_far hW I.sd (k - c0) c0 k (le_refl _) hc0ch hk h1
        ((hcc c0 hc0ch hc0q).trans (hcc k hk h2).symm)
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx : r + L + 1 = M.length := hlen
  obtain ⟨-, hR1, -, -⟩ := t2_drop_ctxV3 I (C.drop (by omega)) hx
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0ch).2
  have hAx : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hc0q' : c0 ≠ q := by
    intro h'
    subst h'
    exact hnq (of_decide_eq_true (List.mem_filter.mp hc0m).2)
  refine ArgChZ2.tt hcl ht hB (argZ2_of_Z9 hX hJ I.sd hW hlen hq hpq0 hnq hAx hpc0
    (fun i hi => ((c1_off C.std C.ne I hlen hr hq hqr hncl hun hτ hR1) i hi).2)
    (fun b hb hbq h2 hD => c1_depv_e2zero C.std C.ne I hlen hr hq hqr hb hbq h2 hD)
    (fun b hu => ?_) H hZ ⟨Anc0.refl c0, fun a h1 h2 => ?_, hc0q'⟩)
  · obtain ⟨m, hm1b, hm1k, -, -⟩ := upg_spec hu
    exact hm1b.trans (hm1k.symm.trans (c1_par1_q C.std C.ne I hlen hr hq hqr hncl))
  · rw [anc0_antisymm h2 h1]

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ9 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ9 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ9 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ9`** (2026-12-11): the C1 chain has no level field (`c1ArgChZ2_of_Z9`). -/
theorem translation_order_res89
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res83 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z9 C hSib3 (hChZ9 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res99
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res93 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z9 C hSib3 (hChZ9 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

#print axioms translation_order_res89
#print axioms translation_surj_res99

end Ytosk.V3Main.SeedPF
