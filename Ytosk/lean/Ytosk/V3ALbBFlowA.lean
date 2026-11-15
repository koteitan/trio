/-
**lb-t2-bump, case C1: the frame rules with the relation for every `k` (2026-11-15, agent LbB).**

The predicates of V3ALbBFlow are stated for one `k`. As statements about terms, the rule of the last counted child
is false with the premise for one `k` (V3ALbBRuleC, counterexample), and the counterexamples violate the premise
at another `k` (`k = 0`). Here the predicates carry the relation for every `k`:

- `SVall d` : `∀ k, fsD(v_M(d), k) < shf^k(v_T(d))`,
- `SAall d` : `∀ k, fsD(o_M(d), k) < sh^k(o_T(d))` for `d ≠ r`, and `∀ k, fsD(X_M, k) < sh^k(X₁)` for `d = r`.

- `C1RuleCA`, `C1RuleBA` : the two frame rules for `SVall`, `SAall`. They follow from `C1RuleC`, `C1RuleB`
  (`c1RuleCA_of`, `c1RuleBA_of`): the premise is stronger and the conclusion is the conjunction over `k`.
- `bumpC1Star_of_rulesA` : `C1Form`, `C1RuleCA`, `C1RuleBA` give `BumpC1Star`.
- `hCntRoot2Bump_of_leavesA` : `HCntRoot2Bump` from the order residuals and `C1RuleCA`, `C1RuleBA`, `BumpBase SubC2`.

Brute force of the term form with the premise for every `k`: agents/…/lb-t2-bump/bump-c/c1-rules/test_allk.py.
-/
import Ytosk.V3ALbBRuleC

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The relation on the `v` values along the old chain, for every `k`. -/
def SVall (M : Mat) (ρ τ : Valn) (r L q : Nat) (d : Nat) : Prop :=
  ∀ k, fsD (ρ.v d) (natT k) < tqN (ρ.v r) (qnS M ρ r L q) (τ.v d) k

/-- The relation on the `o` values along the old chain, for every `k`; at `r` it is stated on the arguments. -/
def SAall (M : Mat) (ρ τ : Valn) (r L q : Nat) (d : Nat) : Prop :=
  if d = r then
    ∀ k, fsD (argT M ρ r) (natT k) < shIt (ρ.v r) (qnS M ρ r L q) (argT (M.take (r + L)) τ r) k
  else ∀ k, fsD (ρ.o d) (natT k) < shIt (ρ.v r) (qnS M ρ r L q) (τ.o d) k

/-- **The rule of the last counted child** for `SVall`, `SAall` (case C1). -/
def C1RuleCA : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ w j, w < r + L → j ∈ children M w → j < r + L → Counted (M.take (r + L)) w j →
      (∀ j' ∈ children M w, j < j' → j' < r + L → ¬ Counted (M.take (r + L)) w j') → HighD M r j →
      (FPV M (r + L) (SVall M ρ τ r L q) j ∨ FPA M (r + L) (SAall M ρ τ r L q) j) →
      SAall M ρ τ r L q w

/-- **The rule of the last bump child** for `SVall`, `SAall` (case C1). -/
def C1RuleBA : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ w j k', w < r + L → HighD M r w → w ≠ q → j ∈ children M w → col M j = bump M w →
      (∀ j' ∈ children M w, j < j' → j' < r + L → col M j' ≠ bump M w) → j ≠ q → k' ∈ children M j →
      (∀ k'' ∈ children M j, k'' ≤ k') → HighD M r k' →
      (FPV M (r + L) (SVall M ρ τ r L q) k' ∨ FPA M (r + L) (SAall M ρ τ r L q) k') →
      SVall M ρ τ r L q w

/-- The alternative of the flow for every `k` gives the alternative for one `k`. -/
theorem fp_of_all {M : Mat} {ρ τ : Valn} {r L q : Nat} (k : Nat) {j : Nat}
    (h : FPV M (r + L) (SVall M ρ τ r L q) j ∨ FPA M (r + L) (SAall M ρ τ r L q) j) :
    FPV M (r + L) (SVk M ρ τ r L q k) j ∨ FPA M (r + L) (SAk M ρ τ r L q k) j := by
  rcases h with ⟨hc, hSV, hCL⟩ | ⟨hc, hSA⟩
  · exact Or.inl ⟨hc, hSV k, hCL⟩
  · refine Or.inr ⟨hc, ?_⟩
    unfold SAall at hSA
    unfold SAk
    by_cases hjr : j = r
    · rw [if_pos hjr] at hSA ⊢; exact hSA k
    · rw [if_neg hjr] at hSA ⊢; exact hSA k

/-- The rule for one `k` gives the rule for every `k` (last counted child). -/
theorem c1RuleCA_of (h : C1RuleC) : C1RuleCA := by
  intro M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ w j hwx hj hjx hcj hlater hjH hjP
  have key : ∀ k, SAk M ρ τ r L q k w := fun k =>
    h M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ k w j hwx hj hjx hcj hlater hjH (fp_of_all k hjP)
  unfold SAall
  by_cases hwr : w = r
  · rw [if_pos hwr]; intro k
    have := key k
    unfold SAk at this; rw [if_pos hwr] at this; exact this
  · rw [if_neg hwr]; intro k
    have := key k
    unfold SAk at this; rw [if_neg hwr] at this; exact this

/-- The rule for one `k` gives the rule for every `k` (last bump child). -/
theorem c1RuleBA_of (h : C1RuleB) : C1RuleBA := by
  intro M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ w j k' hwx hwH hwq hj hjb hlater hjq hk' hkmax hkH hkP
  intro k
  exact h M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ k w j k' hwx hwH hwq hj hjb hlater hjq hk' hkmax hkH
    (fp_of_all k hkP)

theorem bumpC1Star_of_rulesA (hForm : C1Form) (hRC : C1RuleCA) (hRB : C1RuleBA) : BumpC1Star := by
  intro M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun
  obtain ⟨hXz, hXs⟩ := hForm M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun
  refine ⟨hXz, hXs, fun τ hτ k => ?_⟩
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  have hx : r + L + 1 = M.length := hlen
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hRk : Rk (M.take (r + L)) rk := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (r + L) (by omega)
  have hvr : τ.v r = ρ.v r := v_take_of_untopped I hlen (by omega) (topP_C hM hS I hlen hr hq hqr) hτ
  have hux : ∀ c, upg M (r + L - 1) = some c → c = r + L := by
    intro c hc; rw [hun] at hc; cases hc
  obtain ⟨hpq, hnqT, hxb⟩ := c_q_facts hM hS I hlen hr hq hqr hncl
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrq : r < q := par_lt M 0 _ _ hpq
  have he2r : entry M 2 r = 0 := (par2_facts I.z2 (by omega) hr).1
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have hqM : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  -- the row-1 entry of `q` is that of `x`, above that of `r`
  have he1q : entry M 1 r < entry M 1 q := by
    have h1 := par1_entry_lt (par1_x_r (by omega) I.z2 I.z1 hr)
    have : entry M 1 (r + L) = entry M 1 q := by
      have : entry M 1 (r + L) = (col M (r + L)).2.1 := rfl; rw [this, hxb]; rfl
    omega
  have hqH : HighD M r q := by
    refine ⟨anc0_of_par M 0 r q hpq, by omega, fun q' hrq' hq'q hq'r => ?_⟩
    by_cases hq' : q' = q
    · rw [hq']; exact he1q
    · exfalso
      have := anc0_of_par_ne hq'q hq' hpq
      exact hq'r (anc0_antisymm this hrq')
  have he2q : entry M 2 q ≠ 0 := by have := I.be q (r + L) hxq hxb; omega
  have hchg : ChgX M (r + L) false q := ChgX.snb (by omega) he2q hxq hxb
  have hTop := (chg_struct hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hchg).1 rfl hqx
  -- the source `q`
  have hSVq : SVall M ρ τ r L q q := by
    intro k'
    obtain ⟨hSot, hvq⟩ := AQN.qn_vq_eq hM hS I hlen hr hq hqr
    rw [c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ, hvq]
    exact fsD_lt_tqN' (I.good.ot_v r hrM) hSot (qnS_ot I hrM L q) (qnS_gt M ρ r L q) k'
  have hsrc : FSrc2 M (r + L) r q (SVall M ρ τ r L q) q (r + L - 1) := by
    refine ⟨hqx, by omega, hqH, hchg, hSVq, ⟨by omega, fun t h1 h2 => anc_between (anc0_of_child hxq) t h1 (by omega),
      Or.inl (by omega)⟩, cl_nil_of hTop.2.1, fun w hw => ?_, fun k' hk hk' hrk => ?_⟩
    · rw [hpq] at hw; cases hw
      exact ⟨fun h => by have := I.be r q hqM h; omega, fun _ => hnqT⟩
    · exfalso
      have := (anc0_of_par_ne hk hk' hpq).le
      omega
  -- the upgrade rule: equal values
  have hRU : ∀ i j, upg M i = some j → j < r + L → HighD M r j →
      SVall M ρ τ r L q j → SVall M ρ τ r L q i := by
    intro i j hu hjx _ hSV
    have hiM : i < M.length := by
      by_contra h'
      unfold upg at hu
      have h1 : entry M 1 i = 0 := entry_out (by omega) 1
      rw [if_pos (Or.inl h1)] at hu; cases hu
    obtain ⟨he1, he2⟩ := upg_e12 hu
    have he20 : entry M 2 i = 0 := by have := I.z2 i; omega
    have hρ : ρ.v i = ρ.v j := by
      apply v_upg_eq I.cons hiM he1 he20 hu
      · cases hp : par M 1 i with
        | none => rfl
        | some m => exact I.good.ot_v m (by have := par_lt M 1 i m hp; omega)
      · intro j' _ _ k' hk'; exact I.good.ot_o k' (mem_children hk').2
    intro k'
    rw [hρ, v_upg_takeG I hx hτ hG hux hu hjx]
    exact hSV k'
  have hres := flow_top2 I hx hq he2r hux (SVall M ρ τ r L q) (SAall M ρ τ r L q) hsrc (by omega) hRU
    (hRC M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ)
    (hRB M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ)
    (ruleNR_G I hx hτ hG hRk hux hrx hvr)
  unfold SAall at hres
  rw [if_pos rfl] at hres
  exact le_of_lt (hres k)

/-- **`HCntRoot2` on class bump** from the order residuals and the open statements `C1RuleCA`, `C1RuleBA`,
`BumpBase SubC2`. -/
theorem hCntRoot2Bump_of_leavesA (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib : HSibColV2)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hRC : C1RuleCA) (hRB : C1RuleBA) (hC2 : BumpBase SubC2) : HCntRoot2Bump :=
  hCntRoot2Bump_of hDV hF hBXU2
    (hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))) hInv
    (hCntRoot2BumpC_of_star hDV hF hBXU2 hSib hVF21 hQNd hSC hInv
      (bumpC1Star_of_rulesA c1Form_holds hRC hRB) hC2)

end Ytosk.ALbB

#print axioms Ytosk.ALbB.c1RuleCA_of
#print axioms Ytosk.ALbB.c1RuleBA_of
#print axioms Ytosk.ALbB.bumpC1Star_of_rulesA
#print axioms Ytosk.ALbB.hCntRoot2Bump_of_leavesA
