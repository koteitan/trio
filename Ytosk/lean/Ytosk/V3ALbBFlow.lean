/-
**lb-t2-bump, sub-class C1: the statement `BumpC1Star` from two frame rules (2026-11-15, agent LbB).**

`BumpC1Star` (V3ALbBC1): `fsD(X_M, k) ≤ sh^k(X₁)`, `X_M` and `X₁` the arguments of `r` in `M` and in `M.take x`.
The values of `M` and `M.take x` differ along the calls that depend on `v(q)` (`ChgX`). The flow induction of the
order side (`flow_top2`, V3FlowG2) is stated for arbitrary predicates on the columns, with the source `q`. Here it
is used with

- `SVk d` : `fsD(v_M(d), k) < shf^k(v_T(d))`,
- `SAk d` : `fsD(o_M(d), k) < sh^k(o_T(d))` for `d ≠ r`, and `fsD(X_M, k) < sh^k(X₁)` for `d = r`

(`T = M.take x`, `sh = sh V s′`, `shf = shf V s′`). The source holds (`fsD_lt_tqN'`: `fsD(v_M(q), k) < shf^k(s′)`),
the upgrade rule holds (`v(i) = v(j)` when `i` upgrades to `j`, in `M` and in `T`). The two other rules are the
residuals: `C1RuleC` (the last counted child) and `C1RuleB` (the last bump child). `C1Form`: `X_M ≠ 0`, not a
successor.
The inequalities are strict: as statements about terms the frame rules fail with `≤` at `k = 0` (the case of
equality), and hold with `<` in the brute-force test (agents/…/lb-t2-bump/bump-c/c1-rules/test_rules.py).

- `bumpC1Star_of_rules` : `C1Form`, `C1RuleC`, `C1RuleB` give `BumpC1Star`.
-/
import Ytosk.V3ALbBC1
import Ytosk.V3AQNPath

namespace Ytosk.ALbB
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X Ytosk.G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The relation on the `v` values along the old chain: `fsD(v_M(d), k) < shf^k(v_T(d))`. -/
def SVk (M : Mat) (ρ τ : Valn) (r L q k : Nat) (d : Nat) : Prop :=
  fsD (ρ.v d) (natT k) < tqN (ρ.v r) (qnS M ρ r L q) (τ.v d) k

/-- The relation on the `o` values along the old chain: `fsD(o_M(d), k) < sh^k(o_T(d))`; at `r` it is stated
on the arguments. -/
def SAk (M : Mat) (ρ τ : Valn) (r L q k : Nat) (d : Nat) : Prop :=
  if d = r then
    fsD (argT M ρ r) (natT k) < shIt (ρ.v r) (qnS M ρ r L q) (argT (M.take (r + L)) τ r) k
  else fsD (ρ.o d) (natT k) < shIt (ρ.v r) (qnS M ρ r L q) (τ.o d) k

/-- The argument of `o_M(r)` in the case C1 is not `0` and not a successor. -/
def C1Form : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    argT M ρ r ≠ z ∧ isSucc (argT M ρ r) = false

/-- **The rule of the last counted child** for `SVk`, `SAk` (case C1). -/
def C1RuleC : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ k,
    ∀ w j, w < r + L → j ∈ children M w → j < r + L → Counted (M.take (r + L)) w j →
      (∀ j' ∈ children M w, j < j' → j' < r + L → ¬ Counted (M.take (r + L)) w j') → HighD M r j →
      (FPV M (r + L) (SVk M ρ τ r L q k) j ∨ FPA M (r + L) (SAk M ρ τ r L q k) j) →
      SAk M ρ τ r L q k w

/-- **The rule of the last bump child** for `SVk`, `SAk` (case C1). -/
def C1RuleB : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = 2 →
    ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ k,
    ∀ w j k', w < r + L → HighD M r w → w ≠ q → j ∈ children M w → col M j = bump M w →
      (∀ j' ∈ children M w, j < j' → j' < r + L → col M j' ≠ bump M w) → j ≠ q → k' ∈ children M j →
      (∀ k'' ∈ children M j, k'' ≤ k') → HighD M r k' →
      (FPV M (r + L) (SVk M ρ τ r L q k) k' ∨ FPA M (r + L) (SAk M ρ τ r L q k) k') →
      SVk M ρ τ r L q k w

/-- **`BumpC1Star` from the form of the argument and the two frame rules**, by the flow induction from the
source `q` (`flow_top2`). -/
theorem bumpC1Star_of_rules (hForm : C1Form) (hRC : C1RuleC) (hRB : C1RuleB) : BumpC1Star := by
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
  have hSVq : SVk M ρ τ r L q k q := by
    unfold SVk
    obtain ⟨hSot, hvq⟩ := AQN.qn_vq_eq hM hS I hlen hr hq hqr
    rw [c_vqP_of_un hM hS I hlen hr hq hqr hun τ hτ, hvq]
    exact fsD_lt_tqN' (I.good.ot_v r hrM) hSot (qnS_ot I hrM L q) (qnS_gt M ρ r L q) k
  have hsrc : FSrc2 M (r + L) r q (SVk M ρ τ r L q k) q (r + L - 1) := by
    refine ⟨hqx, by omega, hqH, hchg, hSVq, ⟨by omega, fun t h1 h2 => anc_between (anc0_of_child hxq) t h1 (by omega),
      Or.inl (by omega)⟩, cl_nil_of hTop.2.1, fun w hw => ?_, fun k' hk hk' hrk => ?_⟩
    · rw [hpq] at hw; cases hw
      exact ⟨fun h => by have := I.be r q hqM h; omega, fun _ => hnqT⟩
    · exfalso
      have := (anc0_of_par_ne hk hk' hpq).le
      omega
  -- the upgrade rule: equal values
  have hRU : ∀ i j, upg M i = some j → j < r + L → HighD M r j →
      SVk M ρ τ r L q k j → SVk M ρ τ r L q k i := by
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
    unfold SVk at hSV ⊢
    rw [hρ, v_upg_takeG I hx hτ hG hux hu hjx]
    exact hSV
  have hres := flow_top2 I hx hq he2r hux (SVk M ρ τ r L q k) (SAk M ρ τ r L q k) hsrc (by omega) hRU
    (hRC M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ k)
    (hRB M ρ rk Ctx hz h2 r L q hlen hr hq hqr hncl hun τ hτ k)
    (ruleNR_G I hx hτ hG hRk hux hrx hvr)
  unfold SAk at hres
  rw [if_pos rfl] at hres
  exact le_of_lt hres

end Ytosk.ALbB

#print axioms Ytosk.ALbB.bumpC1Star_of_rules
