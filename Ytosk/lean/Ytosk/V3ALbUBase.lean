/-
**t = 2, class upg: the base call `(o, r)` (2026-11-15, agent LbU).**

Class upg: the last column `x` is not the bump child of `q = P_0(x)`, and `x − 1` upgrades to `x`.
Then `q = r = P_2(x)` (`upg_ctx`), which is the case "sv" of the order side.

- The three classes of `x` (`BumpCls`, `UpgCls`, `CntCls`) are exhaustive (`cls_exhaustive`); in the class cnt
  no column upgrades to `x` (`cnt_no_upg`).
- `o_{M[n]}(r) = ψ_V(σ^{n−1}(X₁))` with `σ = sh V (V + 1)` and `X₁` the argument of `r` in `M.take x`
  (`seed_r_value_svV3`, with `SVRel` from `sv_rw_ofV3` and `t2SVStrict_holds`).
- The residual `UpgARes` speaks of `M` and `M.take x` only: `fsD(X, k) ≤ σ^k(X₁)` for the argument `X` of
  `o_M(r)`, and `X ≠ 0` is not a successor. Measured: agents/eval-surjective/fsd-lower-bound/lb-t2/lb-t2-upg/probe_res.py.
- `base_upg`: from `UpgARes`, `fsD(o_M(r), k) < o_{M[k+2]}(r)` (strict, so it serves `k = 0`).

The relation at `(v, x − 1)` and at the `o` calls between `x − 1` and `r` is false for `k ≥ 2`
(`v_M(x − 1) = V + ω`, `v_N(x − 1) = V + 1`), so `(o, r)` is the only base of this class.
-/
import Ytosk.V3LBT0B

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## The three classes of the last column -/

/-- Class bump: the last column `x` is the bump child of `q = P_0(x)`. -/
def BumpCls (A : Mat) : Prop :=
  ∃ q, par A 0 (A.length - 1) = some q ∧ col A (A.length - 1) = bump A q

/-- Class upg: `x` is not the bump child of `P_0(x)`, and `x − 1` upgrades to `x`. -/
def UpgCls (A : Mat) : Prop :=
  ¬ BumpCls A ∧ upg A (A.length - 1 - 1) = some (A.length - 1)

/-- Class cnt: `x` is not the bump child of `P_0(x)`, and `x − 1` does not upgrade to `x`. -/
def CntCls (A : Mat) : Prop :=
  ¬ BumpCls A ∧ upg A (A.length - 1 - 1) ≠ some (A.length - 1)

/-- **The three classes are exhaustive.** -/
theorem cls_exhaustive (A : Mat) : BumpCls A ∨ UpgCls A ∨ CntCls A := by
  by_cases hb : BumpCls A
  · exact Or.inl hb
  · by_cases hu : upg A (A.length - 1 - 1) = some (A.length - 1)
    · exact Or.inr (Or.inl ⟨hb, hu⟩)
    · exact Or.inr (Or.inr ⟨hb, hu⟩)

/-- Only the column before the last one can upgrade to the last column. -/
theorem upg_into_last {A : Mat} {i x : Nat} (hx : x + 1 = A.length) (hu : upg A i = some x) :
    i = x - 1 := by
  have hi := upg_succ_lt hu
  obtain ⟨m, _, _, _, hcase⟩ := upg_spec hu
  rcases hcase with h | ⟨_, h⟩
  · omega
  · omega

/-- In the class cnt no column upgrades to the last column. -/
theorem cnt_no_upg {A : Mat} (h : CntCls A) (hE : A ≠ []) : ∀ i, upg A i ≠ some (A.length - 1) := by
  intro i hu
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  have := upg_into_last (x := A.length - 1) (by omega) hu
  rw [this] at hu
  exact h.2 hu

/-- **The frame of the class upg**: `q = r`, in the shape used by the copy theory. -/
theorem upg_ctx {A : Mat} (hA : Std A) (hS : A ≠ SRO) (hz : col A (A.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow A (A.length - 1) = 2) (hU : UpgCls A) :
    ∃ r L, r + L + 1 = A.length ∧ par A 2 (r + L) = some r ∧ par A 0 (r + L) = some r ∧
      upg A (r + L - 1) = some (r + L) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hA hS
  obtain ⟨r, hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  rw [h2] at hr
  have hrx : r < A.length - 1 := par_lt A 2 _ r hr
  obtain ⟨L, hL⟩ : ∃ L, A.length - 1 = r + L := ⟨A.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = A.length := by omega
  rw [hL] at hr
  have hAnc : Anc0 A r (r + L) := anc0_of_par A 2 r (r + L) hr
  obtain ⟨q, hq⟩ := par0_of_anc hAnc (by omega)
  have hqlt := par_lt A 0 _ _ hq
  have hrq : Anc0 A r q := anc0_par hAnc (by omega) hq
  have hqr' : r ≤ q := hrq.le
  have hqr : q = r := by
    by_contra hne
    obtain ⟨pq, hpq⟩ := par0_of_anc hrq (Ne.symm hne)
    have hq' : par A 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
    have hpq' : par A 0 (r + (q - r)) = some pq := by rw [show r + (q - r) = q by omega]; exact hpq
    obtain ⟨Txb, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
    rw [show r + (q - r) = q by omega] at Txb
    exact hU.1 ⟨q, by rw [hL]; exact hq, by rw [hL]; exact Txb⟩
  subst hqr
  refine ⟨q, L, hlen, hr, hq, ?_⟩
  have := hU.2
  rwa [hL] at this

/-! ## The residual and the base -/

/-- **The residual of the class upg** (`q = r`, `x − 1` upgrades to `x`), about `M` and `M.take x` only.
`X` is the argument of `o_M(r)`, `X₁ = t2X1 M r L τ` the argument of `r` in `M.take x`, `σ = sh V (V + 1)`:
`fsD(X, k) ≤ σ^k(X₁)` for every `k`, and `X ≠ 0` is not a successor. -/
def UpgARes (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some r →
    upg M (r + L - 1) = some (r + L) → ∀ τ, Cons (M.take (r + L)) τ →
    ∀ X, ρ.o r = psi (ρ.v r) X z →
      X ≠ z ∧ isSucc X = false ∧
      ∀ k, fsD X (natT k) ≤ shIt (ρ.v r) (succ (ρ.v r)) (t2X1 M r L τ) k

/-- **The base of class upg** (`q = r`, `x − 1` upgrades to `x`): `fsD(o_M(r), k) < o_{M[k+2]}(r)`, the
form of `o_M(r)`, and the form of `o_{M[k+2]}(r)`. `hGood`: the expansions `M[m]`, `m ≥ 1`, have `Good3`. -/
theorem base_upg {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
    (hUA : UpgARes M ρ)
    (hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ)
    {k : Nat} {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) (k + 2)) σ) :
    fsD (ρ.o r) (natT k) < σ.o r ∧ (∃ X, ρ.o r = psi (ρ.v r) X z ∧ X ≠ z ∧ isSucc X = false) ∧
      ∃ X', σ.o r = psi (ρ.v r) X' z := by
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 I (Ctx.drop hlen2) hlen
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hrT : r < (M.take (r + L)).length := by omega
  have hSt := t2SVStrict_holds hM hS I Ctx hlen hr hq hux
  have hRes : SVRel M ρ r L := ⟨sv_rw_ofV3 hM hS I Ctx hlen hr hq hux hSt⟩
  have hlN : (TRIO.gexp M r L d0 d1 (k + 2)).length = r + (k + 2) * L := TRIO.gexp_length hlen
  have hrN : r < (TRIO.gexp M r L d0 d1 (k + 2)).length := by
    have : 0 < (k + 2) * L := Nat.mul_pos (by omega) (by omega)
    omega
  have hGN := hGood (k + 2) (by omega) σ hCN
  have hdecN : ((CL (TRIO.gexp M r L d0 d1 (k + 2)) r).map σ.o).Pairwise (fun a b => b ≤ a) := by
    rw [← cvals_eq_mapC hCN]; exact hGN.dec r hrN
  have hσ := seed_r_value_svV3 hM hS I Ctx hz h2 hlen hr hq hux hRes hC0 hR0 (k + 2) (by omega)
    (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN hdecN
  rw [show k + 2 - 1 = k + 1 by omega] at hσ
  have hoM := o_cl_eq I.cons I.good hrM
  obtain ⟨hXz, hXs, hU⟩ := hUA r L hlen hr hq hux _ hC0 _ hoM
  have hV : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hV' : isOT (succ (ρ.v r)) = true := isOT_succ hV
  have hVV : ρ.v r < succ (ρ.v r) := lt_succ_self _
  have hX1 : isOT (t2X1 M r L (drop1 M (r + L) rk)) = true := by
    have := hG0.ot_o r hrT
    rw [o_cl_eq hC0 hG0 hrT] at this
    exact isOT_arg this
  have hinc : ∀ j, shIt (ρ.v r) (succ (ρ.v r)) (t2X1 M r L (drop1 M (r + L) rk)) j <
      shIt (ρ.v r) (succ (ρ.v r)) (t2X1 M r L (drop1 M (r + L) rk)) (j + 1) := by
    intro j
    induction j with
    | zero => exact hSt _ hC0
    | succ j ih =>
      exact sh_lt_sh hV hV' (le_of_lt hVV) (isOT_shIt hV hV' hVV hX1 j)
        (isOT_shIt hV hV' hVV hX1 (j + 1)) ih
  refine ⟨?_, ⟨_, hoM, hXz, hXs⟩, ⟨_, hσ⟩⟩
  rw [hσ]
  conv_lhs => rw [hoM]
  rw [fsD_psi hXz hXs, psi_lt_psi_z_iff]
  exact Or.inr ⟨rfl, lt_of_le_of_lt (hU k) (hinc k)⟩

end Ytosk.ALbU

#print axioms Ytosk.ALbU.cls_exhaustive
#print axioms Ytosk.ALbU.cnt_no_upg
#print axioms Ytosk.ALbU.upg_ctx
#print axioms Ytosk.ALbU.base_upg
