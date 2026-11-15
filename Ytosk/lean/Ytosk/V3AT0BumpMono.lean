/-
**The monotonicity of the bump term from the monotonicity of `o` at the dependent columns
（2026-11-15、agents/…/t0-absorb）。**

`T0BumpMono M r L`（`i < r` の bump 型の列で `W_T(i) ≤ W_N(i)`、`T = M.take x`、`N = M[n]`）を、
`x` に依存する列での `o` の単調性に減らす。

- `T0OMonoDep M ρ r L`（残り）: `e < r` で `o(e)` が `x` に依存する（`DepX M x true e`）とき、`o_T(e) ≤ o_N(e)`、かつ `o_N(e)` は標準形。
- `t0BumpMono_of_oMono`: `StepCtx3` と `T0OMonoDep` から `T0BumpMono`。依存しない列は `o_N = o_M ≥ o_T`、最初の写しの列は
  `o_N(r) = omid ≥ o_T(r)`、`o_N(r + q) = o_M(r + q) ≥ o_T(r + q)`（`T0NCtx`）。あとは `bumpW_prefix_le`（V3AT0SeedMono）。
- `hAbsU_of_oMono`: `T0OMonoDep`・`T0AbsWeakRes`・`T0NotBumpKid` から `hAbsU`。
-/
import Ytosk.V3AT0SeedMono

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedVariables false

/-- **Residual: `o` grows from `M.take x` to `M[n]` at the dependent columns before `r`**, and is in standard form
in `M[n]`. -/
def T0OMonoDep (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ e, e < r → DepX M (r + L) true e → τ.o e ≤ σ.o e ∧ isOT (σ.o e) = true

/-- **`T0BumpMono` at a step** from the monotonicity of `o` at the dependent columns. -/
theorem t0BumpMono_of_oMono {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) (hO : T0OMonoDep M ρ r L) : T0BumpMono M r L := by
  intro τ hτ n hn2 σ hCN i hi h1 h2
  have IC := coreC C.S C.I
  have hDC := t0DropF2_step C hlen hL hp he1
  have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hn : 1 ≤ n := by omega
  have hx2 : entry M 2 (r + L) = 0 := C.S.r12 _ he1
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hdrop : ∀ k, k < r + L → PO ρ (drop1 M (r + L) rk) k ∧ PV2 M ρ (drop1 M (r + L) rk) k := by
    have h := hDC.po
    rwa [show M.length - 1 = r + L by omega] at h
  rw [bumpW_congr (agree_of_cons hτ I1.cons I1.rank) i]
  have hOTc : ∀ i, r ≤ i → i < (TRIO.gexp M r L 0 0 n).length → isOT (σ.o i) = true := by
    intro i hri hiN'
    have hph : phi0 r L i < r + L := by
      unfold phi0; rw [if_neg (by omega)]; have := Nat.mod_lt (i - r) hL; omega
    rw [(K.σB i hri hiN').1]
    unfold tauN
    simp only [if_neg (show ¬ i < r by omega)]
    split_ifs
    · exact isOT_omid hlen hL hp hn IC.r0p IC.z2 IC.sd IC.z1 IC.uat IC.uab he1 hx2 hn2 IC.cons IC.good hCN
    · exact IC.good.ot_o _ (by omega)
    · exact K.GT.ot_o _ (by rw [List.length_take]; omega)
  have hval : ∀ e, e < r + L → (drop1 M (r + L) rk).o e ≤ σ.o e := by
    intro e hex
    by_cases her : e < r
    · by_cases hD : DepX M (r + L) true e
      · exact (hO _ I1.cons n hn2 σ hCN e her hD).1
      · rw [(K.offD e her).1 hD]; exact (hdrop e hex).1.le
    · by_cases hre : e = r
      · rw [hre]
        have h0 := K.σmid 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h0
        rw [h0]; exact K.le
      · obtain ⟨q', rfl⟩ : ∃ q', e = r + q' := ⟨e - r, by omega⟩
        have e0 : r + q' = r + (0 * L + q') := by omega
        have hσ' : σ.o (r + (0 * L + q')) = ρ.o (r + q') := by
          rw [(K.σB _ (by omega) (by rw [hlN]; omega)).1, tau_o_mid (by omega) (by omega) (by omega)]
        have hσ : σ.o (r + q') = ρ.o (r + q') := by rwa [← e0] at hσ'
        rw [hσ]
        exact (hdrop (r + q') hex).1.le
  have hotN : ∀ e, e < (TRIO.gexp M r L 0 0 n).length → isOT (σ.o e) = true := by
    intro e heN
    by_cases her : e < r
    · by_cases hD : DepX M (r + L) true e
      · exact (hO _ I1.cons n hn2 σ hCN e her hD).2
      · rw [(K.offD e her).1 hD]; exact IC.good.ot_o e (by omega)
    · exact hOTc e (by omega) heN
  have htake : (TRIO.gexp M r L 0 0 n).take (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
  rw [← htake]
  apply bumpW_prefix_le (show i < r + L by omega)
  · intro j hj hjx hb e he hex; exact hval e hex
  · intro j hj hjx hb e he hex; exact K.GT.ot_o e (by rw [List.length_take]; omega)
  · intro j hj hb e he; exact hotN e (mem_children he).2

/-- **The hypothesis `hAbsU` of `translation_order_res30`** from the monotonicity of `o` at the dependent columns
and the two residuals of `hAbsU_of`. -/
theorem hAbsU_of_oMono
    (hO : T0AtV3 (fun M ρ r L => T0OMonoDep M ρ r L))
    (hw : T0AtV3 (fun M ρ r L => T0AbsWeakRes M ρ r L))
    (hk : T0AtV3 (fun M ρ r L => T0NotBumpKid M ρ r L)) :
    T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ) :=
  hAbsU_of (fun M ρ rk C r L hlen hL hp he1 =>
    t0BumpMono_of_oMono C hlen hL hp he1 (hO M ρ rk C r L hlen hL hp he1)) hw hk

end Ytosk.AT0

#print axioms Ytosk.AT0.t0BumpMono_of_oMono
#print axioms Ytosk.AT0.hAbsU_of_oMono
