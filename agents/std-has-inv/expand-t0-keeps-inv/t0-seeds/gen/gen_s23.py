"""Generate Ytosk/lean/Ytosk/V3AT0S23.lean (2026-11-15, agent T0): the fields S2 and S3 of T0SeedsN at every StepCtx3
matrix from the sum-level facts and the absorption AbsAt at the seed column only.
Copies of V3T0BadS3.t0_S3W / t0_S3_of_sum and V3T0BadS2.t0_S2GW / t0_S2_of_sum with
  AbsWN (all columns before r)  ->  AbsAt at the one column that is used,
  T0DropF (PV)                  ->  T0DropF2 (PV2).
usage: python3 gen_s23.py > ../draft_V3AT0S23.lean"""
D = '/home/koteitan/proofs/trio/Ytosk/lean/Ytosk/'
def lines(f, a, b):
    L = open(D + f).read().split('\n')
    return '\n'.join(L[a - 1:b])
def rep(t, a, b, cnt=1):
    assert t.count(a) == cnt, (a, t.count(a))
    return t.replace(a, b)
out = []
out.append('''/-
**The fields S2 and S3 of the `t = 0` seeds from the sum-level facts and the absorption at the seed column
（2026-11-15、agents/…/t0-seeds）。**

- `t0_S3W2`・`t0_S3_sum2`: `t0_S3W`・`t0_S3_of_sum`（V3T0BadS3）の写し。吸収は列 `p` での `AbsAt` だけ、落とす補題の結論は `PV2`。
- `t0_S2GW2`・`t0_S2_sum2`: `t0_S2GW`・`t0_S2_of_sum`（V3T0BadS2）の写し。吸収は列 `g` での `AbsAt` だけ。
- 残り（どれも `T0AtV3` の形で使う）:
  - `T0S3Sum`: 落とす補題の `r` での結論が弱い（`o_T(r) ◁ o_M(r)` でない）ときの和の段の事実 `omid + o_T(r) ◁ o_M(r)`。
    強いときは `lhd_sum_of_lhd` で出る。
  - `T0S2Sum`: 和の段の事実 `ω^{G0} + ω^{G0′} ◁ ω^{G0+1}`。
  - `T0SeedAbsG`・`T0SeedAbsP`: 種の列 `g`（S2）・`p`（S3）での `AbsAt M M[n]`。
- `t0SeedS3_of`・`t0SeedS2_of`・`hSeeds_of_sums`: 残りから `T0SeedS3`・`T0SeedS2`・`hSeeds`。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/gen/gen_s23.py
-/
import Ytosk.V3AT0Seeds
import Ytosk.V3T0AbsUpg

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
''')
# A. t0_S3W2
t = lines('V3T0BadS3.lean', 110, 199)
t = rep(t, 'theorem t0_S3W ', 'theorem t0_S3W2 ')
t = rep(t, '(hAbs : AbsWN M (TRIO.gexp M r L 0 0 n) r ρ σ)', '(hAbs : AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ p)')
t = rep(t, '(hAbs p (lt_trans (par_lt M 0 g p hpg) (par_lt M 0 r g hg)) h1 h2)', 'hAbs')
out.append(t)
# B. t0_S3_sum2
t = lines('V3T0BadS3.lean', 201, 275)
t = rep(t, 'theorem t0_S3_of_sum ', 'theorem t0_S3_sum2 ')
t = rep(t, '(D : T0DropF M ρ rk)', '(D : T0DropF2 M ρ rk)')
t = rep(t, ' (hAbW : T0AbsW M r L ρ)', '')
t = rep(t, '''{n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :''',
        '''{n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
    (hAbs : ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ pp) :''')
t = rep(t, 't0NCtx_of I D', 't0NCtx2 I D')
t = rep(t, 'apply t0_S3W hlen', 'apply t0_S3W2 hlen')
t = rep(t, 'I.td I.kd (hAbW n hn2 σ hCN) hch', 'I.td I.kd (hAbs _ hg pp hpg h1 h2 hjb) hch')
out.append(t)
# C. t0_S2GW2
t = lines('V3T0BadS2.lean', 99, 280)
t = rep(t, 'theorem t0_S2GW ', 'theorem t0_S2GW2 ')
t = rep(t, '(hAbs : AbsWN M (TRIO.gexp M r L 0 0 n) r ρ σ)', '(hAbs : AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g)')
t = rep(t, 'apply hAbs g (par_lt M 0 r g hg) h1 h2 q hq _', 'apply hAbs q hq _')
out.append(t)
# D. t0_S2_sum2
t = lines('V3T0BadS2.lean', 282, 388)
t = rep(t, 'theorem t0_S2_of_sum ', 'theorem t0_S2_sum2 ')
t = rep(t, '(D : T0DropF M ρ rk)', '(D : T0DropF2 M ρ rk)')
t = rep(t, ' (hAbW : T0AbsW M r L ρ)', '')
t = rep(t, '''{n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :''',
        '''{n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
    (hAbs : ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g) :''')
t = rep(t, 't0NCtx_of I D', 't0NCtx2 I D')
t = rep(t, "PV M ρ ρ' k", "PV2 M ρ ρ' k")
t = rep(t, 'apply t0_S2GW (O', 'apply t0_S2GW2 (O')
t = rep(t, 'I.td (hAbW n hn2 σ hCN)', 'I.td (hAbs g hg hjb h1 h2)')
t = rep(t, 'g0le_of_po I.good K.GT hdrop', 'g0le_of_po2 I.good K.GT hdrop')
out.append(t)
out.append('''
/-! ## 残りと組み立て -/

/-- **Residual: the sum-level fact of S3 when the drop at `r` is weak**: `g = P_0(r)` is the bump child of
`pp = P_0(g)`, `τ` is the valuation of `M.take x`, and `o_τ(r) ◁ o_M(r)` fails; then `omid + o_τ(r) ◁ o_M(r)`. -/
def T0S3Sum (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g pp, par M 0 r = some g → par M 0 g = some pp → entry M 1 pp ≠ 0 →
    entry M 2 pp ≠ 0 → col M g = bump M pp → ¬ Lhd z (τ.o r) (ρ.o r) →
    Lhd z (app (omid M r L ρ) (τ.o r)) (ρ.o r)

/-- **Residual: the sum-level fact of S2**: `r` is the bump child of `g = P_0(r)`, `τ` is the valuation of
`M.take x`, `G0`・`G0′` are the sums of the children of `r` in `M.take x` under `ρ`・`τ`; then
`ω^{G0} + ω^{G0′} ◁ ω^{G0 + 1}`. -/
def T0S2Sum (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 →
    entry M 2 g ≠ 0 →
    Lhd z (app (omega (sumN ((children (M.take (r + L)) r).map ρ.o)))
      (omega (sumN ((children (M.take (r + L)) r).map τ.o))))
      (omega (app (sumN ((children (M.take (r + L)) r).map ρ.o)) one))

/-- **Residual: the absorption at the seed column of S2** (`r` the bump child of `g`): `AbsAt M M[n] g`. -/
def T0SeedAbsG (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → ∀ g, par M 0 r = some g → col M r = bump M g →
    entry M 1 g ≠ 0 → entry M 2 g ≠ 0 → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g

/-- **Residual: the absorption at the seed column of S3** (`g` the bump child of `pp`): `AbsAt M M[n] pp`. -/
def T0SeedAbsP (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ → ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp →
    entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 → col M g = bump M pp → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ pp

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
  (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
  (he1 : entry M 1 (r + L) = 0)
include C hlen hL hp he1

/-- The drop facts of a step in the form `T0DropF2`. -/
theorem t0DropF2_step : T0DropF2 M ρ rk := by
  have D := C.drop (show 2 ≤ M.length from by omega)
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hVT : ValInv (M.take (r + L)) (drop1 M (r + L) rk) :=
    ⟨I1.good, I1.vs, I1.fc, I1.fo, I1.kd, I1.td⟩
  refine ⟨D.1, ?_⟩
  rwa [show M.length - 1 = r + L from by omega]

/-- **S3 at a step** from the sum-level fact in the weak case and the absorption at `pp`. -/
theorem t0SeedS3_of (hSum : T0S3Sum M ρ r L) (hAbs : T0SeedAbsP M ρ r L) : T0SeedS3 M ρ r L := by
  intro n hn2 σ hCN g hg pp hpg h1 h2 hjb
  have IC := coreC C.S C.I
  have hDC := t0DropF2_step C hlen hL hp he1
  have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
  obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp (by omega) C.S.r0p C.S.z2 C.S.sibDec C.S.z1c C.S.uat C.S.uab he1
    (C.S.r12 _ he1) hn2 C.I.cons C.I.good
  have hsum : Lhd z (app (omid M r L ρ) ((drop1 M (r + L) rk).o r)) (ρ.o r) := by
    by_cases hl : Lhd z ((drop1 M (r + L) rk).o r) (ρ.o r)
    · rw [hom, hor]; rw [hor] at hl
      exact lhd_sum_of_lhd hl (by rw [← hom]; exact K.le)
    · exact hSum _ K.C1 g pp hg hpg h1 h2 hjb hl
  exact t0_S3_sum2 IC hDC hlen hL hp he1 hsum hn2 hCN (hAbs n hn2 σ hCN) g hg pp hpg h1 h2 hjb

/-- **S2 at a step** from the sum-level fact and the absorption at `g`. -/
theorem t0SeedS2_of (hSum : T0S2Sum M ρ r L) (hAbs : T0SeedAbsG M ρ r L) : T0SeedS2 M ρ r L := by
  intro n hn2 σ hCN g hg hjb h1 h2
  have IC := coreC C.S C.I
  have hDC := t0DropF2_step C hlen hL hp he1
  have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
  exact t0_S2_sum2 IC hDC hlen hL hp he1 (hSum _ K.C1 g hg hjb h1 h2) hn2 hCN (hAbs n hn2 σ hCN) g hg hjb h1 h2

end

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the sum-level facts and the absorption at the
seed columns. -/
theorem hSeeds_of_sums
    (h2s : T0AtV3 (fun M ρ r L => T0S2Sum M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsG M ρ r L))
    (h3s : T0AtV3 (fun M ρ r L => T0S3Sum M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsP M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_S2_S3
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS2_of C hlen hL hp he1 (h2s M ρ rk C r L hlen hL hp he1)
      (h2a M ρ rk C r L hlen hL hp he1))
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS3_of C hlen hL hp he1 (h3s M ρ rk C r L hlen hL hp he1)
      (h3a M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.t0SeedS3_of
#print axioms Ytosk.AT0.t0SeedS2_of
#print axioms Ytosk.AT0.hSeeds_of_sums
''')
print('\n\n'.join(out))
