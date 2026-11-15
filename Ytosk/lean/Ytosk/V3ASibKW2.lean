/-
**The sibling comparison for an arbitrary invariant: the boundary facts of the copies are not a hypothesis
(agent Sib, 2026-11-16).**

`V3ASibKW` takes the boundary facts of the copies at a step of type `t = 2` (`HCopy2K X`: `T2CopyResE M`) as a
hypothesis.  The proof of these facts (`V3Main.t2CopyResV3`) takes the bundle `Inv3W` but reads only its fields
`cons`, `good`, `rank`.  `t2CopyRes_basic` is that proof with the three as hypotheses (the copy was made by a
script), so `HCopy2K X` holds for every `X` (`hCopy2K_holds`).

`hSibColV3_of_inv`: `HSibColV3` for an arbitrary invariant `InvK X` (`Cons`, `Good3`, `Rk` and any extra part `X`)
from five statements:

- `HBaseK X`: the invariant at `SRO[n]`;
- `HPreK X`: the invariant passes to the proper prefixes, with the canonical drop valuations;
- `ExpOutV3S X t` (`t = 0, 1, 2`): the invariant passes to the expansions `M[n]`, `n ≥ 2`;
- `HDropK X`, `StepMonoV3S X`: the values `v` of the columns before the last column `x` do not grow from `M` to
  `M.take x` and from `M` to `M[n]`.

`inv_sib_of_inv`: with these, every standard `M ≠ SRO` has `InvK X M ρ rk ∧ SibColW M ρ`.
`hSibColV3_of_good`: the instance with no extra part; the base is proved, so the hypotheses are: `Good3` passes to
prefixes and to expansions, and the values before the last column do not grow.
-/
import Ytosk.V3ASibKW

namespace Ytosk.ASib.KW
set_option linter.unusedVariables false

section
open T Classical WfExQ1
open Ytosk.V3Main

/-- **The boundary facts of the copies at a step of type `t = 2`**, from `Cons`, `Good3`, `Rk` of the step matrix
(the proof of `V3Main.t2CopyResV3`). -/
theorem t2CopyRes_basic {M : Mat} {ρM : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (hCM : Cons M ρM) (hGM : Good3 M ρM) (hRM : Rk M rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) : T2CopyResE M := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  intro r L hlen hr
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hrx : r < r + L := par_lt M 2 _ r hr
  have hL : 0 < L := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by omega
  have hd1e : entry M 1 (r + L) = entry M 1 r + (entry M 1 (r + L) - entry M 1 r) := by omega
  have hd0 : 0 < entry M 0 (r + L) - entry M 0 r := by omega
  have hd1 : 0 < entry M 1 (r + L) - entry M 1 r := by omega
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  have hexp : ∀ n, expand M n = TRIO.gexp M r L d0 d1 n := by
    intro n
    have h := expand_eq_gexp M n hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  obtain ⟨q, hq⟩ := par0_of_anc hA (by omega)
  have hqlt := par_lt M 0 _ _ hq
  have hrq : Anc0 M r q := anc0_par hA (by omega) hq
  have hqr' : r ≤ q := hrq.le
  -- the structure at `q`
  have hqs : q ≠ r → col M (r + L) = bump M q ∧ ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
    intro hqr
    obtain ⟨pq, hpq⟩ := par0_of_anc hrq (Ne.symm hqr)
    have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
    have hpq' : par M 0 (r + (q - r)) = some pq := by rw [show r + (q - r) = q by omega]; exact hpq
    obtain ⟨Txb, Tqb, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
    rw [show r + (q - r) = q by omega] at Txb Tqb
    refine ⟨Txb, fun i hi => ?_⟩
    rw [hpq] at hi; cases hi; exact Tqb
  have hqb : ∀ i, par M 0 q = some i → col M q ≠ bump M i := by
    intro i hi
    by_cases hqr : q = r
    · intro h
      rw [hqr] at h
      have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from h); omega
    · exact (hqs hqr).2 i hi
  have hxb : q ≠ r → col M (r + L) = bump M q := fun hqr => (hqs hqr).1
  have hr1 : par M 1 (r + L) = some r := par1_x_r (by omega) hX.z2 hX.loc.2.1 hr
  have hUM : UAT M := hX.toSInv.uat
  have hUG : ∀ m, UAT (TRIO.gexp M r L d0 d1 m) := fun m => by
    rw [← hexp m]; exact (sInvX_expand hX m).toSInv.uat
  have hXG : ∀ m, SInvX (TRIO.gexp M r L d0 d1 m) := fun m => by rw [← hexp m]; exact sInvX_expand hX m
  have hJG : ∀ m, RowJ (TRIO.gexp M r L d0 d1 m) := fun m => by rw [← hexp m]; exact rowJ_expand hX hJ m
  have hRk : ∀ m, 1 ≤ m → ∃ rk, Rk (TRIO.gexp M r L d0 d1 m) rk := fun m hm => by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 hRM m hm
    rw [hexp m] at h'; exact ⟨rk', h'⟩
  intro n hn σ ρ hCN hCP hGP
  obtain ⟨rkN, hRN⟩ := hRk n (by omega)
  obtain ⟨rkP, hRP⟩ := hRk (n - 1) (by omega)
  have hm1 : 1 ≤ n - 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- `T2GuardVal`
    have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
    apply t2GuardVal_of (hXG (n - 1)) (hJG (n - 1)) hCP hGP
      (by rw [entry_gexp_pre hlen hm1 2 (by omega)]; exact he2r)
    intro c hc1 hc2
    obtain ⟨a, rfl⟩ : ∃ a, c = r + a := ⟨c - r, by omega⟩
    exact ancP_r hlen hL hA hd0e hn hd0 hd1 hgx (by omega)
  · -- `T2Base`
    exact t2Base_gexp hlen hL hA hd0e hn hd0 hd1 hgx he2r hX.loc.2.2.2 hUM (hUG n) (hUG (n - 1)) hCM
      hCN hRN hCP hRP
  · -- the copy root
    obtain ⟨hot, hlt⟩ := vx_N hlen hL hA hq hd0e hn hd1e he2r h1lt hqb hr1 hxb hX.loc.2.2.1 hJ hX.r0p
      hUM (hUG n) hCM hGM hCN hRN
    refine ⟨hot, lt_of_le_of_lt ?_ hlt⟩
    by_cases hn1 : n - 1 = 1
    · rw [hn1] at hCP hRP
      exact vr_take_le hlen hL hA hd0e he2r hUM (hUG 1) hCM hGM hRM hCP hRP
    · exact le_of_eq (vr_N hlen hL hA hq hd0e (by omega) hd1e he2r h1lt hqb hr1 hUM (hUG (n - 1))
        hCM hCP hRP)

end

section
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF
variable {X : Mat → Valn → (Bool → Nat → Nat) → Prop}

/-- **`HCopy2K X` holds for every `X`.** -/
theorem hCopy2K_holds : HCopy2K X :=
  fun M ρ rk hM hS I hz h2 => t2CopyRes_basic hM hS I.cons I.good I.rank hz h2

/-- **`InvK X ∧ SibColW` at every standard matrix**, for an arbitrary invariant. -/
theorem inv_sib_of_inv (hD : HDropK X) (hF : HPreK X) (hBase : HBaseK X)
    (h0 : ExpOutV3S X 0) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2) (hMono : StepMonoV3S X) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvK X M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_engines hD hF hBase hCopy2K_holds h0 h1 h2 hMono

/-- **`HSibColV3` for an arbitrary invariant.** -/
theorem hSibColV3_of_inv (hD : HDropK X) (hF : HPreK X) (hBase : HBaseK X)
    (h0 : ExpOutV3S X 0) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2) (hMono : StepMonoV3S X) : HSibColV3 :=
  hSibColV3_of_engines hD hF hBase hCopy2K_holds h0 h1 h2 hMono

/-- **`HSibColV3` from `Good3` at prefixes and expansions and the monotonicity of `v`** (no extra part). -/
theorem hSibColV3_of_good (hD : HDropK XB) (hF : HPreK XB)
    (h0 : ExpOutV3S XB 0) (h1 : ExpOutV3S XB 1) (h2 : ExpOutV3S XB 2) (hMono : StepMonoV3S XB) : HSibColV3 :=
  hSibColV3_of_inv hD hF hBaseK_basic h0 h1 h2 hMono

/-- **`Cons ∧ Good3 ∧ Rk ∧ SibColW` at every standard matrix** (no extra part). -/
theorem invB_sib_of_good (hD : HDropK XB) (hF : HPreK XB)
    (h0 : ExpOutV3S XB 0) (h1 : ExpOutV3S XB 1) (h2 : ExpOutV3S XB 2) (hMono : StepMonoV3S XB) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvB M ρ rk ∧ SibColW M ρ :=
  inv_sib_of_inv hD hF hBaseK_basic h0 h1 h2 hMono

end

#print axioms t2CopyRes_basic
#print axioms hCopy2K_holds
#print axioms inv_sib_of_inv
#print axioms hSibColV3_of_inv
#print axioms hSibColV3_of_good

end Ytosk.ASib.KW
