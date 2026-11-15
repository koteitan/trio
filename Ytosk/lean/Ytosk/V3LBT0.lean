/-
**t = 0 の下界（行列側）。2026-11-15。**

`N = gexp M r L 0 0 n`（`n = k + 2`、`r = P_0(x)`、`g = P_0(r)`）。

- `counted_root0` : `r` が `g` の数える子なら、`k ≥ 1` の写しの根 `r + kL` は `N` で `g` の数える子
  （`counted_last0` の一般化。証明は同じ）。
- `t0_og_forms` : `N` での `o(g)` の形（`t0_S1` の前半と同じ計算）。
  `o_N(g) = ψ_{v(g)}(spArg(spArg(B, omid·m), o1))`、`m = n − 1`（最初の写しも数える）か `m = n − 2`（最初の写しだけ数えない）。
- `t0_og_lb` : `fsD(o_M(g), k) ≤ o_N(g)`。`m = n − 1 = k + 1` なら `step_lb_succ`、
  `m = n − 2 = k` なら `r` の数える子は `x` だけ（`Y0 = 0`）なので `step_lb_succ0`。

測定: tmp/claude/t0base.py・t0base2.py（写しの根の数え方は T…T か F T…T の 2 通りだけ。後者ではいつも `CL(r) = [x]`）。
-/
import Ytosk.V3LBSucc

namespace Ytosk.LB
open T Ytosk

/-- **Every later copy root counts at `g` in `N`** (`1 ≤ k < n`) when `r` counts at `g` in `M`. -/
theorem counted_root0 {M : Mat} {r L n g k : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0) (hR0 : R0P M) (hZ2 : Z2 M)
    (hSD : SibDec M) (hZ1 : Z1C M) (hUAB : UAB M) (hR12 : R12 M) (hn2 : 2 ≤ n)
    (hg : par M 0 r = some g) (hc : Counted M g r) (hk1 : 1 ≤ k) (hkn : k < n) :
    Counted (TRIO.gexp M r L 0 0 n) g (r + k * L) := by
  have he2 : entry M 2 (r + L) = 0 := hR12 _ he1
  have hn : 1 ≤ n := by omega
  have hgr : g < r := par_lt M 0 r g hg
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hkL : k * L + L ≤ n * L := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ n by omega); rw [Nat.succ_mul] at this; exact this
  have hLle : L ≤ k * L := Nat.le_mul_of_pos_left L (by omega)
  have hk1L : (k - 1) * L + L = k * L := by rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
  have hcN : col (TRIO.gexp M r L 0 0 n) (r + k * L) = col M r := by
    have := col_copy0 hlen (k := k) (q := 0) hkn hL (M := M) (n := n)
    simpa using this
  have hbN : bump (TRIO.gexp M r L 0 0 n) g = bump M g := bump_pre0 hlen hL hp hn (by omega)
  refine ⟨by rw [hcN, hbN]; exact hc.1, ?_⟩
  rintro ⟨hU, hT⟩
  have hT' : topped (TRIO.gexp M r L 0 0 n) (r + k * L) = topped (M.take (r + L)) r := by
    have := topped_copy0 hlen hL hp hn (k := k) (q := 0) hkn hL (M := M)
    simpa using this
  rw [hT'] at hT
  have hno : ∀ q, 0 < q → q < L → upg M (r + q) ≠ some r := by
    intro q hq0 hq hu
    rw [upg_r_not_topped hlen hp hR0 hZ2 hSD hZ1 hUAB hq0 hq hu] at hT
    cases hT
  unfold isUpg at hU
  rw [List.any_eq_true] at hU
  obtain ⟨j, hj, hu⟩ := hU
  have hjN := List.mem_range.mp hj
  rw [hlN] at hjN
  have hu' : upg (TRIO.gexp M r L 0 0 n) j = some (r + k * L) := by simpa using hu
  obtain ⟨_, _, _, _, hcase⟩ := upg_spec hu'
  rcases hcase with hnext | ⟨hA, hlt⟩
  · -- from the last column of the previous copy
    have hj' : j = r + ((k - 1) * L + (L - 1)) := by omega
    rw [hj', upg_copy_last0 hlen hL hp hn hR0 hZ2 he2 (k := k - 1) (by omega)] at hu'
    cases hU' : upg M (r + (L - 1)) with
    | none => rw [hU'] at hu'; cases hu'
    | some t =>
      rw [hU'] at hu'
      simp only [Option.map_some, Option.some.injEq] at hu'
      split at hu'
      · rename_i htr
        subst htr
        by_cases hL1 : L = 1
        · subst hL1
          obtain ⟨_, _, _, _, h⟩ := upg_spec hU'
          omega
        · exact hno (L - 1) (by omega) (by omega) hU'
      · have ht2 := upg_target_e2 hU'
        obtain ⟨_, _, _, _, h⟩ := upg_spec hU'
        rcases h with h | ⟨_, h⟩
        · rw [show r + (L - 1) + 1 = r + L by omega] at h
          rw [h] at ht2; omega
        · omega
  · -- from a descendant, which lies inside copy `k`
    have hjk : j < r + (k + 1) * L := by
      by_contra hge
      have hge' : r + (k + 1) * L ≤ j := by omega
      have hk1n : k + 1 < n := by
        by_contra hnn
        have : n * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hint := anc0_interval hA (r + (k + 1) * L) (by rw [Nat.succ_mul]; omega) hge'
      have e1' : entry (TRIO.gexp M r L 0 0 n) 0 (r + k * L) = entry M 0 r := by
        have := entry_copy0 hlen (k := k) (q := 0) hkn hL 0 (M := M) (n := n); simpa using this
      have e2' : entry (TRIO.gexp M r L 0 0 n) 0 (r + (k + 1) * L) = entry M 0 r := by
        have := entry_copy0 hlen (k := k + 1) (q := 0) hk1n hL 0 (M := M) (n := n); simpa using this
      omega
    have hj' : j = r + (k * L + (j - (r + k * L))) := by omega
    by_cases hq1 : j - (r + k * L) + 1 < L
    · rw [hj', upg_copy0 hlen hL hp hn (k := k) hkn hq1] at hu'
      cases hU' : upg M (r + (j - (r + k * L))) with
      | none => rw [hU'] at hu'; cases hu'
      | some t =>
        rw [hU'] at hu'
        simp only [Option.map_some, Option.some.injEq] at hu'
        have htr : t = r := by unfold shk at hu'; split at hu' <;> omega
        rw [htr] at hU'
        exact hno _ (by omega) (by omega) hU'
    · have hjl : j = r + (k * L + (L - 1)) := by
        rw [Nat.succ_mul] at hjk; omega
      by_cases hkl : k + 1 < n
      · rw [hjl, upg_copy_last0 hlen hL hp hn hR0 hZ2 he2 (k := k) hkl] at hu'
        cases hU' : upg M (r + (L - 1)) with
        | none => rw [hU'] at hu'; cases hu'
        | some t =>
          rw [hU'] at hu'
          simp only [Option.map_some, Option.some.injEq] at hu'
          have hle := upg_le hU'
          split at hu'
          · rw [Nat.succ_mul] at hu'; omega
          · have ht2 := upg_target_e2 hU'
            have hte : t = r + L := by omega
            rw [hte] at ht2; omega
      · have hkn1 : k = n - 1 := by omega
        subst hkn1
        rw [hjl, upg_none_last0 hlen hL hp hn] at hu'
        cases hu'

end Ytosk.LB

#print axioms Ytosk.LB.counted_root0
