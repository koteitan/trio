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

/-- The state after a child with a successor argument is not a successor. -/
theorem step_not_succ_succ {v pre s Y : T} (ha : isOT (psi s (app Y one) z) = true) :
    isSucc (step v pre s (app Y one) z) = false := by
  have hne : psi s (app Y one) z ≠ one := by
    intro h; unfold one at h
    obtain ⟨-, h2, -⟩ := T.psi.inj h
    have := (app_eq_z h2).2; simp at this
  have has : isSucc (psi s (app Y one) z) = false := isSucc_psi_nz hne
  by_cases hT : Trig v pre s (app Y one)
  · rw [step_trig hT]
    obtain ⟨hi, lo, rfl, hge, hhd, -⟩ := split_decomp (psi (succ s) z z) Y
    obtain ⟨hsp1, hlo1⟩ := split_succ hge hhd
    rw [H_eq ha, hsp1]
    simp only
    rw [if_neg hlo1, isSucc_app _ (by simp)]; exact has
  · rw [step_notrig hT]
    unfold isSucc at has ⊢
    rw [WfCofH1.last_add_of_ne pre (by simp)]; exact has

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (hR12 : R12 M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) (hGN : Good3 (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 he1 he2 hn2 hC hG hCN hGN

omit hUAT hR12 he1 hC hG hCN hGN in
/-- **If the first copy root does not count at `g` in `N`, the children of `r` before `x` are all bump children**,
so they contribute nothing to `o(r)`. -/
theorem t0_y0_zero {g : Nat} (hg : par M 0 r = some g) (hcnt : Counted M g r)
    (hnc : ¬ Counted (TRIO.gexp M r L 0 0 n) g r) :
    sumN (((children M r).filter (fun c => decide (c < r + L))).map (cnt M ρ r)) = z := by
  have hx : r + L + 1 = M.length := hlen
  have hTU : topped (M.take (r + L)) r = true ∧ upg M (r - 1) = some r := by
    by_contra hcon
    apply hnc
    apply counted_first0G hlen hL hp hn2 hR0 hZ2 hSD hZ1 hUAB he2 hg hcnt
    intro ht hu
    exact hcon ⟨ht, hu⟩
  obtain ⟨htop, hu⟩ := hTU
  have hrx : r < r + L := by omega
  have hall : ∀ c ∈ (children M r).filter (fun c => decide (c < r + L)), cnt M ρ r c = z := by
    intro c hc
    have hcT : c ∈ children (M.take (r + L)) r := by rw [children_take]; exact hc
    have hcx : c < r + L := by simpa using (List.mem_filter.mp hc).2
    unfold topped at htop
    cases hl : (children (M.take (r + L)) r).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hl; rw [hl] at hcT; simp at hcT
    | some ℓ =>
      rw [hl] at htop
      simp only [decide_eq_true_eq] at htop
      have he2r : entry M 2 r = 1 := by have := upg_target_e2 hu; have := hZ2 r; omega
      have hlast : children (M.take (r + L)) r = (children (M.take (r + L)) r).dropLast ++ [ℓ] := by
        rw [List.dropLast_append_getLast? _ hl]
      have hb := all_bump_of_last (R0P_take hR0 (r + L)) (Z2_take hZ2 (r + L)) (SibDec_take hSD (r + L))
        (Z1C_take hZ1 (r + L)) (by rw [entry_take M 2 hrx]; exact he2r) hlast htop c hcT
      rw [col_take M hcx, bump_take M hrx] at hb
      exact cnt_unc ρ (Or.inl hb)
  have hmap : ((children M r).filter (fun c => decide (c < r + L))).map (cnt M ρ r) =
      ((children M r).filter (fun c => decide (c < r + L))).map (fun _ => z) :=
    List.map_congr_left hall
  rw [hmap]
  have := sumN_append_zs (l := []) (by simp)
    (((children M r).filter (fun c => decide (c < r + L))).map (fun _ => z))
    (fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; rfl)
  simpa using this

/-- **The frame at `g` in `N`** (`r` counts at `g`): the copies contribute `omid` `m` times and then the value
of the last copy root. -/
theorem t0_og_forms {g : Nat} (hg : par M 0 r = some g) (hcnt : Counted M g r)
    (hσG : ∀ c, c < r → ¬ DepX M (r + L) true c → σ.o c = ρ.o c)
    (hσvg : σ.v g = ρ.v g)
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ) :
    ∃ B m, isOT B = true ∧
      ρ.o g = psi (ρ.v g) (spArg (ρ.v g) B (ρ.o r)) z ∧
      σ.o g = psi (ρ.v g) (spArg (ρ.v g) (spArg (ρ.v g) B (mulT (omid M r L ρ) m))
        (σ.o (r + (n - 1) * L))) z ∧
      ((Counted (TRIO.gexp M r L 0 0 n) g r ∧ m = n - 1) ∨
        (¬ Counted (TRIO.gexp M r L 0 0 n) g r ∧ m = n - 2)) := by
  have hx : r + L + 1 = M.length := hlen
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hgr : g < r := par_lt M 0 r g hg
  have hgM : g < M.length := by omega
  have hgN : g < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hLast : Counted (TRIO.gexp M r L 0 0 n) g (r + (n - 1) * L) :=
    counted_root0 hlen hL hp he1 hR0 hZ2 hSD hZ1 hUAB hR12 hn2 hg hcnt (by omega) (by omega)
  -- the counted children in `M`
  set F := (children M g).filter (fun d => decide (d < r)) with hFdef
  have hchM : children M g = F ++ [r] := children_g_last hlen hL hp hg
  set Lc := F.filter (fun d => decide (Counted M g d)) with hLcdef
  have hclM : CL M g = Lc ++ [r] := by
    unfold CL; rw [hchM, List.filter_append]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_pos hcnt]
    rfl
  -- the counted children in `N`
  set f : Nat → Nat := fun k => r + k * L with hfdef
  have hroots : [r] ++ (List.range (n - 1)).map (fun k => r + (k + 1) * L) =
      (List.range (n - 1)).map f ++ [r + (n - 1) * L] := by
    have e1 : (List.range n).map f = [r] ++ (List.range (n - 1)).map (fun k => r + (k + 1) * L) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [hfdef, Nat.add_sub_cancel]
    have e2 : (List.range n).map f = (List.range (n - 1)).map f ++ [r + (n - 1) * L] := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [List.range_succ, List.map_append]; simp [hfdef]
    rw [← e1, e2]
  set Cm := ((List.range (n - 1)).map f).filter
    (fun d => decide (Counted (TRIO.gexp M r L 0 0 n) g d)) with hCmdef
  have hclN : CL (TRIO.gexp M r L 0 0 n) g = Lc ++ Cm ++ [r + (n - 1) * L] := by
    unfold CL
    rw [children_g0 hlen hL hp hn hg, hchM, List.append_assoc, hroots, List.filter_append,
      List.filter_append]
    have hF' : F.filter (fun d => decide (Counted (TRIO.gexp M r L 0 0 n) g d)) = Lc := by
      apply List.filter_congr
      intro d hd
      have hdr : d < r := by simpa using (List.mem_filter.mp hd).2
      simp only [counted_lt0 hlen hL hp hn hR0 hZ2 he2 hn2 hgr hdr]
    rw [hF', List.append_assoc]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_pos hLast]
    rfl
  have hCmv : Cm.map σ.o = List.replicate Cm.length (omid M r L ρ) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    exact hσmid k (by have := List.mem_range.mp hk; omega)
  have hLcv : Lc.map σ.o = Lc.map ρ.o := by
    apply List.map_congr_left
    intro d hd
    have hdF := (List.mem_filter.mp hd).1
    have hdr : d < r := by simpa using (List.mem_filter.mp hdF).2
    have hdM := (List.mem_filter.mp hdF).1
    apply hσG d hdr
    intro hD
    exact p1_dep hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hdM hrg hdr hD hcnt
  -- the length of `Cm`
  have hCml : (Counted (TRIO.gexp M r L 0 0 n) g r ∧ Cm.length = n - 1) ∨
      (¬ Counted (TRIO.gexp M r L 0 0 n) g r ∧ Cm.length = n - 2) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have hrest : (((List.range n').map Nat.succ).map f).filter
        (fun d => decide (Counted (TRIO.gexp M r L 0 0 (n' + 2)) g d)) =
        ((List.range n').map Nat.succ).map f := by
      apply List.filter_eq_self.mpr
      intro d hd
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hd
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hj'
      have hjn := List.mem_range.mp hj
      simpa [hfdef] using counted_root0 hlen hL hp he1 hR0 hZ2 hSD hZ1 hUAB hR12 hn2 hg hcnt
        (k := j + 1) (by omega) (by omega)
    have hCm' : Cm = (if Counted (TRIO.gexp M r L 0 0 (n' + 2)) g r then [r] else []) ++
        ((List.range n').map Nat.succ).map f := by
      rw [hCmdef, show n' + 2 - 1 = n' + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.filter_cons, hrest]
      simp only [hfdef, Nat.zero_mul, Nat.add_zero, decide_eq_true_eq]
      split <;> rfl
    by_cases hfc : Counted (TRIO.gexp M r L 0 0 (n' + 2)) g r
    · left; refine ⟨hfc, ?_⟩
      rw [hCm', if_pos hfc]; simp
    · right; refine ⟨hfc, ?_⟩
      rw [hCm', if_neg hfc]; simp
  -- the values
  obtain ⟨hsM, hpM⟩ := cl_vals hC hG hgM
  obtain ⟨hsN, hpN⟩ := cl_vals hCN hGN hgN
  rw [hclM] at hsM hpM
  rw [hclN] at hsN hpN
  simp only [List.map_append, List.map_singleton] at hsM hpM hsN hpN
  rw [hLcv, hCmv] at hsN hpN
  have hsO : Single (omid M r L ρ) := by
    rw [← hσmid 0 (by omega)]; simpa using single_o hCN hGN (show r + 0 * L < _ by rw [hlN]; omega)
  have hsumN : sumN (Lc.map ρ.o ++ List.replicate Cm.length (omid M r L ρ) ++ [σ.o (r + (n - 1) * L)]) =
      app (app (sumN (Lc.map ρ.o)) (mulT (omid M r L ρ) Cm.length)) (σ.o (r + (n - 1) * L)) := by
    have hp1 := List.pairwise_append.mp hpN
    rw [sumN_append_dec hsN hpN, sumN_append_dec (fun t ht => hsN t (List.mem_append_left _ ht)) hp1.1,
      sumN_replicate hsO Cm.length, sumN_singleton (hsN _ (by simp))]
  have hsumM : sumN (Lc.map ρ.o ++ [ρ.o r]) = app (sumN (Lc.map ρ.o)) (ρ.o r) := by
    rw [sumN_append_dec hsM hpM, sumN_singleton (hsM _ (by simp))]
  have hoN : σ.o g = psi (ρ.v g) (spArg (ρ.v g) (spArg (ρ.v g) (spArg (ρ.v g) z (sumN (Lc.map ρ.o)))
      (mulT (omid M r L ρ) Cm.length)) (σ.o (r + (n - 1) * L))) z := by
    rw [o_cl_eq hCN hGN hgN, hclN]
    simp only [List.map_append, List.map_singleton]
    rw [hLcv, hCmv, hsumN, spArg_app, spArg_app, hσvg]
  have hoM : ρ.o g = psi (ρ.v g) (spArg (ρ.v g) (spArg (ρ.v g) z (sumN (Lc.map ρ.o))) (ρ.o r)) z := by
    rw [o_cl_eq hC hG hgM, hclM]
    simp only [List.map_append, List.map_singleton]
    rw [hsumM, spArg_app]
  refine ⟨spArg (ρ.v g) z (sumN (Lc.map ρ.o)), Cm.length, ?_, hoM, hoN, hCml⟩
  exact isOT_spArg _ _ z rfl (isOT_sumN _ (fun t ht => (hsM t (List.mem_append_left _ ht)).1))

/-- **The lower bound at `g`** (`r` counts at `g`, `n = k + 2`). -/
theorem t0_og_lb {g k : Nat} (hnk : n = k + 2) (hg : par M 0 r = some g) (hcnt : Counted M g r)
    (hσG : ∀ c, c < r → ¬ DepX M (r + L) true c → σ.o c = ρ.o c)
    (hσvg : σ.v g = ρ.v g)
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ) :
    fsD (ρ.o g) (natT k) < σ.o g ∧
      ∃ X, ρ.o g = psi (ρ.v g) X z ∧ X ≠ z ∧ isSucc X = false := by
  obtain ⟨B, m, hB, hoM, hoN, hm⟩ := t0_og_forms hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 he1 he2 hn2
    hC hG hCN hGN hg hcnt hσG hσvg hσmid
  obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hrM : r < M.length := by omega
  have ha : isOT (ρ.o r) = true := hG.ot_o r hrM
  have hmo : isOT (omid M r L ρ) = true := by
    rw [← hσmid 0 (by omega)]
    simpa using hGN.ot_o (r + 0 * L) (by rw [hlN]; omega)
  have ho1 : Single (σ.o (r + (n - 1) * L)) := by
    apply single_o hCN hGN; rw [hlN]
    have : (n - 1) * L + L = n * L := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  obtain ⟨ho1ot, s1, y1, ho1e⟩ := ho1
  rw [ho1e] at ho1ot hoN
  rw [hor] at ha hoM
  rw [hom] at hmo hoN
  rw [WfQrL4.spArg_single] at hoM
  have hXz := step_ne_z (v := ρ.v g) (pre := B) ha
  have hXs := step_not_succ_succ (v := ρ.v g) (pre := B) ha
  refine ⟨?_, _, hoM, hXz, hXs⟩
  rw [hoM, hoN, fsD_psi hXz hXs, psi_lt_psi_z_iff, WfQrL4.spArg_single]
  refine Or.inr ⟨rfl, lt_of_le_of_lt ?_ (lt_step ho1ot z)⟩
  rcases hm with ⟨_, hm⟩ | ⟨hnc, hm⟩
  · rw [hm, show n - 1 = k + 1 by omega]
    exact step_lb_succ k hB ha hmo
  · have hy0 := t0_y0_zero (ρ := ρ) hlen hL hp hn hR0 hZ2 hSD hZ1 hUAB he2 hn2 hg hcnt hnc
    rw [hy0] at ha hmo ⊢
    have hsp : spArg (ρ.v r) z z = z := rfl
    rw [hsp] at ha hmo ⊢
    simp only [app_z] at ha ⊢
    rw [hm, show n - 2 = k by omega]
    exact step_lb_succ0 k hB ha hmo

end

end Ytosk.LB

#print axioms Ytosk.LB.counted_root0
#print axioms Ytosk.LB.t0_og_lb
