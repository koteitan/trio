/-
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


section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **Seed S3 with a weak last copy** (as `t0_S3`, from `omid + o′(r) ◁ o(r)`). -/
theorem t0_S3W2 {g p : Nat} (hg : par M 0 r = some g) (hpg : par M 0 g = some p)
    (hjb : col M g = bump M p) (h1 : entry M 1 p ≠ 0) (h2 : entry M 2 p ≠ 0)
    (hTD : BumpTermDec M ρ) (hKD : BumpKidsDec M ρ) (hAbs : AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ p)
    {Lb : List Nat} (hchp : children M p = Lb ++ [g])
    (hbL : ∀ d ∈ Lb, bumpTerm (TRIO.gexp M r L 0 0 n) σ p d = bumpTerm M ρ p d)
    (hKv : ∀ d ∈ children M g, d < r → σ.o d = ρ.o d)
    {B0 : T} (hor : ρ.o r = psi (ρ.v r) (app B0 one) z)
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = psi (ρ.v r) B0 z)
    (hT1 : Lhd z (app (psi (ρ.v r) B0 z) (σ.o (r + (n - 1) * L))) (ρ.o r))
    (hlo : σ.o (r + (n - 1) * L) ≤ psi (ρ.v r) B0 z)
    (hV : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 p) = vOpt ρ (par M 1 p))
    (hOTr : ∀ k, k < n → isOT (σ.o (r + k * L)) = true) :
    Lhd z (σ.v p) (ρ.v p) := by
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hgr : g < r := par_lt M 0 r g hg
  have hpgl : p < g := par_lt M 0 g p hpg
  have hpM : p < M.length := by omega
  have hpN : p < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hgp : g ∈ children M p := mem_children_iff.mpr ⟨by omega, hpg⟩
  have hrp : par M 0 r ≠ some p := by rw [hg]; intro h; cases h; omega
  have hchN : children (TRIO.gexp M r L 0 0 n) p = Lb ++ [g] := by
    rw [children_pre0 hlen hL hp hn (by omega) hrp, hchp]
  -- the children of `g`
  set F := (children M g).filter (fun d => decide (d < r)) with hFdef
  have hchM : children M g = F ++ [r] := children_g_last hlen hL hp hg
  have hchgN : children (TRIO.gexp M r L 0 0 n) g =
      F ++ (r :: (List.range (n - 1)).map (fun k => r + (k + 1) * L)) := by
    rw [children_g0 hlen hL hp hn hg, hchM, List.append_assoc]; rfl
  set O := psi (ρ.v r) B0 z with hOdef
  have hrN : r < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hO : Single O := by
    rw [← show σ.o (r + 0 * L) = O from hσmid 0 (by omega)]
    exact ⟨hOTr 0 (by omega), o_psi_form hCN (by rw [hlN]; omega)⟩
  have hmapN : (r :: (List.range (n - 1)).map (fun k => r + (k + 1) * L)).map σ.o =
      List.replicate (n - 1) O ++ [σ.o (r + (n - 1) * L)] := by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    have hl : (r :: (List.range (n - 1)).map (fun k => r + (k + 1) * L)) =
        (List.range n).map (fun k => r + k * L) := by
      rw [show n = (n - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel]
      rfl
    rw [hl, show n = (n - 1) + 1 by omega, List.range_succ, List.map_append, List.map_append,
      Nat.add_sub_cancel]
    congr 1
    rw [List.map_map, List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    exact hσmid k (by have := List.mem_range.mp hk; omega)
  have hFv : F.map σ.o = F.map ρ.o := List.map_congr_left (fun d hd => by
    have := List.mem_filter.mp hd
    exact hKv d this.1 (by simpa using this.2))
  have hbjM : bumpTerm M ρ p g = omega (sumN (F.map ρ.o ++ [ρ.o r])) := by
    unfold bumpTerm; rw [if_pos hjb, hchM, List.map_append, List.map_singleton]
  have hbjN : bumpTerm (TRIO.gexp M r L 0 0 n) σ p g =
      omega (sumN (F.map ρ.o ++ (List.replicate (n - 1) O ++ [σ.o (r + (n - 1) * L)]))) := by
    unfold bumpTerm
    rw [if_pos (by rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]; exact hjb),
      hchgN, List.map_append, hmapN, hFv]
  -- the `G` level
  have hdec := hKD p h1 h2 g hgp hjb
  rw [hchM, List.map_append, List.map_singleton] at hdec
  have hsK : ∀ u ∈ F.map ρ.o, Single u := fun u hu => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
    exact single_o hC hG (by have := (mem_children (List.mem_filter.mp hd).1).2; exact this)
  have hX : Single (ρ.o r) := single_o hC hG (by omega)
  rw [hor] at hdec hX hT1 hbjM
  have hnl : (n - 1) * L + L ≤ n * L := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L (by omega)
  have hlastN : r + (n - 1) * L < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  obtain ⟨hS, hlt, hG'ot⟩ := g3_brelW hn2 hsK hdec hX hO ⟨hOTr (n - 1) (by omega), o_psi_form hCN hlastN⟩ hT1 hlo
  have hGot : isOT (sumN (F.map ρ.o ++ [psi (ρ.v r) (app B0 one) z])) = true := isOT_sumN _ (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact (hsK u h).1
    · simp at h; rw [h]; exact hX.1)
  exact v_bump_lhdW hC hG hCN hpM hpN h1 h2 (entry_pre0 hlen hn 1 (by omega))
    (entry_pre0 hlen hn 2 (by omega)) hV hchp hchN hbL hbjM hbjN hGot hG'ot hS hlt hTD
    hAbs

end

/-- **Seed S3 from the sum-level fact `omid + o′(r) ◁ o(r)`** (any `r`; `t0_S3W`). -/
theorem t0_S3_sum2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    (hT1M : Lhd z (app (omid M r L ρ) ((drop1 M (r + L) rk).o r)) (ρ.o r))
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
    (hAbs : ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ pp) :
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp → Lhd z (σ.v pp) (ρ.v pp) := by
  have K := t0NCtx2 I D hlen hL hp he1 hn2 hCN
  have hn : 1 ≤ n := by omega
  have hx : r + L + 1 = M.length := hlen
  have hx2 : entry M 2 (r + L) = 0 := I.r12 _ he1
  have hDr : DepX M (r + L) true r := depLike_r hlen hL hp hx2 (depLike_depX M (r + L))
  obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good
  intro g hg pp hpg h1 h2 hjb
  have hgr : g < r := par_lt M 0 r g hg
  have hrc : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hppg := par_lt M 0 g pp hpg
  have hgp : g ∈ children M pp := mem_children_iff.mpr ⟨by omega, hpg⟩
  have hpD : DepX M (r + L) false pp := DepX.vbump h1 h2 hgp hjb hrc hDr
  obtain ⟨_, hpnd, hcase⟩ := dv_shape hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hx2 hp (by omega) hpD
  rcases hcase with ⟨h2', _⟩ | ⟨_, Lb, Kb, j', k', hch, _, hchj, _, hKnd, hLnd⟩
  · exact absurd h2' h2
  · have hjg : j' = g := by
      by_contra hne
      have hgL : g ∈ Lb := by
        rw [hch] at hgp
        rcases List.mem_append.mp hgp with h | h
        · exact h
        · simp at h; exact absurd h.symm hne
      exact (hLnd g hgL r hrc).2 hDr
    subst hjg
    have hkr : k' = r := by
      have hchM := children_g_last hlen hL hp hg
      rw [hchj] at hchM
      have := congrArg List.getLast? hchM
      simpa using this
    rw [hkr] at hchj
    have hLj : ∀ d ∈ Lb, d < j' :=
      (sib_order (children_sorted M pp) (R := []) (by rw [hch])).1
    apply t0_S3W2 hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg hpg hjb h1 h2
      I.td I.kd (hAbs _ hg pp hpg h1 h2 hjb) hch
    · intro d hd
      have hdg : par M 0 r ≠ some d := fun h =>
        (hLnd d hd r (mem_children_iff.mpr ⟨by have := hLj d hd; omega, h⟩)).2 hDr
      have hdj := hLj d hd
      apply bumpTerm_eq_of
      · rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]
      · intro _
        rw [children_pre0 hlen hL hp hn (by omega) hdg]
        apply List.map_congr_left
        intro e he
        have her := children_lt_r hlen hL hp (by omega) hdg he
        exact (K.offD e her).1 (hLnd d hd e he).2
    · intro d hd hdr
      have hdK : d ∈ Kb := by
        rw [hchj] at hd
        rcases List.mem_append.mp hd with h | h
        · exact h
        · simp at h; omega
      exact (K.offD d hdr).1 (hKnd d hdK)
    · exact hor
    · intro k hk; rw [K.σmid k hk, hom]
    · rw [K.σlast, ← hom]; exact hT1M
    · rw [K.σlast, ← hom]; exact K.le
    · rw [par1_pre0 hlen hL hp hn (by omega)]
      cases hpp : par M 1 pp with
      | none => rfl
      | some m =>
        have := par_lt M 1 pp m hpp
        exact (K.offD m (by omega)).2 (hpnd m hpp)
    · intro k hk
      by_cases hkn : k + 1 < n
      · rw [K.σmid k hkn]; exact isOT_omid hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN
      · rw [show k = n - 1 by omega, K.σlast]; exact K.GT.ot_o r (by rw [List.length_take]; omega)

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **Seed S2 with a weak last copy** (as `t0_S2G`). -/
theorem t0_S2GW2 {g : Nat} (hg : par M 0 r = some g) (hjb : col M r = bump M g)
    (h1 : entry M 1 g ≠ 0) (h2 : entry M 2 g ≠ 0)
    (hTD : BumpTermDec M ρ) (hAbs : AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g)
    (hbF : ∀ d, d ∈ children M g → d < r →
      bumpTerm (TRIO.gexp M r L 0 0 n) σ g d = bumpTerm M ρ g d)
    (hbroot : ∀ k, k + 1 < n → bumpTerm (TRIO.gexp M r L 0 0 n) σ g (r + k * L) =
      omega (sumN ((children (M.take (r + L)) r).map ρ.o)))
    {O' : T} (hblast : bumpTerm (TRIO.gexp M r L 0 0 n) σ g (r + (n - 1) * L) = O') (hO'S : Single O')
    (hT1 : Lhd z (app (omega (sumN ((children (M.take (r + L)) r).map ρ.o))) O')
      (omega (app (sumN ((children (M.take (r + L)) r).map ρ.o)) one)))
    (hO'le : O' ≤ omega (sumN ((children (M.take (r + L)) r).map ρ.o)))
    (hV : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 g) = vOpt ρ (par M 1 g)) :
    Lhd z (σ.v g) (ρ.v g) := by
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hgr : g < r := par_lt M 0 r g hg
  have hgM : g < M.length := by omega
  have hgN : g < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  set G0 := sumN ((children (M.take (r + L)) r).map ρ.o) with hG0
  have hG0ot : isOT G0 = true := isOT_sumN _ (fun t ht => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    rw [children_take, List.mem_filter] at hc
    exact hG.ot_o c (mem_children hc.1).2)
  -- the bump term of `r` in `M`
  have hbr : bumpTerm M ρ g r = omega (app G0 one) := by
    unfold bumpTerm
    rw [if_pos hjb]
    have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
    rw [children_split_x (x := r + L) hlen hxr, List.map_append, List.map_singleton,
      o_x_one hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG, sumN_snoc,
      ← children_take, ← hG0, sf_ot (isOT_add hG0ot rfl), add_one_eq_app]
  -- the children of `g`
  set F := (children M g).filter (fun d => decide (d < r)) with hFdef
  have hchM : children M g = F ++ [r] := children_g_last hlen hL hp hg
  set f : Nat → Nat := fun k => r + k * L with hfdef
  have hchN : children (TRIO.gexp M r L 0 0 n) g = F ++ (List.range n).map f := by
    rw [children_g0 hlen hL hp hn hg, hchM, List.append_assoc]
    congr 1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [hfdef]
  set Lb := F.map (bumpTerm M ρ g) with hLb
  set O := omega G0 with hOdef
  set X := omega (app G0 one) with hXdef
  have hmapM : (children M g).map (bumpTerm M ρ g) = Lb ++ [X] := by
    rw [hchM, List.map_append, List.map_singleton, hbr]
  have hmapN : (children (TRIO.gexp M r L 0 0 n) g).map (bumpTerm (TRIO.gexp M r L 0 0 n) σ g) =
      Lb ++ (List.replicate (n - 1) O ++ [O']) := by
    rw [hchN, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro d hd
      have := List.mem_filter.mp hd
      exact hbF d this.1 (by simpa using this.2)
    · have hr : List.range n = List.range (n - 1) ++ [n - 1] := by
        rw [← List.range_succ]; congr 1; omega
      rw [hr, List.map_append]
      congr 1
      · rw [List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
        exact hbroot k (by have := List.mem_range.mp hk; omega)
      · simp only [List.map_cons, List.map_nil]
        exact congrArg (fun t => [t]) hblast
  -- the shapes
  obtain ⟨sO, bO, hOf, hXf⟩ := omega_succ_form hG0ot
  have hO : Single O := single_omega hG0ot
  have hXot : isOT (app G0 one) = true := by have := isOT_succ hG0ot; simpa [succ] using this
  have hX : Single X := single_omega hXot
  have hOX : O < X := omega_lt_omega hG0ot hXot (lt_app_one G0)
  have hlm : ∀ k, Lhd z (mulT O k) X := by
    intro k; rw [hOdef, hXdef, hOf, hXf]; exact lhd_mulT k
  -- the `p` level
  set V := vOpt ρ (par M 1 g) with hVdef
  have hVot : isOT V = true := by
    rw [hVdef]
    cases hpp : par M 1 g with
    | none => rfl
    | some m => exact hG.ot_v m (by have := par_lt M 1 g m hpp; omega)
  have hLbot : ∀ t ∈ Lb, isOT t = true := fun t ht => by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG g d
  set Pl := nzs Lb with hPl
  have hnzT : ∀ (T0 : List T), (∀ t ∈ T0, Single t) →
      sumN (one :: (Lb ++ T0)) = sumN (one :: Pl ++ T0) := by
    intro T0 hT0
    rw [sumN_nzs (l := one :: (Lb ++ T0)) (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · rcases List.mem_append.mp ht with ht | ht
        · exact hLbot t ht
        · exact (hT0 t ht).1)]
    have hT : T0.filter (fun t => !decide (t = z)) = T0 := by
      rw [List.filter_eq_self]; intro t ht; simpa using single_ne_z (hT0 t ht)
    simp only [nzs, List.filter_cons, List.filter_append]
    simp [one]
    rw [hT, hPl, nzs]; simp
  have hsP : ∀ q ∈ Pl, Single q := by
    intro q hq
    rw [hPl, nzs, List.mem_filter] at hq
    obtain ⟨hq, hqz⟩ := hq
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq
    unfold bumpTerm at hqz ⊢
    by_cases hb : col M d = bump M g
    · rw [if_pos hb]
      exact single_omega (by
        apply isOT_sumN; intro t ht
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht; exact hG.ot_o k (mem_children hk).2)
    · rw [if_neg hb] at hqz; simp at hqz
  have hdecP := hTD g h1 h2
  rw [hmapM, nzs_append, nzs_single (single_ne_z hX)] at hdecP
  have hpre := List.pairwise_append.mp hdecP
  have hpP : Pl.Pairwise (fun a b => b ≤ a) := hpre.1
  have hPt : ∀ q ∈ Pl, X ≤ q := fun q hq => hpre.2.2 q hq _ (by simp)
  have hT0s : ∀ t ∈ List.replicate (n - 1) O ++ [O'], Single t := fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · rw [(List.mem_replicate.mp h).2]; exact hO
    · simp at h; rw [h]; exact hO'S
  obtain ⟨hS, hlt⟩ := s2_p2W hn2 hsP hpP hPt hO hO'S hX hOX hlm ⟨sO, bO, hOf, hXf⟩ hT1 hO'le
  have hPot : ∀ t ∈ one :: Pl, isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · exact (hsP t ht).1
  have hp'ot : isOT (sumN (one :: Pl ++ (List.replicate (n - 1) O ++ [O']))) = true := isOT_sumN _ (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hPot t h
    · exact (hT0s t h).1)
  have hpot : isOT (sumN (one :: Pl ++ [X])) = true := isOT_sumN _ (fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact hPot t h
    · simp at h; rw [h]; exact hX.1)
  have ev : ρ.v g = add V (omega (sumN (one :: Pl ++ [X]))) := by
    rw [(hC g hgM).2]; unfold vRhs
    rw [if_neg h1, if_neg h2, hmapM, hnzT [X] (by simp [hX]),
      sf_ot (isOT_add hVot (isOT_omega hpot))]
  have ev' : σ.v g = add V (omega (sumN (one :: Pl ++ (List.replicate (n - 1) O ++ [O'])))) := by
    rw [(hCN g hgN).2]; unfold vRhs
    rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg h2, hV,
      hmapN, hnzT (List.replicate (n - 1) O ++ [O']) hT0s,
      sf_ot (isOT_add hVot (isOT_omega hp'ot))]
  have hW := brelS_lhdE (brelS_omega hp'ot hpot hS)
  have hbW : bumpW M ρ g = omega (sumN (one :: Pl ++ [X])) := by
    unfold bumpW; rw [hmapM, hnzT [X] (by simp [hX])]
  have hbWN : bumpW (TRIO.gexp M r L 0 0 n) σ g =
      omega (sumN (one :: Pl ++ (List.replicate (n - 1) O ++ [O']))) := by
    unfold bumpW; rw [hmapN, hnzT (List.replicate (n - 1) O ++ [O']) hT0s]
  have hE : LhdE (σ.v g) (ρ.v g) := by
    rw [ev', ev]
    apply v_strong hVot (single_omega hp'ot) (single_omega hpot) hW
    intro q hq hn' hlt'
    by_cases hWE : omega (sumN (one :: Pl ++ [X])) < E0
    · exact lhd_lt_small (isOT_mem_summands hVot hq) hWE hlt'
    · rw [← hbW]
      apply hAbs q hq _ (by rw [hbWN]; exact hn') (by rw [hbW]; exact hlt')
      intro hq2
      apply hn'
      have h2le : two ≤ sumN (one :: Pl ++ (List.replicate (n - 1) O ++ [O'])) :=
        two_le_sumN_one_cons (by simp) (fun t ht => by
          rcases List.mem_append.mp ht with h | h
          · exact hsP t h
          · exact hT0s t h)
      have hom : psi z two z ≤ omega (sumN (one :: Pl ++ (List.replicate (n - 1) O ++ [O']))) := by
        rw [← omega_small two_lt_E0]
        rcases (le_iff _ _).mp h2le with h' | h'
        · exact le_of_lt (omega_lt_omega isOT_two hp'ot h')
        · rw [h']
      exact lt_of_lt_of_le hq2 hom
  apply lhd_of_lhdE_lt hE
  rw [ev', ev]
  exact add_lt_add_left _ (omega_lt_omega hp'ot hpot hlt)

end

/-- **Seed S2 from the sum-level fact `ω^{G0} + ω^{G0′} ◁ ω^{G0 + 1}`** (`t0_S2GW`; `G0`, `G0′` the sums of the children
of `r` in `M.take x` under `ρ`, `ρ′`). -/
theorem t0_S2_sum2 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    (hT1M : Lhd z (app (omega (sumN ((children (M.take (r + L)) r).map ρ.o)))
      (omega (sumN ((children (M.take (r + L)) r).map (drop1 M (r + L) rk).o))))
      (omega (app (sumN ((children (M.take (r + L)) r).map ρ.o)) one)))
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
    (hAbs : ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g) :
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      Lhd z (σ.v g) (ρ.v g) := by
  have K := t0NCtx2 I D hlen hL hp he1 hn2 hCN
  have hn : 1 ≤ n := by omega
  have hx : r + L + 1 = M.length := hlen
  have hx2 : entry M 2 (r + L) = 0 := I.r12 _ he1
  set ρ' := drop1 M (r + L) rk with hρ'
  have hDP := D.po
  rw [show M.length - 1 = r + L by omega] at hDP
  have hdrop : ∀ k, k < r + L → PO ρ ρ' k ∧ PV2 M ρ ρ' k := hDP
  set N := TRIO.gexp M r L 0 0 n with hNdef
  have hlN : N.length = r + n * L := lenN0 hlen hn
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hnl : (n - 1) * L + L = n * L := by rw [← Nat.succ_mul]; congr 1; omega
  intro g hg hjb h1 h2
  have hgr : g < r := par_lt M 0 r g hg
  have hrc : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  have hgD : DepX M (r + L) false g := DepX.vbump h1 h2 hrc hjb hxr DepX.leaf
  obtain ⟨_, hpnd, hcase⟩ := dv_shape hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hx2 hp (by omega) hgD
  rcases hcase with ⟨h2', _⟩ | ⟨_, Lb, Kb, j', k', hch, _, hchj, _, hKnd, hLnd⟩
  · exact absurd h2' h2
  · have hchM := children_g_last hlen hL hp hg
    have hjr : j' = r := by
      have := congrArg List.getLast? (hch.symm.trans hchM)
      simpa using this
    subst hjr
    -- the children of `r` in `M.take x` and the last copy
    have hG0'ot : isOT (sumN ((children (M.take (j' + L)) j').map ρ'.o)) = true := isOT_sumN _ (fun t ht => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      exact K.GT.ot_o c (mem_children hc).2)
    have hG0ot : isOT (sumN ((children (M.take (j' + L)) j').map ρ.o)) = true := isOT_sumN _ (fun t ht => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      rw [children_take, List.mem_filter] at hc
      exact I.good.ot_o c (mem_children hc.1).2)
    have hcopy : ∀ k, k < n → bumpTerm N σ g (j' + k * L) =
        omega (sumN (((children M j').filter (fun c => decide (c < j' + L))).map
          (σ.o ∘ shk j' (k * L)))) := by
      intro k hk
      have hcolk : col N (j' + k * L) = bump N g := by
        rw [col_root0 hlen hL hp hn hk, bump_pre0 hlen hL hp hn (by omega)]; exact hjb
      unfold bumpTerm
      rw [if_pos hcolk]
      have hch0 := children_copy0 hlen hL hp hn (k := k) (q := 0) hk hL
      rw [Nat.add_zero, Nat.add_zero] at hch0
      rw [hch0, List.map_map]
    apply t0_S2GW2 (O' := omega (sumN ((children (M.take (j' + L)) j').map ρ'.o))) hlen hL hp hn I.r0p I.z2
      I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg hjb h1 h2 I.td (hAbs g hg hjb h1 h2)
    · intro d hd hdr
      have hdL : d ∈ Lb := by
        rw [hch] at hd
        rcases List.mem_append.mp hd with h | h
        · exact h
        · simp at h; omega
      have hdg : par M 0 j' ≠ some d := by
        intro h'; rw [hg] at h'; cases h'; have := (mem_children hd).1; omega
      apply bumpTerm_eq_of
      · rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]
      · intro _
        rw [children_pre0 hlen hL hp hn hdr hdg]
        apply List.map_congr_left
        intro e he
        have her := children_lt_r hlen hL hp hdr hdg he
        exact (K.offD e her).1 (hLnd d hdL e he).2
    · intro k hkn
      rw [hcopy k (by omega), children_take]
      congr 1; congr 1
      apply List.map_congr_left
      intro c hc
      rw [List.mem_filter] at hc
      have hcgt := (mem_children hc.1).1
      have hcx : c < j' + L := by simpa using hc.2
      obtain ⟨q', rfl⟩ : ∃ q', c = j' + q' := ⟨c - j', by omega⟩
      simp only [Function.comp]
      rw [shk_B, (K.σB _ (by omega) (by
        rw [hlN]; have : k * L + L ≤ n * L := by
          have := Nat.mul_le_mul_right L (show k + 1 ≤ n by omega); rw [Nat.succ_mul] at this
          exact this
        omega)).1, tau_o_mid hkn (by omega) (by omega)]
    · rw [hcopy (n - 1) (by omega), children_take]
      congr 1; congr 1
      apply List.map_congr_left
      intro c hc
      rw [List.mem_filter] at hc
      have hcgt := (mem_children hc.1).1
      have hcx : c < j' + L := by simpa using hc.2
      obtain ⟨q', rfl⟩ : ∃ q', c = j' + q' := ⟨c - j', by omega⟩
      simp only [Function.comp]
      rw [shk_B, (K.σB _ (by omega) (by rw [hlN]; omega)).1, tau_o_last (by omega)]
    · exact single_omega hG0'ot
    · exact hT1M
    · exact omega_le_omega hG0'ot hG0ot (g0le_of_po2 I.good K.GT hdrop)
    · rw [par1_pre0 hlen hL hp hn hgr]
      cases hpp : par M 1 g with
      | none => rfl
      | some m =>
        have := par_lt M 1 g m hpp
        exact (K.offD m (by omega)).2 (hpnd m hpp)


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

