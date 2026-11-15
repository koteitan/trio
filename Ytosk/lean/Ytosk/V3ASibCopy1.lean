/-
**The sibling comparison of the copy pairs at `t = 1` (agent Sib, 2026-11-15).**

`N = M[n]`, `P = M[n − 1]`, `x = r + L`, `t = 1` (row 1 of the copies does not ascend).

- `v_stable_of_read`: a column `g` that is read by a column `d` (as `P_1(d)`, or as an upgrade target of `d` that
  is an ancestor of `d`) keeps its `v` in every prefix that contains `d` (`chg_struct`: a changed `v` has no
  `P_1`-child; `no_anc_upg`).
- `copy_vals_t1`: the values of the copy columns of `N` are those of `P`, `σ(r + L + a) = ρP(r + a)`
  (`cons_copy` for the glued valuation, `agree_of_eqs`), given that the low reads have the same `v` in `N` and `P`.
- `sibCopy_t1_step`, `sibColW_expand_t1`: the comparison of `P` passes to the pairs of `N` in the copies;
  induction on `n`.  The pairs before the copies need `StepMonoSib1`.
-/
import Ytosk.V3ASibCopy2

namespace Ytosk.ASib
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- `M[n − 1]` is a prefix of `M[n]`. -/
theorem gexp_take_prev {M : Mat} {r L d0 d1 n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hn : 1 ≤ n) :
    (TRIO.gexp M r L d0 d1 n).take (r + (n - 1) * L) = TRIO.gexp M r L d0 d1 (n - 1) := by
  have hlN : (TRIO.gexp M r L d0 d1 n).length = r + n * L := TRIO.gexp_length hlen
  have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
  have hnL : n * L = (n - 1) * L + L := by rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
  apply List.ext_getElem
  · simp only [List.length_take, hlN, hlP]; omega
  · intro i h1 h2
    simp only [List.getElem_take]
    have hi : i < r + (n - 1) * L := by rw [hlP] at h2; exact h2
    have hg : (TRIO.gexp M r L d0 d1 n).getD i (0, 0, 0) =
        (TRIO.gexp M r L d0 d1 (n - 1)).getD i (0, 0, 0) := by
      rcases Nat.lt_or_ge i r with h | h
      · rw [TRIO.gexp_getD_low hlen h, TRIO.gexp_getD_low hlen h]
      · obtain ⟨k, q, hk, hq, rfl⟩ := copy_decomp hL h hi
        rw [TRIO.gexp_getD_mir hlen (show k < n by omega) hq, TRIO.gexp_getD_mir hlen hk hq]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    simpa using hg

/-- **One drop**: a column `g` read by a column `d < x` keeps its `v` in `M.take x`. -/
theorem v_stable_drop {M : Mat} {ρ ρ' : Valn} {rk' : Bool → Nat → Nat} {x : Nat}
    (hx : x + 1 = M.length) (hM : Std M) (hS : M ≠ SRO) (hC : Cons M ρ) (hG : Good3 M ρ)
    (hC' : Cons (M.take x) ρ') (hR' : Rk (M.take x) rk') {g d : Nat} (hdx : d < x)
    (hread : par M 1 d = some g ∨ (upg M d = some g ∧ g ≠ d + 1)) : ρ'.v g = ρ.v g := by
  have S := sInv_std hM hS
  have hgd : g < d := by
    rcases hread with h | ⟨h, hne⟩
    · exact par_lt M 1 d g h
    · obtain ⟨_, _, _, _, hcase⟩ := upg_spec h
      rcases hcase with h' | ⟨_, h'⟩
      · exact absurd h' hne
      · exact h'
  have hgx : g < x := by omega
  by_cases hch : ChgX M x false g
  · exfalso
    obtain ⟨hTop, _⟩ := chg_struct hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hch
    have hT := hTop rfl hgx
    rcases hread with hpar | ⟨hupg, hne⟩
    · exact hT.2.2 d hdx hpar
    · obtain ⟨_, _, _, _, hcase⟩ := upg_spec hupg
      rcases hcase with h' | ⟨hA, hlt⟩
      · exact hne h'
      · exact no_anc_upg hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hT hgx hupg hA hlt
  · exact ((chg_off hx hC hG hC' hR') g hgx).2 hch

/-- **Along the prefixes**: a column `g` read by `d` keeps its `v` in every prefix `N.take k` with `d < k`. -/
theorem v_stable_of_read {N : Mat} {σ : Valn} {rkN : Bool → Nat → Nat}
    (hN : Std N) (hS : N ≠ SRO) (I : Inv3V3 N σ rkN)
    (hp : ∀ j, 1 ≤ j → j < N.length → Inv3V3 (N.take j) (drop1 N j rkN) rkN)
    {g d : Nat} (hread : par N 1 d = some g ∨ (upg N d = some g ∧ g ≠ d + 1)) :
    ∀ k, d < k → k < N.length → (drop1 N k rkN).v g = σ.v g := by
  have key : ∀ m k, d < k → k + 1 + m = N.length → (drop1 N k rkN).v g = σ.v g := by
    intro m
    induction m with
    | zero =>
      intro k hdk hkl
      have IP := hp k (by omega) (by omega)
      exact v_stable_drop (x := k) (by omega) hN hS I.cons I.good IP.cons IP.rank hdk hread
    | succ m ih =>
      intro k hdk hkl
      have h1 := ih (k + 1) (by omega) (by omega)
      have I1 := hp (k + 1) (by omega) (by omega)
      have IP := hp k (by omega) (by omega)
      have hSP := std_take hN (k + 1) (by omega)
      have hNP := ne_SRO_of_rk I1.rank
      have hlenT : (N.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      have hreadT : par (N.take (k + 1)) 1 d = some g ∨ (upg (N.take (k + 1)) d = some g ∧ g ≠ d + 1) := by
        rcases hread with h | ⟨h, hne⟩
        · exact Or.inl (by rw [par_take N 1 d (by omega)]; exact h)
        · exact Or.inr ⟨by rw [upg_take N (by omega)]; exact h, hne⟩
      have h2 := v_stable_drop (M := N.take (k + 1)) (ρ := drop1 N (k + 1) rkN) (ρ' := drop1 N k rkN)
        (rk' := rkN) (x := k) (by omega) hSP hNP I1.cons I1.good
        (by rw [take_take_succ]; exact IP.cons) (by rw [take_take_succ]; exact IP.rank) hdk hreadT
      rw [h2, h1]
  intro k hdk hkl
  exact key (N.length - (k + 1)) k hdk (by omega)

section
variable {M : Mat} {r L d0 n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hA : Anc0 M r (r + L)) (hd0e : entry M 0 (r + L) = entry M 0 r + d0) (hn : 2 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
include hlen hL hA hd0e hn hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2

/-- **The values of the copy columns at `t = 1`** are those of `P = M[n − 1]`, given the equality of `v` at the
low reads. -/
theorem copy_vals_t1 {σ ρP : Valn} {rkN : Bool → Nat → Nat}
    (hCN : Cons (TRIO.gexp M r L d0 0 n) σ) (hRN : Rk (TRIO.gexp M r L d0 0 n) rkN)
    (hCP : Cons (TRIO.gexp M r L d0 0 (n - 1)) ρP)
    (hlow : ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → σ.v g = ρP.v g) :
    ∀ a, a < (n - 1) * L → σ.o (r + L + a) = ρP.o (r + a) ∧ σ.v (r + L + a) = ρP.v (r + a) := by
  have hrx : r ≠ r + L := by omega
  have hpath := hpath_of_par1 h1 hA hrx
  have hz2 := hZ2 r
  have hnd := hnd_t1 hlen hL hA hd0e hR0 hZ2 hSD hZ1 hUAT hUAB h1 hx2 n hn
  have hlN := len_N (d0 := d0) hlen hn
  have hlP := len_P (d0 := d0) (n := n) hlen
  have h0L : 0 < (n - 1) * L := Nat.mul_pos (by omega) hL
  -- the glued valuation: `σ` before `x`, the shifted `ρP` from `x` on
  have hτlow : ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) →
      (glueZ M (r + L) σ (shiftV ρP L) (fun _ => z)).v g = σ.v g :=
    fun g hg a ha h => glueZ_v_lt σ (shiftV ρP L) _ (by omega) (hnd g hg a ha h)
  have hcc := cons_copy (ρ := σ) (Z := fun _ => z) hlen hL hA hd0e hn hpath hz2 hCP
    (fun g hg a ha h => (hτlow g hg a ha h).trans (hlow g hg a ha h))
  have hτo : ∀ i, r + L ≤ i → (glueZ M (r + L) σ (shiftV ρP L) (fun _ => z)).o i = ρP.o (i - L) :=
    fun i hi => by rw [glueZ_o_ge σ (shiftV ρP L) _ hi]; rfl
  have hτv : ∀ i, r + L ≤ i → (glueZ M (r + L) σ (shiftV ρP L) (fun _ => z)).v i = ρP.v (i - L) :=
    fun i hi => by rw [glueZ_v_ge σ (shiftV ρP L) _ hi]; rfl
  generalize hτdef : glueZ M (r + L) σ (shiftV ρP L) (fun _ => z) = τ at hτlow hcc hτo hτv
  let τ2 : Valn := ⟨fun i => if i < r + L then σ.o i else τ.o i, fun i => if i < r + L then σ.v i else τ.v i⟩
  have hτ2o : ∀ i, r + L ≤ i → τ2.o i = τ.o i := fun i hi => if_neg (by omega)
  have hτ2v : ∀ i, r + L ≤ i → τ2.v i = τ.v i := fun i hi => if_neg (by omega)
  have hτ2vl : ∀ i, i < r + L → τ2.v i = σ.v i := fun i hi => if_pos hi
  have key := WfQrL8.agree_of_eqs (τ := τ2) (fun _ i => i < r + L) hCN hRN
    (by
      intro b i _ hi
      cases b
      · show σ.v i = τ2.v i
        exact (if_pos hi).symm
      · show σ.o i = τ2.o i
        exact (if_pos hi).symm)
    (by
      intro i hiN hi
      obtain ⟨a, rfl, ha⟩ : ∃ a, i = r + L + a ∧ a < (n - 1) * L := ⟨i - (r + L), by omega, by omega⟩
      rw [hτ2o _ (by omega), (hcc a ha).1]
      apply oRhs_congr
      · exact (hτ2v _ (by omega)).symm
      · intro c hc _ _
        rw [children_shift hlen hL hA hd0e hn ha] at hc
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        have := (mem_children hc').1
        exact (hτ2o _ (by omega)).symm)
    (by
      intro i hiN hi
      obtain ⟨a, rfl, ha⟩ : ∃ a, i = r + L + a ∧ a < (n - 1) * L := ⟨i - (r + L), by omega, by omega⟩
      rw [hτ2v _ (by omega), (hcc a ha).2]
      apply vRhs_congr
      · intro m _ hm
        by_cases hmx : m < r + L
        · rw [hτ2vl m hmx]
          rcases Nat.eq_zero_or_pos a with ha0 | ha0
          · subst ha0
            rw [Nat.add_zero, par1_root hlen hL hA hd0e hn hpath] at hm
            have hmr := par_lt M 1 r m hm
            exact hτlow m (by omega) 0 h0L
              (Or.inl (by rw [Nat.add_zero, par_gexp_pre hlen (show 1 ≤ n - 1 by omega) 1 (by omega)]; exact hm))
          · rw [par1_copy hlen hL hA hd0e hn hpath ha0 ha] at hm
            cases hq : par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) with
            | none => rw [hq] at hm; cases hm
            | some p' =>
              rw [hq] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              by_cases hrp : r ≤ p'
              · rw [if_pos hrp] at hm; omega
              · rw [if_neg hrp] at hm
                subst hm
                exact hτlow p' (by omega) a ha (Or.inl hq)
        · exact (hτ2v m (by omega)).symm
      · intro k _ _ hk
        by_cases hkx : k < r + L
        · rw [hτ2vl k hkx]
          rcases Nat.eq_zero_or_pos a with ha0 | ha0
          · subst ha0
            rw [Nat.add_zero, upg_root hlen hL hA hd0e hn hpath hz2] at hk
            have hkr := upgP_root_lt hlen hL hA hd0e hn hk
            exact hτlow k (by omega) 0 h0L (Or.inr (by rw [Nat.add_zero]; exact hk))
          · rw [upg_copy hlen hL hA hd0e hn hpath ha0 ha] at hk
            cases hq : upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) with
            | none => rw [hq] at hk; cases hk
            | some t =>
              rw [hq] at hk
              simp only [Option.map_some, Option.some.injEq] at hk
              by_cases hrt : r < t
              · rw [if_pos hrt] at hk; omega
              · rw [if_neg hrt] at hk
                subst hk
                exact hτlow t (by omega) a ha (Or.inr hq)
        · exact (hτ2v k (by omega)).symm
      · intro j hj _ _ _ k hk
        have hj1 := (mem_children hj).1
        have hk1 := (mem_children hk).1
        exact (hτ2o k (by omega)).symm)
  intro a ha
  have ho := key _ true (r + L + a) (Nat.lt_succ_self _) (by rw [hlN]; omega)
  have hv := key _ false (r + L + a) (Nat.lt_succ_self _) (by rw [hlN]; omega)
  have ho' : σ.o (r + L + a) = τ2.o (r + L + a) := ho
  have hv' : σ.v (r + L + a) = τ2.v (r + L + a) := hv
  rw [ho', hv', hτ2o _ (by omega), hτ2v _ (by omega), hτo _ (by omega), hτv _ (by omega),
    show r + L + a - L = r + a by omega]
  exact ⟨rfl, rfl⟩

end

/-- **One step of the copies at `t = 1`**: the comparison of `P = M[n − 1]` gives that of the pairs of
`N = M[n]` with `x ≤ w`. -/
theorem sibCopy_t1_step (hD : HDropV3) (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (hs : TRIO.srow M (M.length - 1) = 1)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat} (IN : Inv3V3 (expand M n) σ rkN)
    {ρP : Valn} {rkP : Bool → Nat → Nat} (IP : Inv3V3 (expand M (n - 1)) ρP rkP)
    (hWP : SibColW (expand M (n - 1)) ρP) {p u w : Nat}
    (hu : u ∈ children (expand M n) p) (hw : w ∈ children (expand M n) p) (huw : u < w)
    (hnext : ∀ e ∈ children (expand M n) p, u < e → w ≤ e)
    (hcol : col (expand M n) u = col (expand M n) w) (hxw : M.length - 1 ≤ w) : σ.v w ≤ σ.v u := by
  have S := C.S
  obtain ⟨r, hr⟩ := parLast_of S.e00 S.r01 S.r12 hz
  rw [hs] at hr
  have hrx := par_lt M 1 (M.length - 1) r hr
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  have hL0 : 0 < L := by omega
  have hx2 : entry M 2 (r + L) = 0 := by
    unfold TRIO.srow at hs
    split_ifs at hs with he2 he1
    · cases hs
    · show entry M 2 (r + L) = 0
      have : ¬ 0 < entry M 2 (M.length - 1) := he2
      rw [hL] at this; omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) 0 m := by
    intro m
    have h := expand_eq_gexp_t1 M m (by omega) hzT (by rw [hs]; exact hr) hs
    rw [hL] at h
    simp only [Nat.add_sub_cancel_left] at h
    exact h
  rw [hL] at hr
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  have hNstd : Std (expand M n) := Std.exp n C.std
  have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
  have hpN := prefix_inv hD hF hNstd hNS IN
  have hCP := IP.cons
  have hRP := IP.rank
  rw [hexp n] at IN hNstd hNS hpN hu hw hnext hcol
  rw [hexp (n - 1)] at hCP hRP hWP
  generalize hd0 : entry M 0 (r + L) - entry M 0 r = d0 at *
  have hd0e : entry M 0 (r + L) = entry M 0 r + d0 := by omega
  have hCN := IN.cons
  have hRN := IN.rank
  have hlN := len_N (d0 := d0) hlen hn
  have hlP := len_P (d0 := d0) (n := n) hlen
  have hn1L : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hprefix := gexp_take_prev (d0 := d0) (d1 := 0) hlen hL0 (show 1 ≤ n by omega)
  -- the low reads have the same `v` in `N` and in `P`
  have hlow : ∀ g, g ≤ r → ∀ a, a < (n - 1) * L →
      (par (TRIO.gexp M r L d0 0 (n - 1)) 1 (r + a) = some g ∨
        upg (TRIO.gexp M r L d0 0 (n - 1)) (r + a) = some g) → σ.v g = ρP.v g := by
    intro g hg a ha h
    have hread : par (TRIO.gexp M r L d0 0 n) 1 (r + a) = some g ∨
        (upg (TRIO.gexp M r L d0 0 n) (r + a) = some g ∧ g ≠ r + a + 1) := by
      rcases h with h | h
      · left
        rw [← par_take (TRIO.gexp M r L d0 0 n) 1 (r + a) (show r + a < r + (n - 1) * L by omega), hprefix]
        exact h
      · right
        have hlt := upg_lt_len h
        rw [hlP] at hlt
        refine ⟨?_, by omega⟩
        rw [← upg_take (TRIO.gexp M r L d0 0 n) (show r + a + 1 < r + (n - 1) * L by omega), hprefix]
        exact h
    have hst := v_stable_of_read hNstd hNS IN hpN hread (r + (n - 1) * L) (by omega) (by rw [hlN]; omega)
    have IK := hpN (r + (n - 1) * L) (by omega) (by rw [hlN]; omega)
    have hcK := IK.cons
    rw [hprefix] at hcK
    have hAg := agree_of_cons hcK hCP hRP
    rw [← hst, (hAg g (by rw [hlP]; omega)).2]
  have hcv := copy_vals_t1 hlen hL0 hA hd0e hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hr hx2 hCN hRN hCP hlow
  have hwN : w < r + L + (n - 1) * L := by have := (mem_children hw).2; rw [hlN] at this; exact this
  have hpw := (mem_children hw).1
  rcases Nat.eq_or_lt_of_le (show r + L ≤ w by omega) with hwx | hwx
  · -- `w` is the copy root: no such pair
    exfalso
    subst hwx
    have hch := children_N_lt hlen hL0 hA hd0e hn (show p < r + L by omega)
    rw [hch] at hu hw hnext
    obtain ⟨A, B, hsplit⟩ := consec_split (children_sorted _ p) hu hw huw
      (fun e he hbet => by have := hnext e he hbet.1; omega)
    have hle := S.sibDec p A B u (r + L) hsplit
    have hcu : col (TRIO.gexp M r L d0 0 n) u = col M u := col_gexp_pre hlen (show 1 ≤ n by omega) huw
    have hcx := col_copy (d0 := d0) hlen hL0 hn (a := 0) (by omega)
    rw [Nat.add_zero, Nat.add_zero, entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 0 (by omega),
      entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 1 (by omega),
      entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 2 (by omega)] at hcx
    rw [hcu, hcx, col_eq_entries] at hcol
    simp only [Prod.mk.injEq] at hcol
    rw [col_eq_entries, col_eq_entries] at hle
    unfold colLe at hle
    simp only at hle
    have := par1_entry_lt hr
    omega
  · obtain ⟨w', hw'⟩ : ∃ w', w = w' + L := ⟨w - L, by omega⟩
    subst hw'
    have hw'r : r < w' := by omega
    have hw'P : w' < r + (n - 1) * L := by omega
    obtain ⟨p', hp', hp'r⟩ := parP_ge hlen hL0 hA hd0e hn (j := w' - r) (by omega) (by omega)
    rw [show r + (w' - r) = w' by omega] at hp'
    have hp'w := par_lt _ 0 w' p' hp'
    have hw'ch : w' ∈ children (TRIO.gexp M r L d0 0 (n - 1)) p' :=
      mem_children_iff.mpr ⟨by rw [hlP]; exact hw'P, hp'⟩
    have hchN := children_shift hlen hL0 hA hd0e hn (p := p' - r) (by omega)
    rw [show r + (p' - r) = p' by omega] at hchN
    have hwch : w' + L ∈ children (TRIO.gexp M r L d0 0 n) (r + L + (p' - r)) := by
      rw [hchN]; exact List.mem_map.mpr ⟨w', hw'ch, rfl⟩
    have hpeq : p = r + L + (p' - r) := by
      have h1 := (mem_children_iff.mp hw).2
      have h2' := (mem_children_iff.mp hwch).2
      rw [h1] at h2'; exact Option.some.inj h2'
    subst hpeq
    rw [hchN] at hu hnext
    obtain ⟨u', hu'ch, huu⟩ := List.mem_map.mp hu
    subst huu
    have hu'w' : u' < w' := by omega
    have hu'p := (mem_children hu'ch).1
    have hu'P : u' < r + (n - 1) * L := by omega
    have hnextP : ∀ e ∈ children (TRIO.gexp M r L d0 0 (n - 1)) p', u' < e → w' ≤ e := by
      intro e he hue
      have := hnext (e + L) (List.mem_map.mpr ⟨e, he, rfl⟩) (by omega)
      omega
    have hcu := col_copy (d0 := d0) hlen hL0 hn (a := u' - r) (by omega)
    have hcw := col_copy (d0 := d0) hlen hL0 hn (a := w' - r) (by omega)
    rw [show r + L + (u' - r) = u' + L by omega, show r + (u' - r) = u' by omega] at hcu
    rw [show r + L + (w' - r) = w' + L by omega, show r + (w' - r) = w' by omega] at hcw
    rw [hcu, hcw] at hcol
    simp only [Prod.mk.injEq] at hcol
    obtain ⟨hc0, hc1, hc2⟩ := hcol
    have hcolP : col (TRIO.gexp M r L d0 0 (n - 1)) u' = col (TRIO.gexp M r L d0 0 (n - 1)) w' := by
      rw [col_eq_entries, col_eq_entries, hc1, hc2, show entry (TRIO.gexp M r L d0 0 (n - 1)) 0 u' =
        entry (TRIO.gexp M r L d0 0 (n - 1)) 0 w' by omega]
    have hP := hWP p' u' w' hu'ch hw'ch hu'w' hnextP hcolP
    have hvu := (hcv (u' - r) (by omega)).2
    have hvw := (hcv (w' - r) (by omega)).2
    rw [show r + L + (u' - r) = u' + L by omega, show r + (u' - r) = u' by omega] at hvu
    rw [show r + L + (w' - r) = w' + L by omega, show r + (w' - r) = w' by omega] at hvw
    rw [hvu, hvw]
    exact hP

/-- **The sibling comparison passes to every expansion at a step of type `t = 1`** (induction on `n`), given
step monotonicity at the pairs before the copies. -/
theorem sibColW_expand_t1 (hD : HDropV3) (hF : HFrameV3) (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hMono1 : StepMonoSib1) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hW : SibColW M ρ) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (hs : TRIO.srow M (M.length - 1) = 1) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Inv3V3 (expand M n) σ rkN → SibColW (expand M n) σ := by
  have hpW := sibColW_prefix hD C.std C.ne C.I C.pre hW
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    rw [hs] at hr
    have := par_lt M 1 _ r hr
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn σ rkN IN
    have hNstd : Std (expand M n) := Std.exp n C.std
    have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
    have hX := (sInvXJ_std hNstd hNS).1
    have hPP : ∃ ρP rkP, Inv3V3 (expand M (n - 1)) ρP rkP ∧ SibColW (expand M (n - 1)) ρP := by
      by_cases hn3 : 3 ≤ n
      · obtain ⟨ρP, rkP, IP, _⟩ := expOut1_of_step_inputs hF hQR hQN M ρ rk C hz hs (n - 1) (by omega)
        exact ⟨ρP, rkP, IP, ih (n - 1) (by omega) (by omega) ρP rkP IP⟩
      · have hn2 : n = 2 := by omega
        subst hn2
        refine ⟨drop1 M (M.length - 1) rk, rk, ?_, ?_⟩
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact C.pre (M.length - 1) (by omega) (by omega)
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact hpW (M.length - 1) (by omega) (by omega)
    obtain ⟨ρP, rkP, IP, hWP⟩ := hPP
    have hU4 : SibColU4 (expand M n) σ := by
      intro p u w hu hw huw hnext hcol hb hc hnon hA
      by_cases hwx : w < M.length - 1
      · exact sib_before_copies hD hF C hW (by omega) IN hu hw huw hnext hcol hwx
          (hMono1 M ρ rk C hz hs n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx)
      · exact sibCopy_t1_step hD hF C hz hs hn IN IP hWP hu hw huw hnext hcol (by omega)
    exact sibColW_of_U hX IN.cons IN.good
      (sibColU_of_3 hNstd hNS IN.cons IN.rank IN.good (sibColU3_of_4 hNstd hNS IN.cons IN.good hU4))

/-- `SibCopyU1` from step monotonicity at the pairs before the copies. -/
theorem sibCopyU1_of_mono (hD : HDropV3) (hF : HFrameV3) (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hMono1 : StepMonoSib1) : SibCopyU1 :=
  fun M ρ rk C hW hz hs n hn σ rkN IN p u w hu hw huw hnext hcol _ _ _ _ _ =>
    sibColW_expand_t1 hD hF hQR hQN hMono1 C hW hz hs n hn σ rkN IN p u w hu hw huw hnext hcol

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP in
/-- **`HSibColV3` from the other order residuals and step monotonicity at the pairs before the copies at the
steps of type `t = 1`.** -/
theorem hSibColV3_of_route6 (hMono1 : StepMonoSib1) : HSibColV3 :=
  hSibColV3_of_route5 hDI hF hAbsU hSeeds hQR hQN hBXU2 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    hMono1 (sibCopyU1_of_mono (hDropV3_of_inputs hDI) hF hQR hQN hMono1)

end

#print axioms gexp_take_prev
#print axioms v_stable_of_read
#print axioms copy_vals_t1
#print axioms sibCopy_t1_step
#print axioms sibColW_expand_t1
#print axioms hSibColV3_of_route6

end Ytosk.ASib
