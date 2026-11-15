/-
**The sibling comparison `HSibColV3`: the inflation case (agent Sib, 2026-11-15).**

`SibColU3` asks `v(w) ≤ v(u)` for adjacent same-column siblings `u < w`, not both counted, where `w` has a
bump child with a child.  When `w − 1` upgrades to `w` and `u` is topped, no comparison of the two subtrees is
needed: `z = w − 1` is a leaf child of the last (bump) child `j` of `u` (`BumpLeaf`), `v(z) = v(w)`
(`v_upg_eq`), and `v(z) < o(z) ≤ Σ o(children j) ≤ ω^(…) ≤ E(u) ≤ ω^(E(u)) ≤ v(u)`.

- `v_lt_of_upg_under_bump`: the inflation chain.
- `upg_leaf_under_bump`: the structure (`w − 1` is a child of the last child of `u`, a bump child).
- `SibColU4`, `HSibColV4`: `SibColU3` outside the inflation case, i.e. with the extra hypothesis
  `¬ (upg N (w − 1) = some w ∧ topped N u = true)`.
- `hSibColV3_of_4 : HSibColV4 → HSibColV3`.
-/
import Ytosk.V3SibColLeaf

namespace Ytosk.ASib
open T Classical
open Ytosk.V3Main.SeedPF

/-- **Inflation.** If `z` upgrades to `w`, and `z` is a child of a bump child `j` of `u` (rows 1 and 2 of `u`
nonzero), then `v(w) < v(u)`. -/
theorem v_lt_of_upg_under_bump {N : Mat} {τ : Valn} (hC : Cons N τ) (hG : Good3 N τ)
    {u w z j : Nat} (hu1 : entry N 1 u ≠ 0) (hu2 : entry N 2 u ≠ 0)
    (hj : j ∈ children N u) (hjb : col N j = bump N u) (hz : z ∈ children N j)
    (hz2 : entry N 2 z = 0) (hup : upg N z = some w) : τ.v w < τ.v u := by
  have hzN : z < N.length := (mem_children hz).2
  have huN : u < N.length := by
    have h1 := (mem_children hj).1
    have h2 := (mem_children hj).2
    omega
  obtain ⟨m, hm1, _, _, _⟩ := upg_spec hup
  have hmN : m < N.length := by have := par_lt N 1 z m hm1; omega
  have hz1 : entry N 1 z ≠ 0 := by
    intro h0
    unfold upg at hup
    rw [if_pos (Or.inl h0)] at hup
    cases hup
  have hvz : τ.v z = τ.v w := v_upg_eq hC hzN hz1 hz2 hup
    (by rw [hm1]; exact hG.ot_v m hmN)
    (fun _ _ _ k' hk' => hG.ot_o k' (mem_children hk').2)
  have hoz : τ.v z < τ.o z := by
    rw [o_spArg hC hG hzN]
    exact lt_of_lt_of_le (lt_Om_self _) (om_le_psi _ _ _)
  have hOTj : ∀ t ∈ (children N j).map τ.o, isOT t = true := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o d (mem_children hd).2
  have hGle : τ.o z ≤ sumN ((children N j).map τ.o) :=
    T2SrcLeaf.mem_le_sumN hOTj (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have hGot : isOT (sumN ((children N j).map τ.o)) = true := isOT_sumN _ hOTj
  have hbt : bumpTerm N τ u j = omega (sumN ((children N j).map τ.o)) := by
    unfold bumpTerm; rw [if_pos hjb]
  have hOTu : ∀ t ∈ one :: (children N u).map (bumpTerm N τ u), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm hG u d
  have hEle : bumpTerm N τ u j ≤ sumN (one :: (children N u).map (bumpTerm N τ u)) :=
    T2SrcLeaf.mem_le_sumN hOTu (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
  have hEot : isOT (sumN (one :: (children N u).map (bumpTerm N τ u))) = true := isOT_sumN _ hOTu
  have hVot : isOT (vOpt τ (par N 1 u)) = true := by
    cases hp : par N 1 u with
    | none => rfl
    | some m' => exact hG.ot_v m' (by have := par_lt N 1 u m' hp; omega)
  have hvu : τ.v u = add (vOpt τ (par N 1 u))
      (omega (sumN (one :: (children N u).map (bumpTerm N τ u)))) := by
    rw [(hC u huN).2]
    unfold vRhs
    rw [if_neg hu1, if_neg hu2]
    exact sf_ot (isOT_add hVot (isOT_omega hEot))
  rw [← hvz, hvu]
  apply lt_of_lt_of_le hoz
  apply le_trans hGle
  apply le_trans (T2SrcLeaf.self_le_omega hGot)
  rw [← hbt]
  apply le_trans hEle
  apply le_trans (T2SrcLeaf.self_le_omega hEot)
  exact le_add_left_self (isOT_omega hEot) _

/-- **The structure of the inflation case.** `u < w` are adjacent children of `p` with the same column, `w − 1`
upgrades to `w`, and `u` is topped.  Then `w − 1` is a row-2-zero child of the last child `j` of `u`, and `j` is a
bump child of `u`. -/
theorem upg_leaf_under_bump {N : Mat} (hX : SInvX N) {p u w : Nat}
    (hu : u ∈ children N p) (hw : w ∈ children N p) (huw : u < w)
    (hnext : ∀ e ∈ children N p, u < e → w ≤ e) (hcol : col N u = col N w)
    (hup : upg N (w - 1) = some w) (hTu : topped N u = true) :
    entry N 1 u ≠ 0 ∧ entry N 2 u ≠ 0 ∧ entry N 2 (w - 1) = 0 ∧
      ∃ j, j ∈ children N u ∧ col N j = bump N u ∧ (w - 1) ∈ children N j := by
  have hwN := (mem_children hw).2
  have hpu := (mem_children hu).1
  have hzN : w - 1 < N.length := by omega
  obtain ⟨m, hm1, hm2, hcw, _⟩ := upg_spec hup
  have hz1 : entry N 1 (w - 1) ≠ 0 := by
    intro h0
    unfold upg at hup
    rw [if_pos (Or.inl h0)] at hup
    cases hup
  have hz2 : entry N 2 (w - 1) = 0 := by
    have hb := hX.z2 (w - 1)
    by_contra hn
    have h1 : entry N 2 (w - 1) = 1 := by omega
    unfold upg at hup
    rw [if_pos (Or.inr (Or.inl h1))] at hup
    cases hup
  have hw1 : entry N 1 w = entry N 1 (w - 1) := e1_of_col hcw
  have hw2 : entry N 2 w = entry N 2 m + 1 := e2_of_col hcw
  have hu1 : entry N 1 u = entry N 1 w := congrArg (fun c : Nat × Nat × Nat => c.2.1) hcol
  have hu2 : entry N 2 u = entry N 2 w := congrArg (fun c : Nat × Nat × Nat => c.2.2) hcol
  refine ⟨by omega, by omega, hz2, ?_⟩
  -- `w − 1` lies strictly between `u` and `w`
  have hzu : w - 1 ≠ u := by
    intro h
    rw [h] at hz2
    omega
  -- `w − 1` is a descendant of `u`
  have hApz : Anc0 N p (w - 1) := anc_between (anc0_of_child hw) (w - 1) (by omega) (by omega)
  obtain ⟨c, hc, hcz⟩ := child_toward hApz (by omega) hzN
  have hcu : c = u := by
    have hcz' := hcz.le
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hAcu : Anc0 N c u := anc_between hcz u (by omega) (by omega)
      have := (anc0_par hAcu hne (mem_children_iff.mp hu).2).le
      have := (mem_children hc).1
      omega
    · have := hnext c hc hgt
      omega
  subst hcu
  -- the last child of `u` is a bump child
  obtain ⟨c0, hc0, hc0z⟩ := child_toward hcz (Ne.symm hzu) hzN
  have hne : children N c ≠ [] := List.ne_nil_of_mem hc0
  obtain ⟨j, hl⟩ : ∃ j, (children N c).getLast? = some j := by
    cases hg : (children N c).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hg) hne
    | some j => exact ⟨j, rfl⟩
  have hjb : col N j = bump N c := by
    unfold topped at hTu
    rw [hl] at hTu
    simpa using hTu
  have hjc : j ∈ children N c := List.mem_of_getLast? hl
  have hj2 : entry N 2 j = 1 := e2_of_col hjb
  have hj1 : entry N 1 j = entry N 1 c := e1_of_col hjb
  -- `j < w`
  have hjw : j < w := by
    by_contra hge
    have hAcw : Anc0 N c w := anc_between (anc0_of_child hjc) w (by omega) (by omega)
    have := (anc0_par hAcw (by omega) (mem_children_iff.mp hw).2).le
    omega
  have hAjz : Anc0 N j (w - 1) := anc0_last_child hl hcz (by omega) hzN
  have hjz : j ≠ w - 1 := by
    intro h
    rw [h] at hj2
    omega
  obtain ⟨k, hk, hkz⟩ := child_toward hAjz hjz hzN
  -- row 1 of `k` is at least that of `u`
  obtain ⟨hAmz, _, _, hpath⟩ := par1_facts hm1
  have hmw : m < w := par_lt N 1 w m hm2
  have hAmp : Anc0 N m p :=
    anc0_par (anc0_of_par N 1 m w hm2) (by omega) (mem_children_iff.mp hw).2
  have hmp := hAmp.le
  have hjk := (mem_children hk).1
  have hcj := (mem_children hjc).1
  have hk1 : entry N 1 c ≤ entry N 1 k := by
    by_cases hkz' : k = w - 1
    · rw [hkz']; omega
    · have := hpath k (anc_between hAmz k (by omega) hkz.le) hkz (by omega) hkz'
      omega
  obtain ⟨_, hleaf, _, _⟩ := hX.loc.2.2.2 c j k hjc hjb hk hk1
  have hzk : w - 1 = k := anc0_leaf hleaf hkz
  exact ⟨j, hjc, hjb, hzk ▸ hk⟩

/-- **`SibColU3` outside the inflation case**: `w − 1` does not upgrade to `w`, or `u` is not topped. -/
def SibColU4 (N : Mat) (τ : Valn) : Prop :=
  ∀ p u w, u ∈ children N p → w ∈ children N p → u < w → (∀ e ∈ children N p, u < e → w ≤ e) →
    col N u = col N w → col N u ≠ bump N p → ¬ (Counted N p u ∧ Counted N p w) →
    (∃ j ∈ children N w, col N j = bump N w ∧ children N j ≠ []) →
    ¬ (upg N (w - 1) = some w ∧ topped N u = true) → τ.v w ≤ τ.v u

def HSibColV4 : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → Cons N σ → Rk N rk → Good3 N σ → SibColU4 N σ

theorem sibColU3_of_4 {N : Mat} {τ : Valn} (hN : Std N) (hS : N ≠ SRO)
    (hC : Cons N τ) (hG : Good3 N τ) (h : SibColU4 N τ) : SibColU3 N τ := by
  intro p u w hu hw huw hnext hcol hnotb hnotcnt hnon
  by_cases hA : upg N (w - 1) = some w ∧ topped N u = true
  · have hX := (sInvXJ_std hN hS).1
    obtain ⟨hu1, hu2, hz2, j, hj, hjb, hz⟩ := upg_leaf_under_bump hX hu hw huw hnext hcol hA.1 hA.2
    exact le_of_lt (v_lt_of_upg_under_bump hC hG hu1 hu2 hj hjb hz hz2 hA.1)
  · exact h p u w hu hw huw hnext hcol hnotb hnotcnt hnon hA

/-- **`HSibColV3` from its part outside the inflation case.** -/
theorem hSibColV3_of_4 (h : HSibColV4) : HSibColV3 := by
  intro N σ rk hN hS hC hR hG
  exact sibColU3_of_4 hN hS hC hG (h N σ rk hN hS hC hR hG)

#print axioms v_lt_of_upg_under_bump
#print axioms upg_leaf_under_bump
#print axioms hSibColV3_of_4

end Ytosk.ASib
