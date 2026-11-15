/-
**The expansion step of the sibling comparison: the pairs before the copies (agent Sib, 2026-11-15).**

`N = M[n]`, `x` the last column of `M`.  For an adjacent same-column pair `u < w` of `N` with `w < x`:

- the pair is a pair of `M` (`N` and `M` have the same columns before `x`), so `v_M(w) ≤ v_M(u)` (`SibColW M`);
- `v_N(u) = v_M(u)`, or the pair is in the inflation case of `N`: along the prefixes of `N` down to
  `N.take x = M.take x` and from `M` to `M.take x`, a changed `v(u)` forces `upg (w − 1) = w` and `u` topped
  (`loc_or_infl_drop`, `loc_or_infl_prefix`; from `chg_struct` and `chg_off`);
- so only `v_N(w) ≤ v_M(w)` is needed (`StepMonoSibV3`; it follows from `StepMonoV3`, the same for every `i < x`).

`sibStepV3_of : StepMonoV3 → SibCopyV3 → SibStepV3` (with `HDropV3`, `HFrameV3`); `SibCopyV3` is the statement
for the pairs with `x ≤ w`.  `sibStepV3_of_U4` asks it only outside the proved cases (`SibCopyU4`).
-/
import Ytosk.V3ASibCarry

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- The children of `u` lie before the next sibling `w`. -/
theorem child_lt_next_sib {N : Mat} {p u w c : Nat} (hu : u ∈ children N p) (hw : w ∈ children N p)
    (huw : u < w) (hc : c ∈ children N u) : c < w := by
  by_contra hge
  have hAw : Anc0 N u w := anc_between (anc0_of_child hc) w (by omega) (by omega)
  have := (anc0_par hAw (by omega) (mem_children_iff.mp hw).2).le
  have := (mem_children hu).1
  omega

/-- `topped u` is the same in every prefix that contains the next sibling `w` of `u`. -/
theorem topped_take_of_sib {N : Mat} {p u w k : Nat} (hu : u ∈ children N p) (hw : w ∈ children N p)
    (huw : u < w) (hwk : w ≤ k) : topped (N.take k) u = topped N u := by
  have hfil : (children N u).filter (fun c => decide (c < k)) = children N u := by
    rw [List.filter_eq_self]
    intro c hc
    have := child_lt_next_sib hu hw huw hc
    simp only [decide_eq_true_eq]; omega
  unfold topped
  rw [children_take, hfil]
  cases hl : (children N u).getLast? with
  | none => rfl
  | some c =>
    have hcm := List.mem_of_getLast? hl
    have hcw := child_lt_next_sib hu hw huw hcm
    simp only [col_take N (show c < k by omega), bump_take N (show u < k by omega)]

/-- **One drop**: for adjacent siblings `u < w < x`, `v(u)` is unchanged in `M.take x`, or `w − 1` upgrades to
`w` and `u` is topped. -/
theorem loc_or_infl_drop {M : Mat} {ρ ρ' : Valn} {rk' : Bool → Nat → Nat} {x : Nat}
    (hx : x + 1 = M.length) (hM : Std M) (hS : M ≠ SRO) (hC : Cons M ρ) (hG : Good3 M ρ)
    (hC' : Cons (M.take x) ρ') (hR' : Rk (M.take x) rk')
    {p u w : Nat} (hu : u ∈ children M p) (hw : w ∈ children M p) (huw : u < w)
    (hnext : ∀ e ∈ children M p, u < e → w ≤ e) (hwx : w < x) :
    ρ'.v u = ρ.v u ∨ (upg M (w - 1) = some w ∧ topped (M.take x) u = true) := by
  have S := sInv_std hM hS
  have hux : u < x := by omega
  by_cases hch : ChgX M x false u
  · right
    obtain ⟨hTop, hICC⟩ := chg_struct hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hch
    have hT := (hTop rfl hux).1
    have hpu := (mem_children hu).1
    have hnA : ¬ Anc0 M u (x - 1) := by
      intro hA
      have hAw : Anc0 M u w := anc_between hA w (by omega) (by omega)
      have := (anc0_par hAw (by omega) (mem_children_iff.mp hw).2).le
      omega
    obtain ⟨c', ⟨huc', hdesc, hnd⟩, hc'x, hupc, _⟩ := hICC u hux (Anc0.refl u) hnA
    have hc'w : c' = w := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hnd (anc0_between_sibs hu hw hnext (by omega) hlt)
      · have hAw := hdesc w (by omega) hgt
        have := (anc0_par hAw (by omega) (mem_children_iff.mp hw).2).le
        omega
    subst hc'w
    exact ⟨hupc, hT⟩
  · left
    exact ((chg_off hx hC hG hC' hR') u hux).2 hch

/-- **Along the prefixes**: for adjacent siblings `u < w` of `N`, the pair is in the inflation case, or `v(u)` is
the same in every prefix `N.take k` with `w < k`. -/
theorem loc_or_infl_prefix {N : Mat} {σ : Valn} {rkN : Bool → Nat → Nat}
    (hN : Std N) (hS : N ≠ SRO) (I : Inv3V3 N σ rkN)
    (hp : ∀ j, 1 ≤ j → j < N.length → Inv3V3 (N.take j) (drop1 N j rkN) rkN)
    {p u w : Nat} (hu : u ∈ children N p) (hw : w ∈ children N p) (huw : u < w)
    (hnext : ∀ e ∈ children N p, u < e → w ≤ e) :
    (upg N (w - 1) = some w ∧ topped N u = true) ∨
      ∀ k, w < k → k < N.length → (drop1 N k rkN).v u = σ.v u := by
  by_cases hinf : upg N (w - 1) = some w ∧ topped N u = true
  · exact Or.inl hinf
  right
  have key : ∀ m k, w < k → k + 1 + m = N.length → (drop1 N k rkN).v u = σ.v u := by
    intro m
    induction m with
    | zero =>
      intro k hwk hkl
      have IP := hp k (by omega) (by omega)
      rcases loc_or_infl_drop (x := k) (by omega) hN hS I.cons I.good IP.cons IP.rank hu hw huw hnext hwk
        with h | ⟨h1, h2⟩
      · exact h
      · rw [topped_take_of_sib hu hw huw (by omega)] at h2
        exact absurd ⟨h1, h2⟩ hinf
    | succ m ih =>
      intro k hwk hkl
      have h1 := ih (k + 1) (by omega) (by omega)
      have I1 := hp (k + 1) (by omega) (by omega)
      have IP := hp k (by omega) (by omega)
      have hSP := std_take hN (k + 1) (by omega)
      have hNP := ne_SRO_of_rk I1.rank
      have huT : u ∈ children (N.take (k + 1)) p := by
        rw [children_take, List.mem_filter]; exact ⟨hu, by simp only [decide_eq_true_eq]; omega⟩
      have hwT : w ∈ children (N.take (k + 1)) p := by
        rw [children_take, List.mem_filter]; exact ⟨hw, by simp only [decide_eq_true_eq]; omega⟩
      have hnextT : ∀ e ∈ children (N.take (k + 1)) p, u < e → w ≤ e := by
        intro e he hue
        rw [children_take, List.mem_filter] at he
        exact hnext e he.1 hue
      have hlenT : (N.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      rcases loc_or_infl_drop (M := N.take (k + 1)) (ρ := drop1 N (k + 1) rkN) (ρ' := drop1 N k rkN)
        (rk' := rkN) (x := k) (by omega) hSP hNP I1.cons I1.good
        (by rw [take_take_succ]; exact IP.cons) (by rw [take_take_succ]; exact IP.rank)
        huT hwT huw hnextT hwk with h | ⟨h2, h3⟩
      · rw [h, h1]
      · rw [upg_take N (by omega)] at h2
        rw [take_take_succ, topped_take_of_sib hu hw huw (by omega)] at h3
        exact absurd ⟨h2, h3⟩ hinf
  intro k hwk hkl
  exact key (N.length - (k + 1)) k hwk (by omega)

/-- **The pairs before the copies.** `N = M[n]` (`n ≥ 1`), `u < w < x` adjacent same-column siblings of `N`:
`v_N(w) ≤ v_N(u)` from `SibColW M` and `v_N(w) ≤ v_M(w)`. -/
theorem sib_before_copies (hD : HDropV3) (hF : HFrameV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hW : SibColW M ρ) {n : Nat} (hn : 1 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat}
    (IN : Inv3V3 (expand M n) σ rkN)
    {p u w : Nat} (hu : u ∈ children (expand M n) p) (hw : w ∈ children (expand M n) p) (huw : u < w)
    (hnext : ∀ e ∈ children (expand M n) p, u < e → w ≤ e)
    (hcol : col (expand M n) u = col (expand M n) w) (hwx : w < M.length - 1)
    (hmono : σ.v w ≤ ρ.v w) : σ.v w ≤ σ.v u := by
  have hM2 : 2 ≤ M.length := by omega
  have hx : M.length - 1 + 1 = M.length := by omega
  have hNstd : Std (expand M n) := Std.exp n C.std
  have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
  have htake : (expand M n).take (M.length - 1) = M.take (M.length - 1) := expand_take_prefix M hM2 hn
  have hux : u < M.length - 1 := by omega
  have mem_M : ∀ e, e < M.length - 1 → (e ∈ children (expand M n) p ↔ e ∈ children M p) := by
    intro e he
    have h1 : e ∈ children ((expand M n).take (M.length - 1)) p ↔ e ∈ children (expand M n) p := by
      rw [children_take, List.mem_filter]; simp [he]
    have h2 : e ∈ children (M.take (M.length - 1)) p ↔ e ∈ children M p := by
      rw [children_take, List.mem_filter]; simp [he]
    rw [← h1, htake, h2]
  have huM := (mem_M u hux).mp hu
  have hwM := (mem_M w hwx).mp hw
  have hnextM : ∀ e ∈ children M p, u < e → w ≤ e := by
    intro e he hue
    by_cases hex : e < M.length - 1
    · exact hnext e ((mem_M e hex).mpr he) hue
    · omega
  have col_M : ∀ e, e < M.length - 1 → col (expand M n) e = col M e := by
    intro e he
    rw [← col_take (expand M n) he, htake, col_take M he]
  have hcolM : col M u = col M w := by rw [← col_M u hux, ← col_M w hwx]; exact hcol
  have h1 : ρ.v w ≤ ρ.v u := hW p u w huM hwM huw hnextM hcolM
  have h2 : σ.v w ≤ ρ.v w := hmono
  have hinfl : upg (expand M n) (w - 1) = some w → topped (expand M n) u = true → σ.v w ≤ σ.v u := by
    intro hup hT
    have hX := (sInvXJ_std hNstd hNS).1
    obtain ⟨hu1, hu2, hz2, j, hj, hjb, hz⟩ := upg_leaf_under_bump hX hu hw huw hnext hcol hup hT
    exact le_of_lt (v_lt_of_upg_under_bump IN.cons IN.good hu1 hu2 hj hjb hz hz2 hup)
  have IM := C.pre (M.length - 1) (by omega) (by omega)
  have hlenT : (M.take (M.length - 1)).length = M.length - 1 := by rw [List.length_take]; omega
  by_cases hlen : M.length - 1 < (expand M n).length
  · have hpN := prefix_inv hD hF hNstd hNS IN
    rcases loc_or_infl_prefix hNstd hNS IN hpN hu hw huw hnext with ⟨hup, hT⟩ | hloc
    · exact hinfl hup hT
    have h3 := hloc (M.length - 1) hwx hlen
    rcases loc_or_infl_drop (x := M.length - 1) hx C.std C.ne C.I.cons C.I.good IM.cons IM.rank
      huM hwM huw hnextM hwx with h4 | ⟨hup, hT⟩
    · have IN' := hpN (M.length - 1) (by omega) hlen
      have hc := IN'.cons
      have hr := IN'.rank
      rw [htake] at hc hr
      have hA := agree_of_cons hc IM.cons hr
      have h5 := (hA u (by rw [hlenT]; exact hux)).2
      rw [← h3, h5, h4]
      exact le_trans h2 h1
    · apply hinfl
      · rw [← upg_take (expand M n) (show w - 1 + 1 < M.length - 1 by omega), htake,
          upg_take M (show w - 1 + 1 < M.length - 1 by omega)]
        exact hup
      · rw [← topped_take_of_sib hu hw huw (show w ≤ M.length - 1 by omega), htake]
        exact hT
  · -- `N` is the prefix `M.take x`
    have hNeq : expand M n = M.take (M.length - 1) := by
      rw [← htake, List.take_of_length_le (by omega)]
    have hWp := sibColW_prefix hD C.std C.ne C.I C.pre hW (M.length - 1) (by omega) (by omega)
    have hc := IN.cons
    rw [hNeq] at hc hu hw hnext hcol
    have hA := agree_of_cons IM.cons hc IM.rank
    rw [← (hA w (by rw [hlenT]; exact hwx)).2, ← (hA u (by rw [hlenT]; exact hux)).2]
    exact hWp p u w hu hw huw hnext hcol

/-- **Step monotonicity of `v`**: the values before `x` do not increase from `M` to `M[n]`. -/
def StepMonoV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i

/-- **The sibling comparison for the pairs that reach the copies** (`x ≤ w`). -/
def SibCopyV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ → col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → M.length - 1 ≤ w → σ.v w ≤ σ.v u

/-- **The expansion step from step monotonicity and the copy pairs.** -/
theorem sibStepV3_of (hD : HDropV3) (hF : HFrameV3) (hMono : StepMonoV3) (hCopy : SibCopyV3) :
    SibStepV3 := by
  intro M ρ rk C hW hz n hn σ rkN IN p u w hu hw huw hnext hcol
  by_cases hwx : w < M.length - 1
  · exact sib_before_copies hD hF C hW (by omega) IN hu hw huw hnext hcol hwx
      (hMono M ρ rk C hz n hn σ rkN IN w hwx)
  · exact hCopy M ρ rk C hW hz n hn σ rkN IN p u w hu hw huw hnext hcol (by omega)

/-- **`HSibColV3` from the joint induction, step monotonicity and the copy pairs.** -/
theorem hSibColV3_of_mono_copy (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hB : SibBase)
    (hMono : StepMonoV3) (hCopy : SibCopyV3) : HSibColV3 :=
  hSibColV3_of_joint hD hF h0 h1 h2 hB (sibStepV3_of hD hF hMono hCopy)

/-- **The copy pairs outside the proved cases** (`x ≤ w`): the hypotheses of `SibColU4` (column not the bump
column of `p`, not both counted, a nonleaf bump child of `w`, not the inflation case). -/
def SibCopyU4 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ → col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      M.length - 1 ≤ w → σ.v w ≤ σ.v u

/-- **Step monotonicity at the later member of a pair before the copies** (the hypotheses of `SibColU4` in
`M[n]`, `w < x`): `v_N(w) ≤ v_M(w)`.  This is all that the pairs before the copies need from `StepMonoV3`. -/
def StepMonoSibV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → ∀ p u w, u ∈ children (expand M n) p →
      w ∈ children (expand M n) p → u < w → (∀ e ∈ children (expand M n) p, u < e → w ≤ e) →
      col (expand M n) u = col (expand M n) w → col (expand M n) u ≠ bump (expand M n) p →
      ¬ (Counted (expand M n) p u ∧ Counted (expand M n) p w) →
      (∃ j ∈ children (expand M n) w, col (expand M n) j = bump (expand M n) w ∧
        children (expand M n) j ≠ []) →
      ¬ (upg (expand M n) (w - 1) = some w ∧ topped (expand M n) u = true) →
      w < M.length - 1 → σ.v w ≤ ρ.v w

theorem stepMonoSibV3_of (h : StepMonoV3) : StepMonoSibV3 :=
  fun M ρ rk C hz n hn σ rkN IN _ _ w _ _ _ _ _ _ _ _ _ hwx => h M ρ rk C hz n hn σ rkN IN w hwx

/-- **The expansion step from step monotonicity at the pairs and the copy pairs outside the proved cases.** -/
theorem sibStepV3_of_U4 (hD : HDropV3) (hF : HFrameV3) (hMono : StepMonoSibV3) (hCopy : SibCopyU4) :
    SibStepV3 := by
  intro M ρ rk C hW hz n hn σ rkN IN
  have hNstd : Std (expand M n) := Std.exp n C.std
  have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
  have hX := (sInvXJ_std hNstd hNS).1
  have hU4 : SibColU4 (expand M n) σ := by
    intro p u w hu hw huw hnext hcol hb hc hnon hA
    by_cases hwx : w < M.length - 1
    · exact sib_before_copies hD hF C hW (by omega) IN hu hw huw hnext hcol hwx
        (hMono M ρ rk C hz n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA hwx)
    · exact hCopy M ρ rk C hW hz n hn σ rkN IN p u w hu hw huw hnext hcol hb hc hnon hA (by omega)
  exact sibColW_of_U hX IN.cons IN.good
    (sibColU_of_3 hNstd hNS IN.cons IN.rank IN.good (sibColU3_of_4 hNstd hNS IN.cons IN.good hU4))

/-- **`HSibColV3` from the joint induction, step monotonicity and the copy pairs outside the proved cases.** -/
theorem hSibColV3_of_mono_copyU4 (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hB : SibBase)
    (hMono : StepMonoSibV3) (hCopy : SibCopyU4) : HSibColV3 :=
  hSibColV3_of_joint hD hF h0 h1 h2 hB (sibStepV3_of_U4 hD hF hMono hCopy)

#print axioms sibStepV3_of_U4
#print axioms hSibColV3_of_mono_copyU4
#print axioms loc_or_infl_prefix
#print axioms sib_before_copies
#print axioms sibStepV3_of
#print axioms hSibColV3_of_mono_copy

end Ytosk.ASib
