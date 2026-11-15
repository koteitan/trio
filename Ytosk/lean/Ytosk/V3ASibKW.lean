/-
**The sibling comparison for an arbitrary invariant, with the drop lemma only as monotonicity of `v`
(agent Sib, 2026-11-16).**

`V3ASibK` states the sibling induction for an arbitrary invariant `InvK X` (`Cons`, `Good3`, `Rk` and any extra
part `X`).  Its proofs read the drop relation `DropV3` only through `v_le_of_dropV3`: `v′(i) ≤ v(i)` for the
valuation `v′` of `M.take x`.  Here the interface asks only that:

- `HDropK X`: for a standard `M` with `InvK X`, `(drop1 M x rk).v i ≤ ρ.v i` for every `i < x` (`x` the last column);
- `HPreK X`: `InvK X` passes to the proper prefixes, with the canonical drop valuations;
- `HBaseK X`: `InvK X` at `SRO[n]`;
- `HCopy2K X`: the boundary facts of the copies at a step of type `t = 2` (`T2CopyResE M`);
- `ExpOutV3S X t`: `InvK X` passes to the expansions `M[n]`, `n ≥ 2`, for each type `t` of the last column (the
  sibling comparison of the step matrix and of its proper prefixes may be used; the comparison of the roots is not
  asked);
- `StepMonoV3S X`: for `N = M[n]`, `n ≥ 2`, `v_N(i) ≤ v_M(i)` for every `i < x`, asked only where the sibling
  comparison holds.

`HDropK` and `StepMonoV3S` are the same statement for `n = 1` (`M[1] = M.take x`) and for `n ≥ 2`: **the values of
the columns before the last column do not grow from `M` to `M[n]`.**

`inv3V3_sib_of_engines`: every standard `M ≠ SRO` has `InvK X M ρ rk ∧ SibColW M ρ`.
`hSibColV3_of_engines : HSibColV3`.  `hSibColV3_of_basic`: the instance with no extra part (`XB`, the invariant is
`Cons`, `Good3`, `Rk`); the base is proved.  `hSibColV3_of_engines_V3`: the instance `X = Inv3V3`, which is
`ASib.hSibColV3_of_engines` again.  The declarations are those of `V3ASibK` with the weaker `HDropK` (the copies
were made by a script).
-/
import Ytosk.V3ASibK

namespace Ytosk.ASib.KW
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- **The part of the invariant that the sibling comparison reads**, with an arbitrary extra part `X`. -/
structure InvK (X : Mat → Valn → (Bool → Nat → Nat) → Prop) (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) :
    Prop where
  cons : Cons M ρ
  good : Good3 M ρ
  rank : Rk M rk
  ext : X M ρ rk

/-- **Dropping the last column does not increase `v`**, at every standard matrix with the invariant. -/
def HDropK (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → 2 ≤ M.length → InvK X M ρ rk →
    ∀ i, i < M.length - 1 → (drop1 M (M.length - 1) rk).v i ≤ ρ.v i

/-- The invariant passes to the proper prefixes, with the canonical drop valuations. -/
def HPreK (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → InvK X M ρ rk →
    ∀ j, 1 ≤ j → j < M.length → InvK X (M.take j) (drop1 M j rk) rk

/-- The invariant at the base `SRO[n]`. -/
def HBaseK (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop :=
  ∀ n, expand SRO n ≠ SRO → expand SRO n ≠ [] → ∃ ρ rk, InvK X (expand SRO n) ρ rk

/-- The boundary facts of the copies at a step of type `t = 2`. -/
def HCopy2K (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop :=
  ∀ M ρ rk, Std M → M ≠ SRO → InvK X M ρ rk → col M (M.length - 1) ≠ (0, 0, 0) →
    TRIO.srow M (M.length - 1) = 2 → T2CopyResE M

/-- The step context for the invariant `InvK X`. -/
structure StepCtxK (X : Mat → Valn → (Bool → Nat → Nat) → Prop) (M : Mat) (ρ : Valn)
    (rk : Bool → Nat → Nat) : Prop where
  std : Std M
  ne : M ≠ SRO
  nonempty : M ≠ []
  S : SInv M
  I : InvK X M ρ rk
  drop : 2 ≤ M.length → ∀ i, i < M.length - 1 → (drop1 M (M.length - 1) rk).v i ≤ ρ.v i
  pre : ∀ j, 1 ≤ j → j < M.length → InvK X (M.take j) (drop1 M j rk) rk

variable {X : Mat → Valn → (Bool → Nat → Nat) → Prop}

theorem prefix_inv (hD : HDropK X) (hF : HPreK X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : InvK X M ρ rk) :
    ∀ j, 1 ≤ j → j < M.length → InvK X (M.take j) (drop1 M j rk) rk := hF M ρ rk hM hS I

theorem ctx3 (hD : HDropK X) (hF : HPreK X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (hE : M ≠ []) (I : InvK X M ρ rk) : StepCtxK X M ρ rk :=
  ⟨hM, hS, hE, sInv_std hM hS, I, fun hl => hD M ρ rk hM hS hl I, prefix_inv hD hF hM hS I⟩

end

section
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF
variable {X : Mat → Valn → (Bool → Nat → Nat) → Prop}

/-- **`SibColW` passes to every proper prefix**, along the canonical drop valuations. -/
theorem sibColW_prefix (hD : HDropK X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : InvK X M ρ rk)
    (hp : ∀ j, 1 ≤ j → j < M.length → InvK X (M.take j) (drop1 M j rk) rk) (hW : SibColW M ρ) :
    ∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk) := by
  have key : ∀ m j, 1 ≤ j → j + 1 + m = M.length → SibColW (M.take j) (drop1 M j rk) := by
    intro m
    induction m with
    | zero =>
      intro j hj hjl
      have hl : 2 ≤ M.length := by omega
      have D := hD M ρ rk hM hS hl I
      have hjx : j = M.length - 1 := by omega
      have IP := hp j hj (by omega)
      have hdrop := D
      rw [← hjx] at hdrop
      exact sibColW_take_x (x := j) (by omega) hM hS I.cons I.good IP.cons IP.rank IP.good hdrop hW
    | succ m ih =>
      intro j hj hjl
      have hW1 := ih (j + 1) (by omega) (by omega)
      have I1 := hp (j + 1) (by omega) (by omega)
      have hSP := std_take hM (j + 1) (by omega)
      have hNP := ne_SRO_of_rk I1.rank
      have hlen : (M.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
      have D := hD _ _ rk hSP hNP (by omega) I1
      have hdrop := D
      rw [hlen, show j + 1 - 1 = j from by omega, drop1_take_succ] at hdrop
      have IP := hp j hj (by omega)
      have h := sibColW_take_x (M := M.take (j + 1)) (ρ := drop1 M (j + 1) rk) (ρ' := drop1 M j rk)
        (rk' := rk) (x := j) (by omega) hSP hNP I1.cons I1.good
        (by rw [take_take_succ]; exact IP.cons) (by rw [take_take_succ]; exact IP.rank)
        (by rw [take_take_succ]; exact IP.good) hdrop hW1
      rw [take_take_succ] at h
      exact h
  intro j hj hjl
  exact key (M.length - (j + 1)) j hj (by omega)

/-- **The expansion step of the sibling comparison** (`n ≥ 2`). -/
def SibStepV3 (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop :=
  ∀ M ρ rk, StepCtxK X M ρ rk → SibColW M ρ → col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, InvK X (expand M n) σ rkN → SibColW (expand M n) σ

/-- **The base case**: the sibling comparison of `SRO[n]`. -/
def SibBase (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop := ∀ n ρ rk, InvK X (expand SRO n) ρ rk → SibColW (expand SRO n) ρ

/-- **The invariant passes to the expansions** `M[n]`, `n ≥ 2`, for one type of the last column; the sibling
comparison of `M` and of its proper prefixes may be used. -/
def ExpOutV3S (X : Mat → Valn → (Bool → Nat → Nat) → Prop) (t : Nat) : Prop :=
  ∀ M ρ rk, StepCtxK X M ρ rk → SibColW M ρ →
    (∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk)) →
    col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = t → ∀ n, 2 ≤ n →
      ∃ σ rkN, InvK X (expand M n) σ rkN

/-- **The induction on `Std.exp` with the joint invariant `InvK X ∧ SibColW`.** -/
theorem inv3V3_sib_all (hD : HDropK X) (hF : HPreK X) (hBase : HBaseK X)
    (h0 : ExpOutV3S X 0) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2) (hB : SibBase X) (hStep : SibStepV3 X) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvK X M ρ rk ∧ SibColW M ρ := by
  intro M hM
  induction hM with
  | sro => intro h; exact absurd rfl h
  | @exp M n hM ih =>
    intro hNS hNE
    by_cases hMS : M = SRO
    · subst hMS
      obtain ⟨ρ, rk, I⟩ := hBase n hNS hNE
      exact ⟨ρ, rk, I, hB n ρ rk I⟩
    by_cases hME : M = []
    · subst hME; exact absurd rfl hNE
    obtain ⟨ρ, rk, I, hW⟩ := ih hMS hME
    have hp := prefix_inv hD hF hM hMS I
    have hpW := sibColW_prefix hD hM hMS I hp hW
    have hlen : 0 < M.length := List.length_pos_of_ne_nil hME
    have pref : ∀ j, j < M.length → M.take j ≠ [] →
        ∃ σ rkN, InvK X (M.take j) σ rkN ∧ SibColW (M.take j) σ := by
      intro j hj he
      have hj1 : 1 ≤ j := by
        by_contra h
        have : j = 0 := by omega
        subst j; exact he List.take_zero
      exact ⟨_, rk, hp j hj1 hj, hpW j hj1 hj⟩
    by_cases hz : col M (M.length - 1) = (0, 0, 0)
    · rw [expand_zero_last hME hz n] at hNE ⊢
      exact pref _ (by omega) hNE
    by_cases hn : 2 ≤ n
    · have C := ctx3 hD hF hM hMS hME I
      have hs : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
          TRIO.srow M (M.length - 1) = 2 := by
        unfold TRIO.srow; split_ifs <;> simp
      have hout : ∃ σ rkN, InvK X (expand M n) σ rkN := by
        rcases hs with hs | hs | hs
        · exact h0 M ρ rk C hW hpW hz hs n hn
        · exact h1 M ρ rk C hW hpW hz hs n hn
        · exact h2 M ρ rk C hW hpW hz hs n hn
      obtain ⟨σ, rkN, IN⟩ := hout
      exact ⟨σ, rkN, IN, hStep M ρ rk C hW hz n hn σ rkN IN⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · obtain ⟨j, hj, he⟩ := expand_zero_take hME
      rw [he] at hNE ⊢
      exact pref j hj hNE
    · obtain rfl : n = 1 := by omega
      rw [expand_one] at hNE ⊢
      exact pref _ (by omega) hNE

/-- **`HSibColV3` from the joint induction.** -/
theorem hSibColV3_of_joint (hD : HDropK X) (hF : HPreK X) (hBase : HBaseK X)
    (h0 : ExpOutV3S X 0) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2) (hB : SibBase X) (hStep : SibStepV3 X) :
    HSibColV3 := by
  intro N σ rk hN hS hC hR hG p u w hu hw huw hnext hcol _ _ _
  have hE : N ≠ [] := by
    rintro rfl
    have := (mem_children hu).2
    simp at this
  obtain ⟨ρ, rk', I, hW⟩ := inv3V3_sib_all hD hF hBase h0 h1 h2 hB hStep N hN hS hE
  have hA := agree_of_cons I.cons hC I.rank
  rw [← (hA w (mem_children hw).2).2, ← (hA u (mem_children hu).2).2]
  exact hW p u w hu hw huw hnext hcol

end

section
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF
variable {X : Mat → Valn → (Bool → Nat → Nat) → Prop}

/-- **Along the prefixes**: for adjacent siblings `u < w` of `N`, the pair is in the inflation case, or `v(u)` is
the same in every prefix `N.take k` with `w < k`. -/
theorem loc_or_infl_prefix {N : Mat} {σ : Valn} {rkN : Bool → Nat → Nat}
    (hN : Std N) (hS : N ≠ SRO) (I : InvK X N σ rkN)
    (hp : ∀ j, 1 ≤ j → j < N.length → InvK X (N.take j) (drop1 N j rkN) rkN)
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
theorem sib_before_copies (hD : HDropK X) (hF : HPreK X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtxK X M ρ rk) (hW : SibColW M ρ) {n : Nat} (hn : 1 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat}
    (IN : InvK X (expand M n) σ rkN)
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

/-- **The base case holds.** -/
theorem sibBase_holds : SibBase X := by
  intro n ρ rk I p u w hu hw huw hnext hcol
  have hN : Std (expand SRO n) := Std.exp n Std.sro
  have hS : expand SRO n ≠ SRO := ne_SRO_of_rk I.rank
  have hX := (sInvXJ_std hN hS).1
  have hC := I.cons
  have hG := I.good
  rw [expand_SRO_eq] at hX hC hG hu hw hnext hcol
  have key : ∀ c, c ∈ children (Mlen (1 + 3 * n)) p →
      (p = 0 ∧ 1 ≤ c ∧ c < 1 + 3 * n ∧ (c - 1) % 3 = 0) ∨ (c = p + 1 ∧ 1 ≤ p) := by
    intro c hc
    obtain ⟨hcL, hp⟩ := mem_children_iff.mp hc
    rw [Mlen_length] at hcL
    have hpc := par_lt _ 0 c p hp
    by_cases hck : (c - 1) % 3 = 0
    · rw [Mlen_par0_A hcL (by omega) hck] at hp
      cases hp
      exact Or.inl ⟨rfl, by omega, hcL, hck⟩
    · rw [Mlen_par0_BD hcL (by omega) hck] at hp
      cases hp
      right
      refine ⟨by omega, ?_⟩
      by_contra h
      have : c = 1 := by omega
      subst this
      exact hck rfl
  rcases key u hu with ⟨hp0, hu1, huL, huk⟩ | ⟨hup1, hp1⟩
  · rcases key w hw with ⟨_, hw1, hwL, hwk⟩ | ⟨_, hp1⟩
    · have hup : upg (Mlen (1 + 3 * n)) (w - 1) = some w := by
        have h := Mlen_upg_D (L := 1 + 3 * n) (i := w - 1) (by omega) (by omega) (by omega)
        rwa [show w - 1 + 1 = w by omega] at h
      have hT : topped (Mlen (1 + 3 * n)) u = true := Mlen_topped_A huL hu1 huk
      obtain ⟨hu1', hu2, hz2, j, hj, hjb, hz⟩ := upg_leaf_under_bump hX hu hw huw hnext hcol hup hT
      exact le_of_lt (v_lt_of_upg_under_bump hC hG hu1' hu2 hj hjb hz hz2 hup)
    · omega
  · rcases key w hw with ⟨h0, _⟩ | ⟨hw1, _⟩
    · omega
    · omega

end

section
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF
variable {X : Mat → Valn → (Bool → Nat → Nat) → Prop}

/-- **The copy pairs at a step of type `t = 0`.** -/
theorem sibCopy_t0 (hD : HDropK X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtxK X M ρ rk) (hW : SibColW M ρ) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (hs : TRIO.srow M (M.length - 1) = 0) {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat}
    (IN : InvK X (expand M n) σ rkN) {p u w : Nat}
    (hu : u ∈ children (expand M n) p) (hw : w ∈ children (expand M n) p) (huw : u < w)
    (hnext : ∀ e ∈ children (expand M n) p, u < e → w ≤ e)
    (hcol : col (expand M n) u = col (expand M n) w) (hxw : M.length - 1 ≤ w) : σ.v w ≤ σ.v u := by
  obtain ⟨r, L, hlen, hL, hp, he1, hexp⟩ := t0_shapeS C.S hz hs
  have hCN := IN.cons
  have hRN := IN.rank
  rw [hexp n] at hCN hRN hu hw hnext hcol
  have S := C.S
  have I := C.I
  have hn : 1 ≤ n := by omega
  have hx2 : entry M 2 (r + L) = 0 := S.r12 _ he1
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hoff := chg_off hlen I.cons I.good I1.cons I1.rank
  have hvD := t0_vals hlen hL hp hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hx2 hn2 (depLike_depX M (r + L))
    (read_not_dep hlen hL hp S.r0p S.z2 S.sibDec S.z1c S.uat S.uab) I.cons I.good I1.cons
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  have hlN : (TRIO.gexp M r L 0 0 n).length = r + n * L := lenN0 hlen hn
  have hdropr : (drop1 M (r + L) rk).v r ≤ ρ.v r := by
    have h := C.drop (by omega) r (by omega)
    rwa [show M.length - 1 = r + L from by omega] at h
  -- the values in the copies
  have hval : ∀ k q, k < n → q < L → σ.v (r + (k * L + q)) =
      if k + 1 < n then ρ.v (r + q) else (drop1 M (r + L) rk).v (r + q) := by
    intro k q hk hq
    have hkL : k * L + L ≤ n * L := by
      have := Nat.mul_le_mul_right L (show k + 1 ≤ n by omega); rw [Nat.succ_mul] at this; exact this
    rw [(hvD _ (by rw [hlN]; omega)).2 (fun h => by omega)]
    by_cases hk1 : k + 1 < n
    · rw [if_pos hk1, tau_v_mid hk1 hq]
    · rw [if_neg hk1]
      have hkn : k = n - 1 := by omega
      subst hkn
      exact tau_v_last hq
  have hwN : w < r + n * L := by have := (mem_children hw).2; rw [hlN] at this; exact this
  have hpu := (mem_children hu).1
  rcases Nat.lt_or_ge p r with hpr | hpr
  · -- `p < r`: `p` is the parent of `r` and `u`, `w` are consecutive copy roots
    by_cases hg : par M 0 r = some p
    · have hch := children_g0 hlen hL hp hn hg
      rw [hch] at hu hw hnext
      have hgl : ∀ c ∈ children M p, c ≤ r := fun c hc => children_g_le hlen hL hp hg hc
      rcases List.mem_append.mp hw with hwM | hwR
      · have := hgl w hwM; omega
      obtain ⟨k, hk, hwk⟩ := List.mem_map.mp hwR
      have hk' : k < n - 1 := List.mem_range.mp hk
      have hsucc : (k + 1) * L = k * L + L := Nat.succ_mul k L
      have hpred : r + k * L ∈ children M p ++ (List.range (n - 1)).map (fun k => r + (k + 1) * L) := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          apply List.mem_append_left
          rw [Nat.zero_mul, Nat.add_zero]
          exact mem_children_iff.mpr ⟨by omega, hg⟩
        · apply List.mem_append_right
          exact List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hk0]⟩
      have hukL : u = r + k * L := by
        have h1 : r + k * L ≤ u := by
          by_contra hlt
          have := hnext (r + k * L) hpred (by omega)
          omega
        rcases List.mem_append.mp hu with huM | huR
        · have := hgl u huM
          omega
        · obtain ⟨j, _, huj⟩ := List.mem_map.mp huR
          have hjs : (j + 1) * L = j * L + L := Nat.succ_mul j L
          have hjk : j + 1 = k := by
            have h2 : (j + 1) * L < (k + 1) * L := by omega
            have h3 : k * L ≤ (j + 1) * L := by omega
            have h4 := Nat.lt_of_mul_lt_mul_right h2
            have h5 := Nat.le_of_mul_le_mul_right h3 hL
            omega
          rw [← huj, hjk]
      have hvu : σ.v u = ρ.v r := by
        have h := hval k 0 (by omega) hL
        rw [if_pos (by omega), Nat.add_zero, Nat.add_zero] at h
        rw [hukL]; exact h
      have hvw : σ.v w = if k + 1 + 1 < n then ρ.v r else (drop1 M (r + L) rk).v r := by
        have h := hval (k + 1) 0 (by omega) hL
        rw [Nat.add_zero, Nat.add_zero] at h
        rw [← hwk]; exact h
      rw [hvu, hvw]
      split
      · exact le_refl _
      · exact hdropr
    · have hch := children_pre0 hlen hL hp hn hpr hg
      rw [hch] at hw
      have hwM := (mem_children hw).2
      have hwx : w = r + L := by omega
      rw [hwx] at hw
      have := (mem_children_iff.mp hw).2
      rw [hp] at this
      cases this
      omega
  · -- `p` is a copy column: the pair is the shift of a pair of `M`
    obtain ⟨k, q, hk, hq, hpk⟩ := copy_decomp hL hpr (show p < r + n * L by omega)
    subst hpk
    have hch := children_copy0 hlen hL hp hn hk hq
    rw [hch] at hu hw hnext
    obtain ⟨u0, hu0, huu⟩ := List.mem_map.mp hu
    obtain ⟨w0, hw0, hww⟩ := List.mem_map.mp hw
    have hu0' := List.mem_filter.mp hu0
    have hw0' := List.mem_filter.mp hw0
    have hu0L : u0 < r + L := by simpa using hu0'.2
    have hw0L : w0 < r + L := by simpa using hw0'.2
    have hu0r := (mem_children hu0'.1).1
    have hw0r := (mem_children hw0'.1).1
    have hsh : ∀ t, r ≤ t → shk r (k * L) t = r + (k * L + (t - r)) := by
      intro t ht; unfold shk; rw [if_pos ht]; omega
    have huE : u = r + (k * L + (u0 - r)) := by rw [← huu, hsh u0 (by omega)]
    have hwE : w = r + (k * L + (w0 - r)) := by rw [← hww, hsh w0 (by omega)]
    have hu0w0 : u0 < w0 := by omega
    have hcolM : col M u0 = col M w0 := by
      have h1 := col_copy0 hlen (M := M) (n := n) hk (show u0 - r < L by omega)
      have h2 := col_copy0 hlen (M := M) (n := n) hk (show w0 - r < L by omega)
      rw [← huE, show r + (u0 - r) = u0 by omega] at h1
      rw [← hwE, show r + (w0 - r) = w0 by omega] at h2
      rw [← h1, ← h2]; exact hcol
    have hnextM : ∀ e ∈ children M (r + q), u0 < e → w0 ≤ e := by
      intro e he hue
      by_cases heL : e < r + L
      · have hmem : shk r (k * L) e ∈ ((children M (r + q)).filter (fun c => decide (c < r + L))).map
            (shk r (k * L)) :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using heL⟩, rfl⟩
        have := hnext _ hmem (by rw [hsh e (by omega), huE]; omega)
        rw [hsh e (by omega), hwE] at this
        omega
      · omega
    have hvu := hval k (u0 - r) hk (by omega)
    have hvw := hval k (w0 - r) hk (by omega)
    rw [← huE, show r + (u0 - r) = u0 by omega] at hvu
    rw [← hwE, show r + (w0 - r) = w0 by omega] at hvw
    rw [hvu, hvw]
    by_cases hk1 : k + 1 < n
    · rw [if_pos hk1, if_pos hk1]
      exact hW (r + q) u0 w0 hu0'.1 hw0'.1 hu0w0 hnextM hcolM
    · rw [if_neg hk1, if_neg hk1]
      have hWp := sibColW_prefix hD C.std C.ne C.I C.pre hW (r + L) (by omega) (by omega)
      apply hWp (r + q) u0 w0
      · rw [children_take, List.mem_filter]; exact ⟨hu0'.1, by simpa using hu0L⟩
      · rw [children_take, List.mem_filter]; exact ⟨hw0'.1, by simpa using hw0L⟩
      · exact hu0w0
      · intro e he hue
        rw [children_take, List.mem_filter] at he
        exact hnextM e he.1 hue
      · rw [col_take M hu0L, col_take M hw0L]; exact hcolM

/-- **Along the prefixes**: a column `g` read by `d` keeps its `v` in every prefix `N.take k` with `d < k`. -/
theorem v_stable_of_read {N : Mat} {σ : Valn} {rkN : Bool → Nat → Nat}
    (hN : Std N) (hS : N ≠ SRO) (I : InvK X N σ rkN)
    (hp : ∀ j, 1 ≤ j → j < N.length → InvK X (N.take j) (drop1 N j rkN) rkN)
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

/-- **One step of the copies at `t = 1`**: the comparison of `P = M[n − 1]` gives that of the pairs of
`N = M[n]` with `x ≤ w`. -/
theorem sibCopy_t1_step (hD : HDropK X) (hF : HPreK X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtxK X M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0)) (hs : TRIO.srow M (M.length - 1) = 1)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat} (IN : InvK X (expand M n) σ rkN)
    {ρP : Valn} {rkP : Bool → Nat → Nat} (IP : InvK X (expand M (n - 1)) ρP rkP)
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

/-- **One step of the copies at `t = 2`**: the comparison of `P = M[n − 1]` gives that of the pairs of
`N = M[n]` with `x ≤ w` and row 2 of `w` nonzero. -/
theorem sibCopy_t2_step (hCR2 : HCopy2K X) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtxK X M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} {rkN : Bool → Nat → Nat} (IN : InvK X (expand M n) σ rkN)
    {ρP : Valn} {rkP : Bool → Nat → Nat} (IP : InvK X (expand M (n - 1)) ρP rkP)
    (hWP : SibColW (expand M (n - 1)) ρP) {p u w : Nat}
    (hu : u ∈ children (expand M n) p) (hw : w ∈ children (expand M n) p) (huw : u < w)
    (hnext : ∀ e ∈ children (expand M n) p, u < e → w ≤ e)
    (hcol : col (expand M n) u = col (expand M n) w) (he2w : entry (expand M n) 2 w ≠ 0)
    (hxw : M.length - 1 ≤ w) : σ.v w ≤ σ.v u := by
  have hM := C.std
  have hS := C.ne
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨r, hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  rw [h2] at hr
  have hrx : r < M.length - 1 := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  rw [hL] at hr
  have hexp : ∀ m, expand M m = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2]; rw [hL]; exact hr)
    rw [h2, hL] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hL0 : 0 < L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hCN := IN.cons
  have hCP := IP.cons
  have hGP := IP.good
  have hRP := IP.rank
  have hSDP : SibDec (expand M (n - 1)) := (sInvX_expand hX (n - 1)).loc.1
  have hBEP : BumpE2 (expand M (n - 1)) := (sInvX_expand hX (n - 1)).loc.2.2.1
  rw [hexp n] at hCN hu hw hnext hcol he2w
  rw [hexp (n - 1)] at hCP hGP hRP hWP hSDP hBEP
  generalize hd0 : entry M 0 (r + L) - entry M 0 r = d0 at *
  generalize hd1 : entry M 1 (r + L) - entry M 1 r = d1 at *
  have hd0e : entry M 0 (r + L) = entry M 0 r + d0 := by omega
  have hd0p : 0 < d0 := by omega
  have hd1p : 0 < d1 := by omega
  have hlN : (TRIO.gexp M r L d0 d1 n).length = r + n * L := TRIO.gexp_length hlen
  have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
  have hnL : n * L = (n - 1) * L + L := by rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
  have hn1L : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  -- the copy facts
  have hCR := hCR2 M ρ rk hM hS C.I hz h2 r L hlen hr
  rw [hd0, hd1] at hCR
  obtain ⟨hKV, hB', hV', hVV⟩ := hCR n hn σ ρP hCN hCP hGP
  have hK := t2GuardKids_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hBEP
  have hRK := t2RootKids_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hX.r0p hX.loc.1
  have hF := copy_facts_gexp hlen hL0 hA hd0e hn hd0p hd1p hgx he2r hBEP hCN hCP hGP hRP hK hKV hRK hB' hV' hVV
  -- `w` is not the copy root
  have hwN : w < r + n * L := by have := (mem_children hw).2; rw [hlN] at this; exact this
  have hwx : w ≠ r + L := by
    intro h
    apply he2w
    have h1 := e2_copy2 (d1 := d1) hlen hL0 hA hd0e hn (a := 0) (by omega)
    rw [Nat.add_zero, Nat.add_zero, entry_gexp_pre hlen (show 1 ≤ n - 1 by omega) 2 (by omega)] at h1
    rw [h, h1]; exact he2r
  -- the parent of `w − L` in `P`
  obtain ⟨w', hw'⟩ : ∃ w', w = w' + L := ⟨w - L, by omega⟩
  subst hw'
  have hw'r : r < w' := by omega
  have hw'P : w' < r + (n - 1) * L := by omega
  have hAw' : Anc0 (TRIO.gexp M r L d0 d1 (n - 1)) r w' := by
    have h := ancP_r hlen hL0 hA hd0e hn hd0p hd1p hgx (a := w' - r) (by omega)
    rwa [show r + (w' - r) = w' by omega] at h
  obtain ⟨p', hp'⟩ := par0_of_anc hAw' (by omega)
  have hp'r : r ≤ p' := by
    by_contra h
    exact copyP_not_child2 hlen hL0 hA hd0e hn (d1 := d1) (c := w') (m := p') hw'r hw'P (by omega) hp'
  have hp'w := par_lt _ 0 w' p' hp'
  have hw'ch : w' ∈ children (TRIO.gexp M r L d0 d1 (n - 1)) p' :=
    mem_children_iff.mpr ⟨by rw [hlP]; exact hw'P, hp'⟩
  have hchN := children_shift2 (d1 := d1) hlen hL0 hA hd0e hn (p := p' - r) (by omega)
  rw [show r + (p' - r) = p' by omega] at hchN
  have hwch : w' + L ∈ children (TRIO.gexp M r L d0 d1 n) (r + L + (p' - r)) := by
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
  have hnextP : ∀ e ∈ children (TRIO.gexp M r L d0 d1 (n - 1)) p', u' < e → w' ≤ e := by
    intro e he hue
    have := hnext (e + L) (List.mem_map.mpr ⟨e, he, rfl⟩) (by omega)
    omega
  -- the columns in `P`
  have hcu := col_copy2 hlen hL0 hA hd0e hn hd0p hd1p hgx (a := u' - r) (by omega)
  have hcw := col_copy2 hlen hL0 hA hd0e hn hd0p hd1p hgx (a := w' - r) (by omega)
  rw [show r + L + (u' - r) = u' + L by omega, show r + (u' - r) = u' by omega] at hcu
  rw [show r + L + (w' - r) = w' + L by omega, show r + (w' - r) = w' by omega] at hcw
  rw [hcu, hcw] at hcol
  simp only [Prod.mk.injEq] at hcol
  obtain ⟨hc0, hc1, hc2⟩ := hcol
  have hc0' : entry (TRIO.gexp M r L d0 d1 (n - 1)) 0 u' = entry (TRIO.gexp M r L d0 d1 (n - 1)) 0 w' := by
    omega
  obtain ⟨A, B, hsplit⟩ := consec_split (children_sorted _ p') hu'ch hw'ch hu'w'
    (fun e he hbet => by have := hnextP e he hbet.1; omega)
  have hle := hSDP p' A B u' w' hsplit
  rw [col_eq_entries, col_eq_entries] at hle
  unfold colLe at hle
  simp only at hle
  have hAu' : Anc0 (TRIO.gexp M r L d0 d1 (n - 1)) r u' := by
    have h := ancP_r hlen hL0 hA hd0e hn hd0p hd1p hgx (a := u' - r) (by omega)
    rwa [show r + (u' - r) = u' by omega] at h
  have hpu' := (mem_children_iff.mp hu'ch).2
  have hguard : TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r u' ↔
      TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r w' := by
    constructor
    · intro gu
      by_contra gw
      rw [if_pos gu, if_neg gw] at hc1
      omega
    · intro gw
      by_contra gu
      rw [if_neg gu, if_pos gw] at hc1
      apply gu
      have hwin := (le1_window (by rw [hlP]; exact hw'P) hAw').mp gw
      rw [le1_window (by rw [hlP]; exact hu'P) hAu']
      intro y hy1 hy2 hyr
      by_cases hyu : y = u'
      · have := hwin w' hAw' (Anc0.refl w') (by omega)
        rw [hyu]; omega
      · exact hwin y hy1 (Anc0.step hp' (anc0_par hy2 hyu hpu')) hyr
  have hc1' : entry (TRIO.gexp M r L d0 d1 (n - 1)) 1 u' = entry (TRIO.gexp M r L d0 d1 (n - 1)) 1 w' := by
    by_cases gu : TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r u'
    · rw [if_pos gu, if_pos (hguard.mp gu)] at hc1; omega
    · rw [if_neg gu, if_neg (fun h => gu (hguard.mpr h))] at hc1; omega
  have hcolP : col (TRIO.gexp M r L d0 d1 (n - 1)) u' = col (TRIO.gexp M r L d0 d1 (n - 1)) w' := by
    rw [col_eq_entries, col_eq_entries, hc0', hc1', hc2]
  -- the comparison in `P` and the copy facts
  have hP := hWP p' u' w' hu'ch hw'ch hu'w' hnextP hcolP
  obtain ⟨_, hgu', hngu'⟩ := hF u' (by omega) (by rw [hlP]; exact hu'P)
  obtain ⟨_, hgw', hngw'⟩ := hF w' (by omega) (by rw [hlP]; exact hw'P)
  by_cases gu : TRIO.le1 (TRIO.gexp M r L d0 d1 (n - 1)) r u'
  · obtain ⟨hvu, hVu, _⟩ := hgu' gu
    obtain ⟨hvw, hVw, _⟩ := hgw' (hguard.mp gu)
    rw [hvu, hvw]
    rcases (le_iff _ _).mp hP with hlt | heq
    · exact le_of_lt (shf_lt_shf (hGP.ot_v r (by rw [hlP]; omega)) hV' (le_of_lt hVV)
        (hGP.ot_v w' (by rw [hlP]; exact hw'P)) (hGP.ot_v u' (by rw [hlP]; exact hu'P)) hVw hlt)
    · rw [heq]
  · rw [(hngu' gu).1, (hngw' (fun h => gu (hguard.mpr h))).1]
    exact hP

/-- **Step monotonicity of `v`, asked only where the sibling comparison holds** at the step matrix and at its
proper prefixes. -/
def StepMonoV3S (X : Mat → Valn → (Bool → Nat → Nat) → Prop) : Prop :=
  ∀ M ρ rk, StepCtxK X M ρ rk → SibColW M ρ →
    (∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk)) →
    col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, InvK X (expand M n) σ rkN → ∀ i, i < M.length - 1 → σ.v i ≤ ρ.v i

/-- **The expansion step of the sibling comparison from the engine outputs** (induction on `n`; the comparison of
`P = M[n − 1]` is the prefix case for `n = 2` and the induction hypothesis for `n ≥ 3`). -/
theorem sibStepV3_of_engines (hD : HDropK X) (hF : HPreK X) (hCR2 : HCopy2K X) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2)
    (hMono : StepMonoV3S X) : SibStepV3 X := by
  intro M ρ rk C hW hz
  have hpW := sibColW_prefix hD C.std C.ne C.I C.pre hW
  have hl : 2 ≤ M.length := by
    obtain ⟨r, hr⟩ := parLast_of C.S.e00 C.S.r01 C.S.r12 hz
    have := par_lt M _ _ r hr
    omega
  have hs3 : TRIO.srow M (M.length - 1) = 0 ∨ TRIO.srow M (M.length - 1) = 1 ∨
      TRIO.srow M (M.length - 1) = 2 := by
    unfold TRIO.srow; split_ifs <;> simp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn σ rkN IN
    have hNstd : Std (expand M n) := Std.exp n C.std
    have hNS : expand M n ≠ SRO := ne_SRO_of_rk IN.rank
    have hX := (sInvXJ_std hNstd hNS).1
    have hPP : ∀ t, ExpOutV3S X t → TRIO.srow M (M.length - 1) = t →
        ∃ ρP rkP, InvK X (expand M (n - 1)) ρP rkP ∧ SibColW (expand M (n - 1)) ρP := by
      intro t ht hs
      by_cases hn3 : 3 ≤ n
      · obtain ⟨ρP, rkP, IP⟩ := ht M ρ rk C hW hpW hz hs (n - 1) (by omega)
        exact ⟨ρP, rkP, IP, ih (n - 1) (by omega) (by omega) ρP rkP IP⟩
      · have hn2 : n = 2 := by omega
        subst hn2
        refine ⟨drop1 M (M.length - 1) rk, rk, ?_, ?_⟩
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact C.pre (M.length - 1) (by omega) (by omega)
        · rw [show 2 - 1 = 1 from rfl, expand_one]; exact hpW (M.length - 1) (by omega) (by omega)
    have hU4 : SibColU4 (expand M n) σ := by
      intro p u w hu hw huw hnext hcol hb hc hnon hA
      by_cases hwx : w < M.length - 1
      · exact sib_before_copies hD hF C hW (by omega) IN hu hw huw hnext hcol hwx
          (hMono M ρ rk C hW hpW hz n hn σ rkN IN w hwx)
      · rcases hs3 with h0 | h1' | h2'
        · exact sibCopy_t0 hD C hW hz h0 hn IN hu hw huw hnext hcol (by omega)
        · obtain ⟨ρP, rkP, IP, hWP⟩ := hPP 1 h1 h1'
          exact sibCopy_t1_step hD hF C hz h1' hn IN IP hWP hu hw huw hnext hcol (by omega)
        · obtain ⟨ρP, rkP, IP, hWP⟩ := hPP 2 h2 h2'
          exact sibCopy_t2_step hCR2 C hz h2' hn IN IP hWP hu hw huw hnext hcol
            (e2_ne_zero_of_not_counted hcol hb hc) (by omega)
    exact sibColW_of_U hX IN.cons IN.good
      (sibColU_of_3 hNstd hNS IN.cons IN.rank IN.good (sibColU3_of_4 hNstd hNS IN.cons IN.good hU4))

/-- **`InvK X ∧ SibColW` at every standard matrix, from the engine outputs.** -/
theorem inv3V3_sib_of_engines (hD : HDropK X) (hF : HPreK X) (hBase : HBaseK X) (hCR2 : HCopy2K X)
    (h0 : ExpOutV3S X 0) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2) (hMono : StepMonoV3S X) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvK X M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_all hD hF hBase h0 h1 h2 sibBase_holds (sibStepV3_of_engines hD hF hCR2 h1 h2 hMono)

/-- **`HSibColV3` from the engine outputs.** -/
theorem hSibColV3_of_engines (hD : HDropK X) (hF : HPreK X) (hBase : HBaseK X) (hCR2 : HCopy2K X)
    (h0 : ExpOutV3S X 0) (h1 : ExpOutV3S X 1) (h2 : ExpOutV3S X 2) (hMono : StepMonoV3S X) : HSibColV3 :=
  hSibColV3_of_joint hD hF hBase h0 h1 h2 sibBase_holds (sibStepV3_of_engines hD hF hCR2 h1 h2 hMono)

end

section
open T Classical Ytosk.WfAbsW Ytosk.WfT2X WfExQ1 WfExQ2 WfT2X WfAbsW
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-! ### The instance `X = Inv3V3` -/

theorem invK_V3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3V3 M ρ rk) : InvK Inv3V3 M ρ rk :=
  ⟨I.cons, I.good, I.rank, I⟩

theorem ctx_V3 (hD : HDropV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtxK Inv3V3 M ρ rk) :
    StepCtx3 M ρ rk :=
  ⟨C.std, C.ne, C.nonempty, C.S, C.I.ext, fun hl => hD M ρ rk C.std C.ne hl C.I.ext,
    fun j hj hjl => (C.pre j hj hjl).ext⟩

theorem hDropK_V3 (hD : HDropV3) : HDropK Inv3V3 :=
  fun M ρ rk hM hS hl I => v_le_of_dropV3 (hD M ρ rk hM hS hl I.ext)

theorem hPreK_V3 (hD : HDropV3) (hF : HFrameV3) : HPreK Inv3V3 :=
  fun M ρ rk hM hS I j hj hjl => invK_V3 (Ytosk.V3Main.prefix_inv hD hF hM hS I.ext j hj hjl)

theorem hBaseK_V3 : HBaseK Inv3V3 := by
  intro n _ _
  obtain ⟨ρ, rk, I, _⟩ := hBaseR n
  exact ⟨ρ, rk, invK_V3 (WfExQ1.Inv3V2.toV3 I)⟩

theorem hCopy2K_V3 : HCopy2K Inv3V3 :=
  fun M ρ rk hM hS I hz h2 => t2CopyResV3 hM hS (coreW (sInv_std hM hS) I.ext) hz h2

theorem expOutK_V3 (hD : HDropV3) {t : Nat} (h : Ytosk.ASib.ExpOutV3S t) : ExpOutV3S Inv3V3 t := by
  intro M ρ rk C hW hpW hz hs n hn
  obtain ⟨σ, rkN, IN, _⟩ := h M ρ rk (ctx_V3 hD C) hW hpW hz hs n hn
  exact ⟨σ, rkN, invK_V3 IN⟩

theorem stepMonoK_V3 (hD : HDropV3) (h : Ytosk.ASib.StepMonoV3S) : StepMonoV3S Inv3V3 :=
  fun M ρ rk C hW hpW hz n hn σ rkN IN i hi => h M ρ rk (ctx_V3 hD C) hW hpW hz n hn σ rkN IN.ext i hi

/-- `ASib.hSibColV3_of_engines` as the instance `X = Inv3V3` of `K.hSibColV3_of_engines`. -/
theorem hSibColV3_of_engines_V3 (hD : HDropV3) (hF : HFrameV3)
    (h0 : Ytosk.ASib.ExpOutV3S 0) (h1 : Ytosk.ASib.ExpOutV3S 1) (h2 : Ytosk.ASib.ExpOutV3S 2)
    (hMono : Ytosk.ASib.StepMonoV3S) : HSibColV3 :=
  hSibColV3_of_engines (hDropK_V3 hD) (hPreK_V3 hD hF) hBaseK_V3 hCopy2K_V3
    (expOutK_V3 hD h0) (expOutK_V3 hD h1) (expOutK_V3 hD h2) (stepMonoK_V3 hD hMono)

end

section
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-! ### The instance with no extra part -/

/-- The empty extra part of the invariant. -/
def XB : Mat → Valn → (Bool → Nat → Nat) → Prop := fun _ _ _ => True

/-- **The basic invariant**: `Cons`, `Good3`, `Rk`. -/
abbrev InvB (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop := InvK XB M ρ rk

theorem invB_of {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hG : Good3 M ρ) (hR : Rk M rk) :
    InvB M ρ rk := ⟨hC, hG, hR, trivial⟩

/-- **The base `SRO[n]` has the basic invariant.** -/
theorem hBaseK_basic : HBaseK XB := by
  intro n _ _
  obtain ⟨ρ, rk, I, _⟩ := hBaseR n
  exact ⟨ρ, rk, invB_of I.cons I.good I.rank⟩

/-- **`Cons ∧ Good3 ∧ Rk ∧ SibColW` at every standard matrix**, from statements about `Cons`, `Good3`, `Rk`. -/
theorem invB_sib_of_basic (hD : HDropK XB) (hF : HPreK XB) (hCR2 : HCopy2K XB)
    (h0 : ExpOutV3S XB 0) (h1 : ExpOutV3S XB 1) (h2 : ExpOutV3S XB 2) (hMono : StepMonoV3S XB) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, InvB M ρ rk ∧ SibColW M ρ :=
  inv3V3_sib_of_engines hD hF hBaseK_basic hCR2 h0 h1 h2 hMono

/-- **`HSibColV3`** from statements about `Cons`, `Good3`, `Rk`. -/
theorem hSibColV3_of_basic (hD : HDropK XB) (hF : HPreK XB) (hCR2 : HCopy2K XB)
    (h0 : ExpOutV3S XB 0) (h1 : ExpOutV3S XB 1) (h2 : ExpOutV3S XB 2) (hMono : StepMonoV3S XB) :
    HSibColV3 :=
  hSibColV3_of_engines hD hF hBaseK_basic hCR2 h0 h1 h2 hMono

end

#print axioms sibColW_prefix
#print axioms sib_before_copies
#print axioms sibBase_holds
#print axioms sibCopy_t0
#print axioms sibCopy_t1_step
#print axioms sibCopy_t2_step
#print axioms sibStepV3_of_engines
#print axioms inv3V3_sib_of_engines
#print axioms hSibColV3_of_engines
#print axioms hSibColV3_of_engines_V3
#print axioms hBaseK_basic
#print axioms hSibColV3_of_basic

end Ytosk.ASib.KW
