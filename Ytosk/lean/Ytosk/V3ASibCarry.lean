/-
**The sibling comparison as a carried property of the induction (agent Sib, 2026-11-15).**

`SibColW M ρ` (adjacent same-column siblings `u < w` have `v(w) ≤ v(u)`) passes from `M` to its prefixes:

- `sibColW_take_x`: one column dropped.  For a pair `(u, w)` of `M.take x`: `v′(w) ≤ v(w)` (the drop lemma),
  `v(w) ≤ v(u)` (`SibColW M`), and either `v′(u) = v(u)` (`chg_off`: the call `(v, u)` is not in `ChgX`), or
  `(v, u) ∈ ChgX`; then `chg_struct` gives `upg (w − 1) = w` and `u` topped, which is the inflation case
  (`V3ASibInfl`).
- `sibColW_prefix`: all proper prefixes, along the canonical drop valuations of `StepCtx3`.

`inv3V3_sib_all`: the induction on `Std.exp` with the joint invariant `Inv3V3 M ρ rk ∧ SibColW M ρ`.  Its
inputs are the engine outputs with the sibling comparison of `M` and of its prefixes as a local input
(`ExpOutV3S`), the base case (`SibBase`) and the expansion step `SibStepV3` (`n ≥ 2`).
`hSibColV3_of_joint`: `HSibColV3` from these.
-/
import Ytosk.V3ASibSplit

namespace Ytosk.ASib
open T Classical WfExQ1 WfExQ2
open Ytosk.V3Main Ytosk.V3Main.SeedPF

/-- Columns from `u` up to the next sibling `w` (exclusive) are descendants of `u`. -/
theorem anc0_between_sibs {N : Mat} {p u w e : Nat} (hu : u ∈ children N p) (hw : w ∈ children N p)
    (hnext : ∀ c ∈ children N p, u < c → w ≤ c) (hue : u ≤ e) (hew : e < w) : Anc0 N u e := by
  have hwN := (mem_children hw).2
  have hpu := (mem_children hu).1
  have hApe : Anc0 N p e := anc_between (anc0_of_child hw) e (by omega) (by omega)
  obtain ⟨c, hc, hce⟩ := child_toward hApe (by omega) (by omega)
  have hcu : c = u := by
    have hce' := hce.le
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hAcu : Anc0 N c u := anc_between hce u (by omega) hue
      have := (anc0_par hAcu hne (mem_children_iff.mp hu).2).le
      have := (mem_children hc).1
      omega
    · have := hnext c hc hgt
      omega
  exact hcu ▸ hce

/-- **`SibColW` passes to `M.take x`** (`x` the last column), given `v′(i) ≤ v(i)` for `i < x`. -/
theorem sibColW_take_x {M : Mat} {ρ ρ' : Valn} {rk' : Bool → Nat → Nat} {x : Nat}
    (hx : x + 1 = M.length) (hM : Std M) (hS : M ≠ SRO) (hC : Cons M ρ) (hG : Good3 M ρ)
    (hC' : Cons (M.take x) ρ') (hR' : Rk (M.take x) rk') (hG' : Good3 (M.take x) ρ')
    (hdrop : ∀ i, i < x → ρ'.v i ≤ ρ.v i) (hW : SibColW M ρ) : SibColW (M.take x) ρ' := by
  have S := sInv_std hM hS
  intro p u w hu hw huw hnext hcol
  have hlenT : (M.take x).length = x := by rw [List.length_take]; omega
  have hwx : w < x := by have := (mem_children hw).2; rw [hlenT] at this; exact this
  have hux : u < x := by omega
  have huM : u ∈ children M p := by rw [children_take] at hu; exact (List.mem_filter.mp hu).1
  have hwM : w ∈ children M p := by rw [children_take] at hw; exact (List.mem_filter.mp hw).1
  have hnextM : ∀ e ∈ children M p, u < e → w ≤ e := by
    intro e he hue
    by_cases hex : e < x
    · exact hnext e (by rw [children_take, List.mem_filter]; exact ⟨he, by simpa using hex⟩) hue
    · omega
  have hcolM : col M u = col M w := by rw [← col_take M hux, ← col_take M hwx]; exact hcol
  have h1 : ρ.v w ≤ ρ.v u := hW p u w huM hwM huw hnextM hcolM
  have h2 : ρ'.v w ≤ ρ.v w := hdrop w hwx
  by_cases hch : ChgX M x false u
  · -- the changed `v(u)`: the inflation case in the prefix
    obtain ⟨hTop, hICC⟩ := chg_struct hx S.r0p S.z2 S.sibDec S.z1c S.uat S.uab hch
    have hT := (hTop rfl hux).1
    have hpuM := (mem_children huM).1
    have hnA : ¬ Anc0 M u (x - 1) := by
      intro hA
      have hAw : Anc0 M u w := anc_between hA w (by omega) (by omega)
      have := (anc0_par hAw (by omega) (mem_children_iff.mp hwM).2).le
      omega
    obtain ⟨c', ⟨huc', hdesc, hnd⟩, hc'x, hupc, _⟩ := hICC u hux (Anc0.refl u) hnA
    have hc'w : c' = w := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hnd (anc0_between_sibs huM hwM hnextM (by omega) hlt)
      · have hAw := hdesc w (by omega) hgt
        have := (anc0_par hAw (by omega) (mem_children_iff.mp hwM).2).le
        omega
    subst hc'w
    have hupT : upg (M.take x) (c' - 1) = some c' := by
      rw [upg_take M (by omega)]; exact hupc
    have hN' := std_take hM x (by omega)
    have hS' : M.take x ≠ SRO := ne_SRO_of_rk hR'
    have hX' := (sInvXJ_std hN' hS').1
    obtain ⟨hu1, hu2, hz2, j, hj, hjb, hz⟩ := upg_leaf_under_bump hX' hu hw huw hnext hcol hupT hT
    exact le_of_lt (v_lt_of_upg_under_bump hC' hG' hu1 hu2 hj hjb hz hz2 hupT)
  · have h3 : ρ'.v u = ρ.v u := ((chg_off hx hC hG hC' hR') u hux).2 hch
    rw [h3]
    exact le_trans h2 h1

/-- The drop conclusion gives `v′(i) ≤ v(i)`. -/
theorem v_le_of_dropV3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (D : DropV3 M ρ rk) :
    ∀ i, i < M.length - 1 → (drop1 M (M.length - 1) rk).v i ≤ ρ.v i := by
  intro i hi
  rcases (D.1 i hi).2.1 with h | h
  · rcases h with h | h
    · exact le_of_eq h
    · exact le_of_lt h.1
  · exact le_of_lt h.1.1

/-- **`SibColW` passes to every proper prefix**, along the canonical drop valuations. -/
theorem sibColW_prefix (hD : HDropV3) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3V3 M ρ rk)
    (hp : ∀ j, 1 ≤ j → j < M.length → Inv3V3 (M.take j) (drop1 M j rk) rk) (hW : SibColW M ρ) :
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
      have hdrop := v_le_of_dropV3 D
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
      have hdrop := v_le_of_dropV3 D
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
def SibStepV3 : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ → col M (M.length - 1) ≠ (0, 0, 0) → ∀ n, 2 ≤ n →
    ∀ σ rkN, Inv3V3 (expand M n) σ rkN → SibColW (expand M n) σ

/-- **The base case**: the sibling comparison of `SRO[n]`. -/
def SibBase : Prop := ∀ n ρ rk, Inv3V3 (expand SRO n) ρ rk → SibColW (expand SRO n) ρ

/-- The engine output for one row type, with the sibling comparison of `M` and of its proper prefixes as a
local input (instead of the global `HSibColV3`). -/
def ExpOutV3S (t : Nat) : Prop :=
  ∀ M ρ rk, StepCtx3 M ρ rk → SibColW M ρ →
    (∀ j, 1 ≤ j → j < M.length → SibColW (M.take j) (drop1 M j rk)) →
    col M (M.length - 1) ≠ (0, 0, 0) → TRIO.srow M (M.length - 1) = t → ∀ n, 2 ≤ n →
      ∃ σ rkN, Inv3V3 (expand M n) σ rkN ∧ root (expand M n) σ < root M ρ

theorem expOutV3S_of (t : Nat) (h : ExpOutV3 t) : ExpOutV3S t :=
  fun M ρ rk C _ _ hz hs n hn => h M ρ rk C hz hs n hn

/-- **The induction on `Std.exp` with the joint invariant `Inv3V3 ∧ SibColW`.** -/
theorem inv3V3_sib_all (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hB : SibBase) (hStep : SibStepV3) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk ∧ SibColW M ρ := by
  intro M hM
  induction hM with
  | sro => intro h; exact absurd rfl h
  | @exp M n hM ih =>
    intro hNS hNE
    by_cases hMS : M = SRO
    · subst hMS
      obtain ⟨ρ, rk, I, _⟩ := hBaseR n
      exact ⟨ρ, rk, WfExQ1.Inv3V2.toV3 I, hB n ρ rk (WfExQ1.Inv3V2.toV3 I)⟩
    by_cases hME : M = []
    · subst hME; exact absurd rfl hNE
    obtain ⟨ρ, rk, I, hW⟩ := ih hMS hME
    have hp := prefix_inv hD hF hM hMS I
    have hpW := sibColW_prefix hD hM hMS I hp hW
    have hlen : 0 < M.length := List.length_pos_of_ne_nil hME
    have pref : ∀ j, j < M.length → M.take j ≠ [] →
        ∃ σ rkN, Inv3V3 (M.take j) σ rkN ∧ SibColW (M.take j) σ := by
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
      have hout : ∃ σ rkN, Inv3V3 (expand M n) σ rkN ∧ root (expand M n) σ < root M ρ := by
        rcases hs with hs | hs | hs
        · exact h0 M ρ rk C hW hpW hz hs n hn
        · exact h1 M ρ rk C hW hpW hz hs n hn
        · exact h2 M ρ rk C hW hpW hz hs n hn
      obtain ⟨σ, rkN, IN, _⟩ := hout
      exact ⟨σ, rkN, IN, hStep M ρ rk C hW hz n hn σ rkN IN⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · obtain ⟨j, hj, he⟩ := expand_zero_take hME
      rw [he] at hNE ⊢
      exact pref j hj hNE
    · obtain rfl : n = 1 := by omega
      rw [expand_one] at hNE ⊢
      exact pref _ (by omega) hNE

/-- **`HSibColV3` from the joint induction.** -/
theorem hSibColV3_of_joint (hD : HDropV3) (hF : HFrameV3)
    (h0 : ExpOutV3S 0) (h1 : ExpOutV3S 1) (h2 : ExpOutV3S 2) (hB : SibBase) (hStep : SibStepV3) :
    HSibColV3 := by
  intro N σ rk hN hS hC hR hG p u w hu hw huw hnext hcol _ _ _
  have hE : N ≠ [] := by
    rintro rfl
    have := (mem_children hu).2
    simp at this
  obtain ⟨ρ, rk', I, hW⟩ := inv3V3_sib_all hD hF h0 h1 h2 hB hStep N hN hS hE
  have hA := agree_of_cons I.cons hC I.rank
  rw [← (hA w (mem_children hw).2).2, ← (hA u (mem_children hu).2).2]
  exact hW p u w hu hw huw hnext hcol

#print axioms sibColW_take_x
#print axioms sibColW_prefix
#print axioms inv3V3_sib_all
#print axioms hSibColV3_of_joint

end Ytosk.ASib
