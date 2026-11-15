/-
**The base of the monotone engine of `t = 0`: `o_T(g) ≤ o_N(g)` when `r` is a counted child of `g`
（2026-11-16、agents/…/t0-absorb/bump-mono、gen_obase.py で生成）。**

`T = M.take x`（付値 `τ`）、`N = M[n]`（付値 `σ`）、`g = P_0(r)`、`r` は `M` で `g` の数える子。
`Lc` = `r` より前の `g` の数える子。`N` での `g` の数える子は `Lc`、数える途中の写しの根（値 `omid`）、最後の写しの根（値 `o_T(r)`）。

- `r` が `T` でも数える子のとき: `o_T(g) = ψ_a(step(B, o_T(r)))`、`o_N(g) = ψ_a(step(B₂, o_T(r)))`、
  `B₂ = spArg(B, 途中の写しの和) ≥ B`。状態についての単調性 `step_mono_state`。
- `r` が `T` で数える子でないとき（`r − 1` が `r` に上げを持ち、`x` を落とすと `r` が topped になる）:
  `T` での `g` の数える子は `Lc`。`Lc` が空なら `o_T(g) = ψ_a(0)`。そうでなければ最後の `dl` について
  `o_T(g) = ψ_a(step(B′, o_T(dl)))`、`o_N(g) = ψ_a(spArg(step(B′, o_M(dl)), …)) ≥ ψ_a(step(B′, o_M(dl)))`、
  `o_T(dl) ≤ o_M(dl)` は落とす側の結論。`v(dl)` が変わるなら `o_T(dl)` は葉、変わらないなら添字が同じ（`step_mono_mix`）。
- どちらの場合も `v_T(g) = v_M(g)`: `v(g)` が変わるなら `g` は `T` で topped だが、`g` の最後の子 `r` は bump の子ではない。
-/
import Ytosk.V3AT0OMono

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A list is empty or has a last element. -/
theorem nil_or_snoc {α : Type} : ∀ l : List α, l = [] ∨ ∃ L b, l = L ++ [b]
  | [] => Or.inl rfl
  | a :: l => by
    rcases nil_or_snoc l with h | ⟨L, b, h⟩
    · exact Or.inr ⟨[], a, by rw [h]; rfl⟩
    · exact Or.inr ⟨a :: L, b, by rw [h]; rfl⟩

/-- **One step is monotone in a child that is a leaf or has the same subscript.** -/
theorem step_mono_mix {a B sT yT sN yN : T} (hT : isOT (psi sT yT z) = true) (hN : isOT (psi sN yN z) = true)
    (hle : psi sT yT z ≤ psi sN yN z) (hcase : yT = z ∨ sT = sN) :
    step a B sT yT z ≤ step a B sN yN z := by
  rcases hcase with h | h
  · rw [h, step_leaf]
    have h1 : add B (psi sT z z) ≤ add B (psi sN yN z) := by
      apply add_le_add_left
      rw [h] at hle
      exact hle
    exact le_trans h1 (add_le_step hN)
  · rw [← h] at hN hle ⊢
    have hyy : yT ≤ yN := by
      rcases (le_iff _ _).mp hle with h' | h'
      · rcases psi_lt_psi_z_iff.mp h' with h'' | ⟨_, h''⟩
        · exact absurd h'' (lt_irrefl' _)
        · exact le_of_lt h''
      · simp only [psi.injEq] at h'; rw [h'.2.1]
    exact step_mono_child hT hN hyy

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **The base of the monotone engine**: `o_T(g) ≤ o_N(g)` when `r` is a counted child of `g` in `M`. -/
theorem t0_mono_base {g : Nat} (hg : par M 0 r = some g) (hR12 : R12 M)
    {rk : Bool → Nat → Nat} {τ : Valn} (hC1 : Cons (M.take (r + L)) τ) (hGT : Good3 (M.take (r + L)) τ)
    (hRk1 : Rk (M.take (r + L)) rk)
    (hdrop : ∀ k, k < r + L → PO ρ τ k ∧ PV2 M ρ τ k)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ)
    (hσlast : σ.o (r + (n - 1) * L) = τ.o r)
    (hle : τ.o r ≤ omid M r L ρ)
    (hcnt : Counted M g r) : τ.o g ≤ σ.o g := by
  classical
  have hx : r + L + 1 = M.length := hlen
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hgr : g < r := par_lt M 0 r g hg
  have hgM : g < M.length := by omega
  have hgN : g < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hgT : g < (M.take (r + L)).length := by rw [hlT]; omega
  have hrT : r < (M.take (r + L)).length := by rw [hlT]; omega
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hLast := counted_last0 hlen hL hp he1 hR0 hZ2 hSD hZ1 hUAB hR12 hn2 hg hcnt
  have hoff := chg_off (show r + L + 1 = M.length from hlen) hC hG hC1 hRk1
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
  have hσLc : ∀ d ∈ Lc, σ.o d = ρ.o d := by
    intro d hd
    have hdF := (List.mem_filter.mp hd).1
    have hdr : d < r := by simpa using (List.mem_filter.mp hdF).2
    have hdM := (List.mem_filter.mp hdF).1
    apply (hoffD d hdr).1
    intro hD
    exact p1_dep hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hdM hrg hdr hD hcnt
  have hLcv : Lc.map σ.o = Lc.map ρ.o := List.map_congr_left hσLc
  -- the values
  obtain ⟨hsM, hpM⟩ := cl_vals hC hG hgM
  have hsO0 : Single (omid M r L ρ) :=
    ⟨isOT_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN, by
      rw [(o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG).2]; exact ⟨_, _, rfl⟩⟩
  have hsLr : Single (τ.o r) := single_o hC1 hGT (by rw [List.length_take]; omega)
  have hsCL : ∀ d ∈ CL (TRIO.gexp M r L 0 0 n) g, Single (σ.o d) := by
    intro d hd
    rw [hclN] at hd
    rcases List.mem_append.mp hd with hd | hd
    · rcases List.mem_append.mp hd with hd | hd
      · have hdF := (List.mem_filter.mp hd).1
        have hdr : d < r := by simpa using (List.mem_filter.mp hdF).2
        rw [hσLc d hd]
        exact single_o hC hG (by omega)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
        rw [hσmid k (by have := List.mem_range.mp hk; omega)]; exact hsO0
    · simp at hd; rw [hd, hσlast]; exact hsLr
  have hsN : ∀ t ∈ (CL (TRIO.gexp M r L 0 0 n) g).map σ.o, Single t := by
    intro t ht; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact hsCL d hd
  rw [hclM] at hsM hpM
  rw [hclN] at hsN
  simp only [List.map_append, List.map_singleton] at hsM hpM hsN
  rw [hLcv, hCmv, hσlast] at hsN
  obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG
  -- the decrease at `g` in `N`
  have hpN : (Lc.map ρ.o ++ List.replicate Cm.length (omid M r L ρ) ++ [τ.o r]).Pairwise
      (fun a b => b ≤ a) := by
    have hOr : omid M r L ρ < ρ.o r := by
      rw [hom, hor]; exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_app_one _⟩)
    have hlo : τ.o r ≤ omid M r L ρ := hle
    have hp1 := List.pairwise_append.mp hpM
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hp1.1,
      List.pairwise_replicate.mpr (Or.inr (le_refl _)), fun a ha b hb => ?_⟩, by simp, fun a ha b hb => ?_⟩
    · rw [(List.mem_replicate.mp hb).2]
      exact le_trans (le_of_lt hOr) (hp1.2.2 a ha _ (by simp))
    · simp at hb; rw [hb]
      rcases List.mem_append.mp ha with ha | ha
      · exact le_trans hlo (le_trans (le_of_lt hOr) (hp1.2.2 a ha _ (by simp)))
      · rw [(List.mem_replicate.mp ha).2]; exact hlo
  have hpN0 : ((CL (TRIO.gexp M r L 0 0 n) g).map σ.o).Pairwise (fun a b => b ≤ a) := by
    rw [hclN]; simp only [List.map_append, List.map_singleton]; rw [hLcv, hCmv, hσlast]; exact hpN
  -- the subscripts at `g`
  have hvD : ¬ DepX M (r + L) false g := fun hv =>
    uncnt_of_depv hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hv hrg hcnt
  have hσvg : σ.v g = ρ.v g := (hoffD g hgr).2 hvD
  have hchT : children (M.take (r + L)) g = children M g := by
    rw [children_take]
    apply List.filter_eq_self.mpr
    intro d hd
    have hdl := (mem_children hd).2
    have hdx : d ≠ r + L := by
      intro h
      rw [h] at hd
      have := (mem_children_iff.mp hd).2
      rw [hp] at this
      have := Option.some.inj this
      omega
    simp only [decide_eq_true_eq]; omega
  have hvT : τ.v g = ρ.v g := by
    apply (hoff g (by omega)).2
    intro hCv
    have hTop := ((chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl (by omega)).1
    have hl : (children (M.take (r + L)) g).getLast? = some r := by rw [hchT, hchM]; simp
    unfold topped at hTop
    rw [hl] at hTop
    have hTop' : col (M.take (r + L)) r = bump (M.take (r + L)) g := by simpa using hTop
    rw [col_take M (show r < r + L by omega), bump_take M (show g < r + L by omega)] at hTop'
    exact hcnt.1 hTop'
  -- the counted children of `g` before `r` in `M.take x`
  have hcntF : ∀ d ∈ F, (Counted (M.take (r + L)) g d ↔ Counted M g d) := by
    intro d hd
    have hdr : d < r := by simpa using (List.mem_filter.mp hd).2
    have hdM : d ∈ children M g := (List.mem_filter.mp hd).1
    constructor
    · intro h
      exact hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT g d (by omega) (by rw [hchT]; exact hdM) h
    · intro h
      have hxd : r + L ∉ children M d := by
        intro hxd
        have := (mem_children_iff.mp hxd).2
        rw [hp] at this
        have := Option.some.inj this
        omega
      exact cnt_take_of_M hx (show g < r + L by omega) (show d < r + L by omega) hxd h
  have hF' : F.filter (fun d => decide (Counted (M.take (r + L)) g d)) = Lc := by
    apply List.filter_congr
    intro d hd
    simp only [decide_eq_decide]
    exact hcntF d hd
  set a := ρ.v g with ha
  set B := spArg a z (sumN (Lc.map ρ.o)) with hB
  have hoN : σ.o g = psi a (spArg a z (sumN (Lc.map ρ.o ++ List.replicate Cm.length (omid M r L ρ) ++
      [τ.o r]))) z := by
    rw [o_cl_loc hCN hgN (by rw [hσvg]; exact hG.ot_v g hgM) hsCL hpN0, hclN]
    simp only [List.map_append, List.map_singleton]
    rw [hLcv, hCmv, hσlast, hσvg]
  have hp1 := List.pairwise_append.mp hpN
  have hp2 := List.pairwise_append.mp hp1.1
  have hLs := sumN_dec (Lc.map ρ.o) (fun t ht => hsM t (List.mem_append_left _ ht)) (List.pairwise_append.mp hpM).1
  have hBot : isOT B = true := isOT_spArg a _ _ rfl hLs.1
  obtain ⟨sT, yT, hτr⟩ := hsLr.2
  have hτrot : isOT (psi sT yT z) = true := by rw [← hτr]; exact hsLr.1
  by_cases hcT : Counted (M.take (r + L)) g r
  · -- `r` is counted in `M.take x`
    have hclT : CL (M.take (r + L)) g = Lc ++ [r] := by
      unfold CL
      rw [hchT, hchM, List.filter_append, hF']
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_pos hcT]
    have hrT' : r ∈ children (M.take (r + L)) g := by rw [hchT]; exact hrg
    have hsameT : ∀ d ∈ Lc, τ.o d = ρ.o d := fun d hd => by
      have hdF := (List.mem_filter.mp hd).1
      have hdr : d < r := by simpa using (List.mem_filter.mp hdF).2
      have hdM := (List.mem_filter.mp hdF).1
      exact o_same_before_cnt hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1
        (by rw [hchT]; exact hdM) hrT' hdr hcT
    obtain ⟨hsT, hpT⟩ := cl_vals hC1 hGT hgT
    rw [hclT] at hsT hpT
    simp only [List.map_append, List.map_singleton] at hsT hpT
    rw [List.map_congr_left hsameT] at hsT hpT
    have hoT : τ.o g = psi a (step a B sT yT z) z := by
      rw [o_cl_eq hC1 hGT hgT, hclT, hvT]
      simp only [List.map_append, List.map_singleton]
      rw [List.map_congr_left hsameT, sumN_append_dec hsT hpT, sumN_singleton (hsT _ (by simp)),
        spArg_app, hτr, spArg_single]
    have hSR : isOT (sumN (List.replicate Cm.length (omid M r L ρ))) = true :=
      isOT_sumN _ (fun t ht => by rw [(List.mem_replicate.mp ht).2]; exact hsO0.1)
    have hoN' : σ.o g = psi a (step a (spArg a B (sumN (List.replicate Cm.length (omid M r L ρ)))) sT yT z) z := by
      rw [hoN, sumN_append_dec hsN hpN, sumN_append_dec (fun t ht => hsN t (List.mem_append_left _ ht)) hp1.1,
        sumN_singleton (hsN _ (by simp)), spArg_app, spArg_app, hτr, spArg_single]
    rw [hoT, hoN']
    apply psi_le_psi_arg
    exact step_mono_state (isOT_spArg a _ _ hBot hSR) hτrot (le_spArg a _ _ hSR)
  · -- `r` is not counted in `M.take x`
    have hclT : CL (M.take (r + L)) g = Lc := by
      unfold CL
      rw [hchT, hchM, List.filter_append, hF']
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, if_neg hcT, List.append_nil]
    have hS2 : isOT (sumN (List.replicate Cm.length (omid M r L ρ) ++ [τ.o r])) = true :=
      isOT_sumN _ (fun t ht => by
        rcases List.mem_append.mp ht with h | h
        · rw [(List.mem_replicate.mp h).2]; exact hsO0.1
        · simp at h; rw [h]; exact hsLr.1)
    have hoN' : σ.o g = psi a (spArg a B (sumN (List.replicate Cm.length (omid M r L ρ) ++ [τ.o r]))) z := by
      rw [hoN, List.append_assoc, sumN_append_dec (by rw [← List.append_assoc]; exact hsN)
        (by rw [← List.append_assoc]; exact hpN), spArg_app]
    rcases nil_or_snoc Lc with hnil | ⟨Lc', dl, hLc'⟩
    · -- no counted child in `M.take x`
      have hoT : τ.o g = psi a z z := by
        rw [o_cl_eq hC1 hGT hgT, hclT, hnil, hvT]; rfl
      rw [hoT, hoN]
      exact psi_le_psi_arg (z_le _)
    · -- the last counted child `dl` in `M.take x`
      have hdlLc : dl ∈ Lc := by rw [hLc']; simp
      have hdlF := (List.mem_filter.mp hdlLc).1
      have hdlr : dl < r := by simpa using (List.mem_filter.mp hdlF).2
      have hdlM : dl ∈ children M g := (List.mem_filter.mp hdlF).1
      have hdlcM : Counted M g dl := by simpa using (List.mem_filter.mp hdlLc).2
      have hdlcT : Counted (M.take (r + L)) g dl := (hcntF dl hdlF).mpr hdlcM
      have hdlT : dl < (M.take (r + L)).length := by rw [hlT]; omega
      have hdlT' : dl ∈ children (M.take (r + L)) g := by rw [hchT]; exact hdlM
      have hLcS : Lc.Pairwise (· < ·) := ((children_sorted M g).filter _).filter _
      rw [hLc'] at hLcS
      have hsameT : ∀ d ∈ Lc', τ.o d = ρ.o d := fun d hd => by
        have hdLc : d ∈ Lc := by rw [hLc']; exact List.mem_append_left _ hd
        have hdF := (List.mem_filter.mp hdLc).1
        have hdM := (List.mem_filter.mp hdF).1
        have hddl : d < dl := (List.pairwise_append.mp hLcS).2.2 d hd dl (by simp)
        exact o_same_before_cnt hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1
          (by rw [hchT]; exact hdM) hdlT' hddl hdlcT
      obtain ⟨hsT, hpT⟩ := cl_vals hC1 hGT hgT
      rw [hclT, hLc'] at hsT hpT
      simp only [List.map_append, List.map_singleton] at hsT hpT
      rw [List.map_congr_left hsameT] at hsT hpT
      obtain ⟨_, sD, yD, hτd⟩ := hsT (τ.o dl) (by simp)
      have hsMc : ∀ t ∈ Lc'.map ρ.o ++ [ρ.o dl], Single t := by
        intro t ht
        apply hsM t
        apply List.mem_append_left
        rw [hLc']; simpa using ht
      have hpMc : (Lc'.map ρ.o ++ [ρ.o dl]).Pairwise (fun a b => b ≤ a) := by
        have h := (List.pairwise_append.mp hpM).1
        rw [hLc'] at h
        simpa using h
      obtain ⟨_, sR, yR, hρd⟩ := hsMc (ρ.o dl) (by simp)
      set B' := spArg a z (sumN (Lc'.map ρ.o)) with hB'
      have hoT : τ.o g = psi a (step a B' sD yD z) z := by
        rw [o_cl_eq hC1 hGT hgT, hclT, hLc', hvT]
        simp only [List.map_append, List.map_singleton]
        rw [List.map_congr_left hsameT, sumN_append_dec hsT hpT, sumN_singleton (hsT _ (by simp)),
          spArg_app, hτd, spArg_single]
      have hBeq : B = step a B' sR yR z := by
        rw [hB, hLc']
        simp only [List.map_append, List.map_singleton]
        rw [sumN_append_dec hsMc hpMc, sumN_singleton (hsMc _ (by simp)), spArg_app, hρd, spArg_single]
      rw [hoT, hoN']
      apply psi_le_psi_arg
      refine le_trans ?_ (le_spArg a _ _ hS2)
      rw [hBeq]
      have hτdot : isOT (psi sD yD z) = true := by rw [← hτd]; exact hGT.ot_o dl hdlT
      have hρdot : isOT (psi sR yR z) = true := by rw [← hρd]; exact hG.ot_o dl (by omega)
      have hdle : psi sD yD z ≤ psi sR yR z := by
        rw [← hτd, ← hρd]; exact (hdrop dl (by omega)).1.le
      apply step_mono_mix hτdot hρdot hdle
      by_cases hCv : ChgX M (r + L) false dl
      · left
        have hTop := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl (show dl < r + L by omega)
        have hleaf : τ.o dl = psi (τ.v dl) z z :=
          o_of_no_counted hC1 hdlT (hGT.ot_v dl hdlT) hTop.2.1
        rw [hτd] at hleaf
        simp only [psi.injEq] at hleaf
        exact hleaf.2.1
      · right
        have hvcT : τ.v dl = ρ.v dl := (hoff dl (by omega)).2 hCv
        obtain ⟨y1, hy1⟩ := o_psi_sub hC1 hdlT
        rw [sf_ot (hGT.ot_v dl hdlT), hvcT, hτd] at hy1
        obtain ⟨y2, hy2⟩ := o_psi_sub hC (show dl < M.length by omega)
        rw [sf_ot (hG.ot_v dl (by omega)), hρd] at hy2
        simp only [psi.injEq] at hy1 hy2
        rw [hy1.1, hy2.1]

end

end Ytosk.AT0

#print axioms Ytosk.AT0.t0_mono_base
