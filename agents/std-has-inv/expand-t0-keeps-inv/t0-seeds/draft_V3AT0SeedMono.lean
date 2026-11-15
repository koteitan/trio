/-
**The bump term of the seed columns grows from `M.take x` to `M[n]`（2026-11-15、agents/…/t0-seeds）。**

`T = M.take x = N.take x`（`N = M[n]`）。種の列 `g`（S2: `r` が `g` の bump の子）・`p`（S3: `g` が `p` の bump の子）では、
bump の子の下の列の値が `T` から `N` で減らないことが具体的に分かる（依存する列を通らない）:
`W_T(g) ≤ W_N(g)`（`t0_mono_seedG`）、`W_T(p) ≤ W_N(p)`（`t0_mono_seedP`）。未証明の補題は使わない。
`v` も同じ: `v_T(g) ≤ v_N(g)`、`v_T(p) ≤ v_N(p)`（`t0_mono_seedG_full`・`t0_mono_seedP_full`）。

- `bumpW_prefix_le`（一般）: 接頭辞 `N.take k` から `N` へ、bump の子の下の値が減らなければ `bumpW` は減らない。
- 落とす側の吸収 `AbsDropAt`（V3AT0Abs）が種の列で成り立てば `AbsAt M N` が出る（`absAt_of_drop_mono`）。落とす側の吸収は
  S3 の種の列で偽になりうる（38 列の標準形、agents/…/t0-seeds/README.md）ので、仮定にはしない。
- 残り（例外の場合だけ）:
  - `T0SeedS2R`: S2 で、`r` の子が弱く変わるか、`g` で落とす側の吸収が破れるとき。
  - `T0SeedS3R`: S3 で、`r` での落としが弱いか、`p` で落とす側の吸収が破れるとき。
  - 細かい道の残り `T0SeedAbsGW`・`T0SeedAbsPW`: 落とす側の吸収が破れる種の列での `AbsAt M N`。
- `hSeeds_of_R`: `HDropInputsV3` と `T0SeedS2R`・`T0SeedS3R` から `hSeeds`。
- `hSeeds_of_weak`: `HDropInputsV3` と `T0S2SumW`・`T0SeedAbsGW`・`T0S3Sum`・`T0SeedAbsPW` から `hSeeds`。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/gen_mono.py
-/
import Ytosk.V3AT0Abs
import Ytosk.V3AT0S2W

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


/-- A sorted list splits at a bound. -/
theorem filter_lt_split : ∀ (l : List Nat) (k : Nat), l.Pairwise (· < ·) →
    l = l.filter (fun d => decide (d < k)) ++ l.filter (fun d => !decide (d < k))
  | [], _, _ => rfl
  | a :: l, k, h => by
    have hp := List.pairwise_cons.mp h
    by_cases ha : a < k
    · simp only [List.filter_cons, ha, decide_true, if_true, Bool.not_true, List.cons_append]
      simp only [Bool.false_eq_true, if_false]
      exact congrArg (a :: ·) (filter_lt_split l k hp.2)
    · have hall : ∀ d ∈ l, ¬ d < k := fun d hd => by have := hp.1 d hd; omega
      have h1 : l.filter (fun d => decide (d < k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro d hd; simpa using hall d hd
      have h2 : l.filter (fun d => !decide (d < k)) = l := by
        rw [List.filter_eq_self]; intro d hd; simpa using hall d hd
      simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false, Bool.not_false, if_true,
        h1, h2, List.nil_append]

/-- The sum over the children before `k` is at most the sum over all children. -/
theorem sumN_children_prefix_le (N : Mat) (k j : Nat) (f : Nat → T)
    (hot : ∀ e ∈ children N j, isOT (f e) = true) :
    sumN (((children N j).filter (fun d => decide (d < k))).map f) ≤ sumN ((children N j).map f) := by
  conv_rhs => rw [filter_lt_split (children N j) k (children_sorted N j), List.map_append]
  apply le_sumN_append
  · intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hot e (List.mem_filter.mp he).1
  · intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hot e (List.mem_filter.mp he).1

/-- **A bump term grows from a prefix to the matrix**, when the values of the children of `j` before `k` grow. -/
theorem bumpTerm_prefix_le {N : Mat} {k : Nat} {τ σ : Valn} {i j : Nat} (hi : i < k) (hj : j < k)
    (hle : col N j = bump N i → ∀ e ∈ children N j, e < k → τ.o e ≤ σ.o e)
    (hotτ : col N j = bump N i → ∀ e ∈ children N j, e < k → isOT (τ.o e) = true)
    (hotσ : col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) :
    bumpTerm (N.take k) τ i j ≤ bumpTerm N σ i j := by
  unfold bumpTerm
  rw [col_take N hj, bump_take N hi]
  split
  · rename_i hb
    have hfx : ∀ e ∈ (children N j).filter (fun d => decide (d < k)), e ∈ children N j ∧ e < k := by
      intro e he; rw [List.mem_filter] at he; exact ⟨he.1, by simpa using he.2⟩
    have hot1 : ∀ t ∈ ((children N j).filter (fun d => decide (d < k))).map τ.o, isOT t = true := by
      intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hotτ hb e (hfx e he).1 (hfx e he).2
    have hot2 : ∀ t ∈ ((children N j).filter (fun d => decide (d < k))).map σ.o, isOT t = true := by
      intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hotσ hb e (hfx e he).1
    have hot3 : ∀ t ∈ (children N j).map σ.o, isOT t = true := by
      intro t ht; obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact hotσ hb e he
    rw [children_take]
    apply omega_le_omega (isOT_sumN _ hot1) (isOT_sumN _ hot3)
    exact le_trans (sumN_le2 (forall2_map_le (fun e he => hle hb e (hfx e he).1 (hfx e he).2)) hot1 hot2)
      (sumN_children_prefix_le N k j σ.o (hotσ hb))
  · exact le_refl _

/-- A bump term is in standard form when the values under the bump child are. -/
theorem isOT_bumpTerm_loc {N : Mat} {σ : Valn} {i j : Nat}
    (h : col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) : isOT (bumpTerm N σ i j) = true := by
  unfold bumpTerm
  split
  · rename_i hb
    exact isOT_omega (isOT_sumN _ (fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact h hb e he))
  · rfl

/-- **The bump term `bumpW` grows from a prefix `N.take k` to `N`**, when the values under the bump children of
`i` before `k` grow; both bump terms are in standard form. -/
theorem bumpW_prefix_le_full {N : Mat} {k : Nat} {τ σ : Valn} {i : Nat} (hi : i < k)
    (hle : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k → τ.o e ≤ σ.o e)
    (hotτ : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k →
      isOT (τ.o e) = true)
    (hotσ : ∀ j ∈ children N i, col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) :
    bumpW (N.take k) τ i ≤ bumpW N σ i ∧ isOT (bumpW (N.take k) τ i) = true ∧
      isOT (bumpW N σ i) = true := by
  unfold bumpW
  have hfx : ∀ j ∈ (children N i).filter (fun d => decide (d < k)), j ∈ children N i ∧ j < k := by
    intro j hj; rw [List.mem_filter] at hj; exact ⟨hj.1, by simpa using hj.2⟩
  have hotT : ∀ t ∈ one :: ((children N i).filter (fun d => decide (d < k))).map (bumpTerm (N.take k) τ i),
      isOT t = true := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      apply isOT_bumpTerm_loc
      intro hb e he
      rw [col_take N (hfx j hj).2, bump_take N hi] at hb
      rw [children_take, List.mem_filter] at he
      exact hotτ j (hfx j hj).1 (hfx j hj).2 hb e he.1 (by simpa using he.2)
  have hotN : ∀ l : List Nat, (∀ j ∈ l, j ∈ children N i) → ∀ t ∈ one :: l.map (bumpTerm N σ i),
      isOT t = true := by
    intro l hl t ht; rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm_loc (hotσ j (hl j hj))
  rw [children_take]
  refine ⟨?_, isOT_omega (isOT_sumN _ hotT), isOT_omega (isOT_sumN _ (hotN _ (fun j hj => hj)))⟩
  apply omega_le_omega (isOT_sumN _ hotT) (isOT_sumN _ (hotN _ (fun j hj => hj)))
  have hle1 : sumN (one :: ((children N i).filter (fun d => decide (d < k))).map (bumpTerm (N.take k) τ i)) ≤
      sumN (one :: ((children N i).filter (fun d => decide (d < k))).map (bumpTerm N σ i)) :=
    sumN_le2 (.cons (le_refl _) (forall2_map_le (fun j hj =>
      bumpTerm_prefix_le hi (hfx j hj).2 (hle j (hfx j hj).1 (hfx j hj).2)
        (hotτ j (hfx j hj).1 (hfx j hj).2) (hotσ j (hfx j hj).1)))) hotT
      (hotN _ (fun j hj => (hfx j hj).1))
  apply le_trans hle1
  conv_rhs => rw [filter_lt_split (children N i) k (children_sorted N i), List.map_append, ← List.cons_append]
  apply le_sumN_append
  · exact hotN _ (fun j hj => (hfx j hj).1)
  · intro t ht; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact isOT_bumpTerm_loc (hotσ j (List.mem_filter.mp hj).1)

/-- **The bump term `bumpW` grows from a prefix `N.take k` to `N`** (`bumpW_prefix_le_full` without the standard
forms). -/
theorem bumpW_prefix_le {N : Mat} {k : Nat} {τ σ : Valn} {i : Nat} (hi : i < k)
    (hle : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k → τ.o e ≤ σ.o e)
    (hotτ : ∀ j ∈ children N i, j < k → col N j = bump N i → ∀ e ∈ children N j, e < k →
      isOT (τ.o e) = true)
    (hotσ : ∀ j ∈ children N i, col N j = bump N i → ∀ e ∈ children N j, isOT (σ.o e) = true) :
    bumpW (N.take k) τ i ≤ bumpW N σ i :=
  (bumpW_prefix_le_full hi hle hotτ hotσ).1



/-- **`W_T(g) ≤ W_N(g)` and `v_T(g) ≤ v_N(g)` at the seed column of S2** (`r` the bump child of `g`). -/
theorem t0_mono_seedG_full {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) g ≤ bumpW (TRIO.gexp M r L 0 0 n) σ g ∧
        (drop1 M (r + L) rk).v g ≤ σ.v g := by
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
    have hOTc : ∀ i, j' ≤ i → i < N.length → isOT (σ.o i) = true := by
      intro i hri hiN'
      have hph : phi0 j' L i < j' + L := by
        unfold phi0; rw [if_neg (by omega)]; have := Nat.mod_lt (i - j') hL; omega
      rw [(K.σB i hri hiN').1]
      unfold tauN
      simp only [if_neg (show ¬ i < j' by omega)]
      split_ifs
      · exact isOT_omid hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN
      · exact I.good.ot_o _ (by omega)
      · exact K.GT.ot_o _ (by rw [List.length_take]; omega)
    have hchNg : children N g = children M g ++ (List.range (n - 1)).map (fun k => j' + (k + 1) * L) :=
      children_g0 hlen hL hp hn hg
    have hcopyge : ∀ j ∈ (List.range (n - 1)).map (fun k => j' + (k + 1) * L), j' + L ≤ j := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      omega
    have hpreF : ∀ j ∈ children M g, j < j' → ∀ e ∈ children N j, e < j' ∧ σ.o e = ρ.o e := by
      intro j hj hjr e he
      have hjL : j ∈ Lb := by
        rw [hch] at hj
        rcases List.mem_append.mp hj with h | h
        · exact h
        · simp at h; omega
      have hdg : par M 0 j' ≠ some j := by
        intro h'; rw [hg] at h'; cases h'; have := (mem_children hj).1; omega
      have he' : e ∈ children M j := by
        have h := children_pre0 hlen hL hp hn hjr hdg
        rw [← h]; exact he
      have her := children_lt_r hlen hL hp hjr hdg he'
      exact ⟨her, (K.offD e her).1 (hLnd j hjL e he').2⟩
    have htake : N.take (j' + L) = M.take (j' + L) := gexp_take_x hlen (by omega)
    have hmono : bumpW (N.take (j' + L)) ρ' g ≤ bumpW N σ g ∧
        isOT (bumpW (N.take (j' + L)) ρ' g) = true ∧ isOT (bumpW N σ g) = true := by
      apply bumpW_prefix_le_full (show g < j' + L by omega)
      · intro j hj hjx hb e he hex
        rw [hchNg] at hj
        rcases List.mem_append.mp hj with hjM | hjc
        · by_cases hjr : j < j'
          · obtain ⟨her, heq⟩ := hpreF j hjM hjr e he
            rw [heq]; exact (hdrop e (by omega)).1.le
          · have hjeq : j = j' := by have := children_g_le hlen hL hp hg hjM; omega
            rw [hjeq] at he
            have hch0 : children N j' =
                ((children M j').filter (fun c => decide (c < j' + L))).map (shk j' 0) := by
              have h := children_copy0 hlen hL hp hn (k := 0) (q := 0) (by omega) hL
              simpa only [Nat.zero_mul, Nat.add_zero] using h
            rw [hch0] at he
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
            rw [List.mem_filter] at hc
            have hcgt := (mem_children hc.1).1
            have hcx : c < j' + L := by simpa using hc.2
            obtain ⟨q', rfl⟩ : ∃ q', c = j' + q' := ⟨c - j', by omega⟩
            have hsh : shk j' 0 (j' + q') = j' + (0 * L + q') := by
              unfold shk; rw [if_pos (by omega)]; omega
            rw [hsh, (K.σB _ (by omega) (by rw [hlN]; omega)).1, tau_o_mid (by omega) (by omega) (by omega)]
            have e0 : j' + (0 * L + q') = j' + q' := by omega
            rw [e0]
            exact (hdrop (j' + q') (by omega)).1.le
        · have := hcopyge j hjc; omega
      · intro j hj hjx hb e he hex
        exact K.GT.ot_o e (by rw [List.length_take]; omega)
      · intro j hj hb e he
        rw [hchNg] at hj
        have heN := (mem_children he).2
        have hje := (mem_children he).1
        by_cases hjr : j < j'
        · have hjM : j ∈ children M g := by
            rcases List.mem_append.mp hj with h | h
            · exact h
            · have := hcopyge j h; omega
          obtain ⟨her, heq⟩ := hpreF j hjM hjr e he
          rw [heq]; exact I.good.ot_o e (by omega)
        · exact hOTc e (by omega) heN
    rw [htake] at hmono
    refine ⟨hmono.1, ?_⟩
    -- the forms of `v(g)` in `M.take x` and in `N`
    have hgx : g < j' + L := by omega
    have hgT : g < (M.take (j' + L)).length := by rw [List.length_take]; omega
    have hgN : g < N.length := by rw [hlN]; omega
    have hRk1 : Rk (M.take (j' + L)) rk :=
      rk_take (by omega) I.rank (hcnt_t1 hlen I.r0p I.z2 I.sd I.z1 I.uat)
    have hVot : isOT (vOpt ρ (par M 1 g)) = true := by
      cases hpp : par M 1 g with
      | none => rfl
      | some m => exact I.good.ot_v m (by have := par_lt M 1 g m hpp; omega)
    have hVT : vOpt ρ' (par (M.take (j' + L)) 1 g) = vOpt ρ (par M 1 g) :=
      vOpt_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good K.C1 hRk1 hgx
    have hVN : vOpt σ (par N 1 g) = vOpt ρ (par M 1 g) := by
      rw [par1_pre0 hlen hL hp hn hgr]
      cases hpp : par M 1 g with
      | none => rfl
      | some m =>
        have := par_lt M 1 g m hpp
        exact (K.offD m (by omega)).2 (hpnd m hpp)
    have evT : ρ'.v g = add (vOpt ρ (par M 1 g)) (bumpW (M.take (j' + L)) ρ' g) := by
      have h := (K.C1 g hgT).2
      unfold vRhs at h
      rw [entry_take M 1 hgx, entry_take M 2 hgx, if_neg h1, if_neg h2, hVT] at h
      change ρ'.v g = sf (add (vOpt ρ (par M 1 g)) (bumpW (M.take (j' + L)) ρ' g)) at h
      rw [sf_ot (isOT_add hVot hmono.2.1)] at h
      exact h
    have evN : σ.v g = add (vOpt ρ (par M 1 g)) (bumpW N σ g) := by
      have h := (hCN g hgN).2
      unfold vRhs at h
      rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg h2, hVN] at h
      change σ.v g = sf (add (vOpt ρ (par M 1 g)) (bumpW N σ g)) at h
      rw [sf_ot (isOT_add hVot hmono.2.2)] at h
      exact h
    rw [evT, evN]
    exact add_le_add_left _ hmono.1


/-- **`W_T(pp) ≤ W_N(pp)` and `v_T(pp) ≤ v_N(pp)` at the seed column of S3** (`g` the bump child of `pp`). -/
theorem t0_mono_seedP_full {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp ≤ bumpW (TRIO.gexp M r L 0 0 n) σ pp ∧
        (drop1 M (r + L) rk).v pp ≤ σ.v pp := by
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
    have hlN := lenN0 hlen hn (M := M) (L := L)
    have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
    have hdrop : ∀ k, k < r + L → PO ρ (drop1 M (r + L) rk) k ∧ PV2 M ρ (drop1 M (r + L) rk) k := by
      have h := D.po
      rwa [show M.length - 1 = r + L by omega] at h
    have hOTc : ∀ i, r ≤ i → i < (TRIO.gexp M r L 0 0 n).length → isOT (σ.o i) = true := by
      intro i hri hiN'
      have hph : phi0 r L i < r + L := by
        unfold phi0; rw [if_neg (by omega)]; have := Nat.mod_lt (i - r) hL; omega
      rw [(K.σB i hri hiN').1]
      unfold tauN
      simp only [if_neg (show ¬ i < r by omega)]
      split_ifs
      · exact isOT_omid hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN
      · exact I.good.ot_o _ (by omega)
      · exact K.GT.ot_o _ (by rw [List.length_take]; omega)
    have hrp : par M 0 r ≠ some pp := by rw [hg]; intro h; cases h; omega
    have hchNp : children (TRIO.gexp M r L 0 0 n) pp = children M pp :=
      children_pre0 hlen hL hp hn (by omega) hrp
    have hchNg : children (TRIO.gexp M r L 0 0 n) j' =
        children M j' ++ (List.range (n - 1)).map (fun k => r + (k + 1) * L) :=
      children_g0 hlen hL hp hn hg
    have hcopyge : ∀ j ∈ (List.range (n - 1)).map (fun k => r + (k + 1) * L), r + L ≤ j := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      omega
    have hpreL : ∀ d ∈ Lb, ∀ e ∈ children (TRIO.gexp M r L 0 0 n) d, e < r ∧ σ.o e = ρ.o e := by
      intro d hd e he
      have hdj := hLj d hd
      have hdg : par M 0 r ≠ some d := fun h =>
        (hLnd d hd r (mem_children_iff.mpr ⟨by omega, h⟩)).2 hDr
      have he' : e ∈ children M d := by
        have h := children_pre0 hlen hL hp hn (show d < r by omega) hdg
        rw [← h]; exact he
      have her := children_lt_r hlen hL hp (show d < r by omega) hdg he'
      exact ⟨her, (K.offD e her).1 (hLnd d hd e he').2⟩
    have hpreK : ∀ e ∈ children M j', e < r → σ.o e = ρ.o e := by
      intro e he her
      have heK : e ∈ Kb := by
        rw [hchj] at he
        rcases List.mem_append.mp he with h | h
        · exact h
        · simp at h; omega
      exact (K.offD e her).1 (hKnd e heK)
    have htake : (TRIO.gexp M r L 0 0 n).take (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
    have hmono : bumpW ((TRIO.gexp M r L 0 0 n).take (r + L)) (drop1 M (r + L) rk) pp ≤
          bumpW (TRIO.gexp M r L 0 0 n) σ pp ∧
        isOT (bumpW ((TRIO.gexp M r L 0 0 n).take (r + L)) (drop1 M (r + L) rk) pp) = true ∧
        isOT (bumpW (TRIO.gexp M r L 0 0 n) σ pp) = true := by
      apply bumpW_prefix_le_full (show pp < r + L by omega)
      · intro j hj hjx hb e he hex
        rw [hchNp, hch] at hj
        rcases List.mem_append.mp hj with hjL | hjg
        · obtain ⟨her, heq⟩ := hpreL j hjL e he
          rw [heq]; exact (hdrop e (by omega)).1.le
        · simp only [List.mem_singleton] at hjg
          rw [hjg, hchNg] at he
          rcases List.mem_append.mp he with heM | hec
          · by_cases her : e < r
            · rw [hpreK e heM her]; exact (hdrop e (by omega)).1.le
            · have heq : e = r := by have := children_g_le hlen hL hp hg heM; omega
              rw [heq]
              have h0 := K.σmid 0 (by omega)
              simp only [Nat.zero_mul, Nat.add_zero] at h0
              rw [h0]; exact K.le
          · have := hcopyge e hec; omega
      · intro j hj hjx hb e he hex
        exact K.GT.ot_o e (by rw [List.length_take]; omega)
      · intro j hj hb e he
        have heN := (mem_children he).2
        rw [hchNp, hch] at hj
        rcases List.mem_append.mp hj with hjL | hjg
        · obtain ⟨her, heq⟩ := hpreL j hjL e he
          rw [heq]; exact I.good.ot_o e (by omega)
        · simp only [List.mem_singleton] at hjg
          by_cases her : e < r
          · have heM : e ∈ children M j' := by
              rw [hjg, hchNg] at he
              rcases List.mem_append.mp he with h | h
              · exact h
              · have := hcopyge e h; omega
            rw [hpreK e heM her]; exact I.good.ot_o e (by omega)
          · exact hOTc e (by omega) heN
    rw [htake] at hmono
    refine ⟨hmono.1, ?_⟩
    -- the forms of `v(pp)` in `M.take x` and in `N`
    have hpx : pp < r + L := by omega
    have hpT : pp < (M.take (r + L)).length := by rw [List.length_take]; omega
    have hpN : pp < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
    have hRk1 : Rk (M.take (r + L)) rk :=
      rk_take (by omega) I.rank (hcnt_t1 hlen I.r0p I.z2 I.sd I.z1 I.uat)
    have hVot : isOT (vOpt ρ (par M 1 pp)) = true := by
      cases hpp : par M 1 pp with
      | none => rfl
      | some m => exact I.good.ot_v m (by have := par_lt M 1 pp m hpp; omega)
    have hVT : vOpt (drop1 M (r + L) rk) (par (M.take (r + L)) 1 pp) = vOpt ρ (par M 1 pp) :=
      vOpt_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good K.C1 hRk1 hpx
    have hVN : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 pp) = vOpt ρ (par M 1 pp) := by
      rw [par1_pre0 hlen hL hp hn (by omega)]
      cases hpp : par M 1 pp with
      | none => rfl
      | some m =>
        have := par_lt M 1 pp m hpp
        exact (K.offD m (by omega)).2 (hpnd m hpp)
    have evT : (drop1 M (r + L) rk).v pp =
        add (vOpt ρ (par M 1 pp)) (bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp) := by
      have h := (K.C1 pp hpT).2
      unfold vRhs at h
      rw [entry_take M 1 hpx, entry_take M 2 hpx, if_neg h1, if_neg h2, hVT] at h
      change (drop1 M (r + L) rk).v pp =
        sf (add (vOpt ρ (par M 1 pp)) (bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp)) at h
      rw [sf_ot (isOT_add hVot hmono.2.1)] at h
      exact h
    have evN : σ.v pp = add (vOpt ρ (par M 1 pp)) (bumpW (TRIO.gexp M r L 0 0 n) σ pp) := by
      have h := (hCN pp hpN).2
      unfold vRhs at h
      rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg h2, hVN] at h
      change σ.v pp = sf (add (vOpt ρ (par M 1 pp)) (bumpW (TRIO.gexp M r L 0 0 n) σ pp)) at h
      rw [sf_ot (isOT_add hVot hmono.2.2)] at h
      exact h
    rw [evT, evN]
    exact add_le_add_left _ hmono.1



/-- **`W_T(g) ≤ W_N(g)` at the seed column of S2.** -/
theorem t0_mono_seedG {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) g ≤ bumpW (TRIO.gexp M r L 0 0 n) σ g :=
  fun g hg hjb h1 h2 => (t0_mono_seedG_full I D hlen hL hp he1 hn2 hCN g hg hjb h1 h2).1

/-- **`W_T(pp) ≤ W_N(pp)` at the seed column of S3.** -/
theorem t0_mono_seedP {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp ≤ bumpW (TRIO.gexp M r L 0 0 n) σ pp :=
  fun g hg pp hpg h1 h2 hjb => (t0_mono_seedP_full I D hlen hL hp he1 hn2 hCN g hg pp hpg h1 h2 hjb).1



/-! ## 種の列の吸収 -/

/-- **Residual: the absorption at the seed column of S2 where the drop side fails** (`r` the bump child of `g`):
if the drop-side absorption at `g` fails, still `AbsAt M M[n] g`. -/
def T0SeedAbsGW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      ¬ AbsDropAt M (r + L) ρ τ g → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g

/-- **Residual: the absorption at the seed column of S3 where the drop side fails** (`g` the bump child of `pp`). -/
def T0SeedAbsPW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp → ¬ AbsDropAt M (r + L) ρ τ pp → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ pp

/-- **Residual: S2 in the exceptional cases**: a child `k < x` of `r` changes weakly in `M.take x`
(`o_τ(k) ≠ o_ρ(k)` and not `v_τ(k) ⊴ v_ρ(k)`), or the drop-side absorption at `g` fails. -/
def T0SeedS2R (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      ((∃ k ∈ children M r, k < r + L ∧ τ.o k ≠ ρ.o k ∧ ¬ LhdE (τ.v k) (ρ.v k)) ∨
        ¬ AbsDropAt M (r + L) ρ τ g) → Lhd z (σ.v g) (ρ.v g)

/-- **Residual: S3 in the exceptional cases**: the drop at `r` is weak (not `o_τ(r) ◁ o_ρ(r)`), or the drop-side
absorption at `pp` fails. -/
def T0SeedS3R (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      (¬ Lhd z (τ.o r) (ρ.o r) ∨ ¬ AbsDropAt M (r + L) ρ τ pp) → Lhd z (σ.v pp) (ρ.v pp)

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
  (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
  (he1 : entry M 1 (r + L) = 0)
include C hlen hL hp he1

/-- **`T0SeedAbsG`** from the residual where the drop side fails (the rest by the monotonicity at `g`). -/
theorem t0SeedAbsG_of_W (hd : T0SeedAbsGW M ρ r L) : T0SeedAbsG M ρ r L := by
  intro n hn σ hCN g hg hjb h1 h2
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) g
  · exact absAt_of_drop_mono hA
      (t0_mono_seedG (coreC C.S C.I) (t0DropF2_step C hlen hL hp he1) hlen hL hp he1 hn hCN g hg hjb h1 h2)
  · exact hd _ I1.cons n hn σ hCN g hg hjb h1 h2 hA

/-- **`T0SeedAbsP`** from the residual where the drop side fails (the rest by the monotonicity at `pp`). -/
theorem t0SeedAbsP_of_W (hd : T0SeedAbsPW M ρ r L) : T0SeedAbsP M ρ r L := by
  intro n hn σ hCN g hg pp hpg h1 h2 hjb
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) pp
  · exact absAt_of_drop_mono hA
      (t0_mono_seedP (coreC C.S C.I) (t0DropF2_step C hlen hL hp he1) hlen hL hp he1 hn hCN g hg pp hpg h1 h2
        hjb)
  · exact hd _ I1.cons n hn σ hCN g hg pp hpg h1 h2 hjb hA

/-- **S2 at a step** from the drop inputs and S2 in the exceptional cases. -/
theorem t0SeedS2_of_R (R : DropInputsV3 M ρ rk) (h : T0SeedS2R M ρ r L) : T0SeedS2 M ρ r L := by
  intro n hn2 σ hCN g hg hjb h1 h2
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hw : (∃ k ∈ children M r, k < r + L ∧ (drop1 M (r + L) rk).o k ≠ ρ.o k ∧
      ¬ LhdE ((drop1 M (r + L) rk).v k) (ρ.v k)) ∨ ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) g
  · exact h _ I1.cons n hn2 σ hCN g hg hjb h1 h2 hw
  · have hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) g := by
      by_contra h'; exact hw (Or.inr h')
    have IC := coreC C.S C.I
    have hDC := t0DropF2_step C hlen hL hp he1
    have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
    have hsum : T0S2Sum M ρ r L := t0S2Sum_of_W C hlen hL hp he1 R (fun τ hτ g' hg' hjb' h1' h2' hex => by
      exfalso
      obtain ⟨k, hk, hkx, hne, hnl⟩ := hex
      have hag := agree_of_cons I1.cons hτ I1.rank
      have hko := (hag k (by rw [hlT]; exact hkx)).1
      have hkv := (hag k (by rw [hlT]; exact hkx)).2
      exact hw (Or.inl ⟨k, hk, hkx, by rw [hko]; exact hne, by rw [hkv]; exact hnl⟩))
    exact t0_S2_sum2 IC hDC hlen hL hp he1 (hsum _ I1.cons g hg hjb h1 h2) hn2 hCN
      (fun g' hg' hjb' h1' h2' => by
        have hgg : g' = g := Option.some.inj (hg'.symm.trans hg)
        rw [hgg]
        exact absAt_of_drop_mono hA (t0_mono_seedG IC hDC hlen hL hp he1 hn2 hCN g hg hjb h1 h2))
      g hg hjb h1 h2

/-- **S3 at a step** from S3 in the exceptional cases. -/
theorem t0SeedS3_of_R (h : T0SeedS3R M ρ r L) : T0SeedS3 M ρ r L := by
  intro n hn2 σ hCN g hg pp hpg h1 h2 hjb
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hw : ¬ Lhd z ((drop1 M (r + L) rk).o r) (ρ.o r) ∨
      ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) pp
  · exact h _ I1.cons n hn2 σ hCN g hg pp hpg h1 h2 hjb hw
  · have hl : Lhd z ((drop1 M (r + L) rk).o r) (ρ.o r) := by
      by_contra h'; exact hw (Or.inl h')
    have hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) pp := by
      by_contra h'; exact hw (Or.inr h')
    have IC := coreC C.S C.I
    have hDC := t0DropF2_step C hlen hL hp he1
    have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
    obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp (by omega) C.S.r0p C.S.z2 C.S.sibDec C.S.z1c C.S.uat C.S.uab he1
      (C.S.r12 _ he1) hn2 C.I.cons C.I.good
    have hsum : Lhd z (app (omid M r L ρ) ((drop1 M (r + L) rk).o r)) (ρ.o r) := by
      rw [hom, hor]; rw [hor] at hl
      exact lhd_sum_of_lhd hl (by rw [← hom]; exact K.le)
    exact t0_S3_sum2 IC hDC hlen hL hp he1 hsum hn2 hCN
      (fun g' hg' pp' hpg' h1' h2' hjb' => by
        have hgg : g' = g := Option.some.inj (hg'.symm.trans hg)
        rw [hgg] at hpg'
        have hpp : pp' = pp := Option.some.inj (hpg'.symm.trans hpg)
        rw [hpp]
        exact absAt_of_drop_mono hA (t0_mono_seedP IC hDC hlen hL hp he1 hn2 hCN g hg pp hpg h1 h2 hjb))
      g hg pp hpg h1 h2 hjb

end

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the drop inputs and S2, S3 in their exceptional
cases only. -/
theorem hSeeds_of_R (hDI : HDropInputsV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R M ρ r L)) (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_S2_S3
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS2_of_R C hlen hL hp he1
      (hDI M ρ rk C.std C.ne (by omega) C.I) (h2 M ρ rk C r L hlen hL hp he1))
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS3_of_R C hlen hL hp he1 (h3 M ρ rk C r L hlen hL hp he1))

/-- **`hSeeds` by the finer route**: the sum-level facts in the weak cases and the absorption at the seed columns
where the drop side fails. -/
theorem hSeeds_of_weak (hDI : HDropInputsV3)
    (h2w : T0AtV3 (fun M ρ r L => T0S2SumW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsGW M ρ r L))
    (h3s : T0AtV3 (fun M ρ r L => T0S3Sum M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsPW M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_sumsW hDI h2w
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedAbsG_of_W C hlen hL hp he1 (h2a M ρ rk C r L hlen hL hp he1))
    h3s
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedAbsP_of_W C hlen hL hp he1 (h3a M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.bumpW_prefix_le
#print axioms Ytosk.AT0.t0_mono_seedG_full
#print axioms Ytosk.AT0.t0_mono_seedP_full
#print axioms Ytosk.AT0.hSeeds_of_R
#print axioms Ytosk.AT0.hSeeds_of_weak

