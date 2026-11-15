/-
**The node S1 of the `t = 0` seeds at every step, from the drop conclusion with `PV2`（2026-11-15、agents/…/t0-seeds）。**

`T0SeedsN` の S1（`r` が `g = P_0(r)` の数える子のとき、`o_N(g) = ψ_{v(g)}(X′)` は標準形、`ψ_{v(g)}(X′) ◁ ψ_{v(g)}(X) = o_M(g)`、
すべての `U` で `RClaimU U ρ σ g`）を、帰納法の段の文脈 `StepCtx3 M ρ rk` だけから証明する（`t0_S1_step`）。
未証明の補題は使わない: 落とす補題の結論 `DropV3`（`PO`・`PV2`）と 1 列落としの `Inv3V3` は `StepCtx3` の欄。

- 旧の証明 `t0_S1N_cnt`（V3T0BadNode）は `PV`（成分の条件 `WCS`: `g < Ω_1`）を使っていた。今の落とす補題の結論は
  `PV2`（`WCS2`: `g ≤ ψ_{w′}(0)`）。`WCS2` で通るように写した: `weak_seed2`・`t0_S1AW_node2`（`v(r) ≤ v(g)` の弱い葉）、
  `s1_core_weakG2`・`weak_seed_hiG2`・`t0_S1AW_nodeHi2`（`v(r) > v(g)` の弱い葉）。成分は `w′` より小さい項なので
  `g ≤ ψ_{w′}(0)` から `g < ψ_{w′}(0)` が出る（`comp_lt_psi`）。
- `t0NCtx2`: `N = M[n]` の任意の評価 `σ` の文脈 `T0NCtx`（V3T0BadSeed）を `T0DropF2` から（`t0NCtx_of` の写し）。
- `t0_S1_core`: `Inv3C`・`T0DropF2` から S1（`t0_S1N_cnt` の写し、数える最初の写しの根は `counted_first0G`）。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/gen/gen_s1.py
-/
import Ytosk.V3T0CarrierV3
import Ytosk.V3T0BadS2
import Ytosk.V3T0BadCnt
import Ytosk.WfDrL4

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.T0ArgB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A component of `w` is not `ψ_w(0)` (it is smaller in size). -/
theorem comp_ne_psi {u w g : T} (hg : g ∈ comps u w) : g ≠ psi w z z := by
  intro h
  have h1 := size_comps hg
  have h2 := size_sub_lt w z z
  rw [h] at h1
  omega

/-- A component of `w` below or equal to `ψ_w(0)` is strictly below it. -/
theorem comp_lt_psi {u w g : T} (hg : g ∈ comps u w) (h : g ≤ psi w z z) : g < psi w z z :=
  lt_of_le_of_ne h (comp_ne_psi hg)


/-- The exact weak seed conclusion needed at the parent g. Argument Lhd is
not asserted: it is false on some generated tuples satisfying these premises. -/
theorem weak_seed2 {a B v Y0 w' : T} {m : Nat} (hm : 1 ≤ m)
    (hOld : isOT (psi a (spArg a B (psi v (app Y0 one) z)) z) = true)
    (hX : isOT (psi v (app Y0 one) z) = true) (hO : isOT (psi v Y0 z) = true)
    (hBX : ∀ q ∈ summands B, psi v (app Y0 one) z ≤ q)
    (hW : WkVA w' v) (hWC : WCS2 a w') (hc' : isOT (psi w' z z) = true)
    (hva : v ≤ a) :
    let X := spArg a B (psi v (app Y0 one) z)
    let X' := spArg a (spArg a B (mulT (psi v Y0 z) m)) (psi w' z z)
    isOT (psi a X' z) = true ∧ Lhd z (psi a X' z) (psi a X z) ∧
      (split X' (psi (succ a) z z)).1 = (split X (psi (succ a) z z)).1 ∧
      (split X' (psi (succ a) z z)).2 ≠ z := by
  dsimp only
  set B' := spArg a B (mulT (psi v Y0 z) m) with hB'
  have hwa : w' < a := lt_of_lt_of_le hW.1 hva
  have hOX : psi v Y0 z < psi v (app Y0 one) z :=
    psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl,lt_app_one Y0⟩)
  have hB'O : ∀ q ∈ summands B', psi v Y0 z ≤ q :=
    spArg_summands_ge ⟨v,Y0,rfl⟩ _ B (isOT_mulT hO ⟨_,_,rfl⟩ m)
      (fun q hq => by rw [summands_mulT ⟨_,_,rfl⟩ m q hq])
      (fun q hq => le_trans (le_of_lt hOX) (hBX q hq))
  have hleafO : psi w' z z < psi v Y0 z := psi_lt_psi_z_iff.mpr (Or.inl hW.1)
  have hB'leaf : ∀ q ∈ summands B', psi w' z z ≤ q :=
    fun q hq => le_trans (le_of_lt hleafO) (hB'O q hq)
  have hnew : spArg a B' (psi w' z z) = app B' (psi w' z z) := by
    rw [spArg_single,step_leaf]
    exact add_eq_app_of_ge ⟨w',z,rfl⟩ B' hB'leaf
  have hmid := copies_ot hm hOld hX hO hBX
  change isOT (psi a B' z) = true at hmid
  have harg := isOT_app_of (isOT_arg hmid) hc' hB'leaf
  have hot : isOT (psi a (spArg a B' (psi w' z z)) z) = true := by
    rw [hnew,isOT_psi_iff]
    refine ⟨isOT_sub hmid,harg,rfl,z_le _,?_⟩
    intro g hg
    rw [comps_app] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact lt_of_lt_of_le (comps_lt hmid g hg) (le_app_self _ _)
    · simp only [comps, if_pos (show lt w' a = true from hwa), List.append_nil, List.not_mem_nil] at hg
  have hlow : (split (spArg a B' (psi w' z z)) (psi (succ a) z z)).2 ≠ z := by
    rw [hnew]
    exact lo_ne_of_low_change (by simp) (by
      change psi w' z z < psi (succ a) z z
      exact psi_lt_psi_z_iff.mpr (Or.inl (lt_trans hwa (lt_succ_self a))))
  have hcls := s1_core_cls hm hX hO hBX ⟨hc',w',z,rfl⟩ (le_of_lt hleafO)
    (by intro s y h hs; simp only [psi.injEq] at h; exact h.2.1.symm)
    (by intro s y h hs hn; exact False.elim (hn (psi_lt_psi_z_iff.mpr
      (Or.inl (lt_of_le_of_lt hva (lt_succ_self a))))))
  change ClsNode a (spArg a B' (psi w' z z)) _ at hcls
  have hhi : (split (spArg a B' (psi w' z z)) (psi (succ a) z z)).1 =
      (split (spArg a B (psi v (app Y0 one) z)) (psi (succ a) z z)).1 := by
    rcases hcls with h | h | h
    · exact h.1
    · exact False.elim (hlow h.1)
    · have hz := split_snd_z_of_ge (split_fst_ge (psi (succ a) z z)
          (spArg a B (psi v (app Y0 one) z)))
      rw [← h] at hz
      exact False.elim (hlow hz)
  exact ⟨hot,s1_core_weak2 hm hOld hX hO hBX hW hWC hc',hhi,hlow⟩

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

theorem t0_S1AW_node2 {g : Nat} (hg : par M 0 r = some g) {ρ' : Valn} (hcnt : Counted M g r)
    (hσG : ∀ c, c < r → ¬ DepX M (r + L) true c → σ.o c = ρ.o c)
    (hσvg : σ.v g = ρ.v g)
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ)
    (hσlast : σ.o (r + (n - 1) * L) = ρ'.o r)
    (hLast : Counted (TRIO.gexp M r L 0 0 n) g (r + (n - 1) * L))
    (hw : ∃ w', ρ'.o r = psi w' z z ∧ WkVA w' (ρ.v r) ∧ WCS2 (ρ.v g) w' ∧ isOT (psi w' z z) = true)
    (hy' : ∀ s' y', ρ'.o r = psi s' y' z → s' ≠ ρ.v r → y' = z)
    (hC1 : Cons (M.take (r + L)) ρ') (hGT : Good3 (M.take (r + L)) ρ')
    (hrN : Counted (TRIO.gexp M r L 0 0 n) g r)
    (hva : ρ.v r ≤ ρ.v g) :
    ∃ X X', ρ.o g = psi (ρ.v g) X z ∧ σ.o g = psi (ρ.v g) X' z ∧
      isOT (psi (ρ.v g) X' z) = true ∧ Lhd z (psi (ρ.v g) X' z) (psi (ρ.v g) X z) ∧
      ∀ U : T → Prop, RClaimU U ρ σ g := by
  have hx : r + L + 1 = M.length := hlen
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hgr : g < r := par_lt M 0 r g hg
  have hgM : g < M.length := by omega
  have hgN : g < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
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
    apply hσG d hdr
    intro hD
    exact p1_dep hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hdM hrg hdr hD hcnt
  have hLcv : Lc.map σ.o = Lc.map ρ.o := List.map_congr_left hσLc
  -- the values
  obtain ⟨hsM, hpM⟩ := cl_vals hC hG hgM
  have hsO0 : Single (omid M r L ρ) :=
    ⟨isOT_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN, by
      rw [(o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG).2]; exact ⟨_, _, rfl⟩⟩
  have hsLr : Single (ρ'.o r) := single_o hC1 hGT (by rw [List.length_take]; omega)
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
  have hpN : (Lc.map ρ.o ++ List.replicate Cm.length (omid M r L ρ) ++ [ρ'.o r]).Pairwise
      (fun a b => b ≤ a) := by
    have hOr : omid M r L ρ < ρ.o r := by
      rw [hom, hor]; exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_app_one _⟩)
    have hlo : ρ'.o r ≤ omid M r L ρ := by
      obtain ⟨w', hw', hWk, _, _⟩ := hw
      rw [hw', hom]; exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl hWk.1))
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
  set Y0 := spArg (ρ.v r) z (sumN (((children M r).filter (fun c => decide (c < r + L))).map
    (cnt M ρ r))) with hY0
  set v := ρ.v r with hv
  set a := ρ.v g with ha
  set Lv := Lc.map ρ.o with hLv
  set m := Cm.length with hm
  have hOv : omid M r L ρ = psi v Y0 z := hom
  -- the sums
  have hsO : Single (omid M r L ρ) := by
    exact hsO0
  have hsumN : sumN (Lv ++ List.replicate m (omid M r L ρ) ++ [ρ'.o r]) =
      app (app (sumN Lv) (mulT (omid M r L ρ) m)) (ρ'.o r) := by
    have hp1 := List.pairwise_append.mp hpN
    rw [sumN_append_dec hsN hpN, sumN_append_dec (fun t ht => hsN t (List.mem_append_left _ ht)) hp1.1,
      sumN_replicate hsO m, sumN_singleton (hsN _ (by simp))]
  have hsumM : sumN (Lv ++ [ρ.o r]) = app (sumN Lv) (ρ.o r) := by
    rw [sumN_append_dec hsM hpM, sumN_singleton (hsM _ (by simp))]
  have hoN : σ.o g = psi a (spArg a (spArg a (spArg a z (sumN Lv)) (mulT (omid M r L ρ) m))
      (ρ'.o r)) z := by
    rw [o_cl_loc hCN hgN (by rw [hσvg]; exact hG.ot_v g hgM) hsCL hpN0, hclN]
    simp only [List.map_append, List.map_singleton]
    rw [hLcv, hCmv, hσlast, hsumN, spArg_app, spArg_app, hσvg]
  have hoM : ρ.o g = psi a (spArg a (spArg a z (sumN Lv)) (ρ.o r)) z := by
    rw [o_cl_eq hC hG hgM, hclM]
    simp only [List.map_append, List.map_singleton]
    rw [hsumM, spArg_app]
  have hLs := sumN_dec Lv (fun t ht => hsM t (List.mem_append_left _ ht)) (List.pairwise_append.mp hpM).1
  have hm1' : (∃ k, k + 1 < n ∧ Counted (TRIO.gexp M r L 0 0 n) g (r + k * L)) → 1 ≤ m := by
    rintro ⟨k, hk, hkc⟩
    have : r + k * L ∈ Cm := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
      by simpa using hkc⟩
    rw [hm]; exact List.length_pos_of_mem this
  have hXot : isOT (ρ.o r) = true := hG.ot_o r (by omega)
  rw [hor] at hoM hXot
  have hOld : isOT (psi a (spArg a (spArg a z (sumN Lv)) (psi v (app Y0 one) z)) z) = true := by
    rw [← hoM]; exact hG.ot_o g hgM
  have hBXs : ∀ q ∈ summands (spArg a z (sumN Lv)), psi v (app Y0 one) z ≤ q := by
    apply spArg_summands_ge ⟨v, _, rfl⟩ (sumN Lv) z hLs.1
    · rw [hLs.2]; intro q hq
      have := (List.pairwise_append.mp hpM).2.2 q hq (ρ.o r) (by simp)
      rwa [hor] at this
    · simp [summands]
  have hO0 : isOT (psi v Y0 z) = true := by rw [← hOv]; exact hsO.1
  have hOT' : isOT (spArg a (spArg a (spArg a z (sumN Lv)) (mulT (psi v Y0 z) m)) (ρ'.o r)) = true :=
    isOT_spArg a _ _ (isOT_spArg a _ _ (isOT_spArg a _ _ rfl hLs.1) (isOT_mulT hO0 ⟨_, _, rfl⟩ m)) hsLr.1
  have hm : 1 ≤ m := hm1' ⟨0, by omega, by simpa using hrN⟩
  have hX'O : ρ'.o r ≤ psi v Y0 z := by
    have hp1 := List.pairwise_append.mp hpN
    rw [← hOv]
    exact hp1.2.2 (omid M r L ρ) (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
      (ρ'.o r) (by simp)
  have hoN' : σ.o g = psi a (spArg a (spArg a (spArg a z (sumN Lv)) (mulT (psi v Y0 z) m)) (ρ'.o r)) z := by
    rw [hoN, hOv]
  obtain ⟨w',hw',hWk,hWC,hcw⟩ := hw
  have hweak := weak_seed2 hm hOld hXot hO0 hBXs hWk hWC hcw hva
  rw [← hw'] at hweak
  refine ⟨_,_,hoM,hoN',hweak.1,hweak.2.1,?_⟩
  intro U
  exact rclaim_of_same_high hoM hoN' hOld hweak.1 hweak.2.1 hweak.2.2.1

end

/-- **`s1_core_weak` for any `m`.** -/
theorem s1_core_weakG2 {a B v Y0 w' : T} {m : Nat}
    (hm : 1 ≤ m ∨ ¬ (lt B (app Y0 one) = true ∧ lt (psi a z z) (psi v (app Y0 one) z) = true))
    (hOld : isOT (psi a (spArg a B (psi v (app Y0 one) z)) z) = true)
    (hX : isOT (psi v (app Y0 one) z) = true) (hO : isOT (psi v Y0 z) = true)
    (hBX : ∀ q ∈ summands B, psi v (app Y0 one) z ≤ q)
    (hW : WkVA w' v) (hWC : WCS2 a w') (hc' : isOT (psi w' z z) = true) :
    Lhd z (psi a (spArg a (spArg a B (mulT (psi v Y0 z) m)) (psi w' z z)) z)
      (psi a (spArg a B (psi v (app Y0 one) z)) z) := by
  by_cases h1 : 1 ≤ m
  · exact s1_core_weak2 h1 hOld hX hO hBX hW hWC hc'
  have hl0 := copies_lhd_argG hm hOld hX hO hBX
  obtain rfl : m = 0 := by omega
  set O := psi v Y0 z with hOdef
  set F := spArg a B (psi v (app Y0 one) z) with hF
  set B' := spArg a B (mulT O 0) with hB'
  have hOX : O < psi v (app Y0 one) z := psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_app_one Y0⟩)
  have hB'O : ∀ q ∈ summands B', O ≤ q :=
    spArg_summands_ge ⟨v, Y0, rfl⟩ (mulT O 0) B (isOT_mulT hO ⟨_, _, rfl⟩ 0)
      (fun q hq => by rw [summands_mulT ⟨_, _, rfl⟩ 0 q hq])
      (fun q hq => le_trans (le_of_lt hOX) (hBX q hq))
  have hX'O : psi w' z z < O := psi_lt_psi_z_iff.mpr (Or.inl hW.1)
  have hB'X : ∀ q ∈ summands B', psi w' z z ≤ q := fun q hq => le_trans (le_of_lt hX'O) (hB'O q hq)
  have hl : Lhd z (psi a B' z) (psi a F z) := lhd_psi a hl0
  have hlf1 : Lhd z (psi a (spArg a B (mulT O (0 + 1))) z) (psi a F z) :=
    lhd_psi a (copies_lhd_arg (le_refl 1) hOld hX hO hBX)
  have hMid : spArg a B (mulT O (0 + 1)) = step a B' v Y0 z := by
    rw [mulT_succ', spArg_app, hOdef, spArg_single]
  have hlt1 : app B' (psi w' z z) < step a B' v Y0 z := leaf_lt_step hO hB'O hX'O
  have hlt2 : step a B' v Y0 z < F := by
    have h := hlf1.1
    rw [hMid] at h
    rcases psi_lt_psi_z_iff.mp h with h' | ⟨_, h'⟩
    · exact absurd h' (lt_irrefl' _)
    · exact h'
  have hsp : spArg a B' (psi w' z z) = app B' (psi w' z z) := by
    rw [spArg_single, step_leaf]; exact add_eq_app_of_ge ⟨w', z, rfl⟩ B' hB'X
  rw [hsp]
  exact lhd_weak_childA hl (by simp)
    (fun u hu g hg => (self_small_weakA2 hWC u hu g hg).imp
      (fun h => le_trans h (le_app_of_ge B' hB'X)) id) (lt_trans hlt1 hlt2)

/-- **`weak_seed_hi` for any `m`.** -/
theorem weak_seed_hiG2 {a B v Y0 w' : T} {m : Nat}
    (hm : 1 ≤ m ∨ ¬ (lt B (app Y0 one) = true ∧ lt (psi a z z) (psi v (app Y0 one) z) = true))
    (hBot : isOT B = true)
    (hOld : isOT (psi a (spArg a B (psi v (app Y0 one) z)) z) = true)
    (hX : isOT (psi v (app Y0 one) z) = true) (hO : isOT (psi v Y0 z) = true)
    (hBX : ∀ q ∈ summands B, psi v (app Y0 one) z ≤ q)
    (hW : WkVA w' v) (hWC : WCS2 a w') (hc' : isOT (psi w' z z) = true) (haw : succ a ≤ w') :
    isOT (psi a (spArg a (spArg a B (mulT (psi v Y0 z) m)) (psi w' z z)) z) = true ∧
      Lhd z (psi a (spArg a (spArg a B (mulT (psi v Y0 z) m)) (psi w' z z)) z)
        (psi a (spArg a B (psi v (app Y0 one) z)) z) ∧
      ∀ (U : T → Prop) (ρ σ : Valn) (i : Nat), ρ.o i = psi a (spArg a B (psi v (app Y0 one) z)) z →
        σ.o i = psi a (spArg a (spArg a B (mulT (psi v Y0 z) m)) (psi w' z z)) z → RClaimU U ρ σ i := by
  have hlhd := s1_core_weakG2 hm hOld hX hO hBX hW hWC hc'
  set O := psi v Y0 z with hOdef
  set B' := spArg a B (mulT O m) with hB'
  set X := spArg a B (psi v (app Y0 one) z) with hXdef
  have hOX : O < psi v (app Y0 one) z := psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_app_one Y0⟩)
  have hB'O : ∀ q ∈ summands B', O ≤ q :=
    spArg_summands_ge ⟨v, Y0, rfl⟩ _ B (isOT_mulT hO ⟨_, _, rfl⟩ m)
      (fun q hq => by rw [summands_mulT ⟨_, _, rfl⟩ m q hq])
      (fun q hq => le_trans (le_of_lt hOX) (hBX q hq))
  have hleafO : psi w' z z < O := psi_lt_psi_z_iff.mpr (Or.inl hW.1)
  have hB'leaf : ∀ q ∈ summands B', psi w' z z ≤ q := fun q hq => le_trans (le_of_lt hleafO) (hB'O q hq)
  have hnew : spArg a B' (psi w' z z) = app B' (psi w' z z) := by
    rw [spArg_single, step_leaf]; exact add_eq_app_of_ge ⟨w', z, rfl⟩ B' hB'leaf
  have hmid := copies_otG hm hBot hOld hX hO hBX
  change isOT (psi a B' z) = true at hmid
  have harg := isOT_app_of (isOT_arg hmid) hc' hB'leaf
  have haot : isOT a = true := isOT_sub hOld
  have hθw : psi (succ a) z z ≤ psi w' z z := psi_le_psi_z haw
  have hX'w : psi w' z z ≤ app B' (psi w' z z) := le_app_of_ge B' hB'leaf
  have hone : psi one z z ≤ psi (succ a) z z :=
    psi_le_psi_z (one_le_of_ne_z (fun h => T.not_lt_z a (h ▸ lt_succ_self a)))
  have hOm1 : Om one ≤ app B' (psi w' z z) := le_trans hone (le_trans hθw hX'w)
  have haθ : psi a z z < psi (succ a) z z := psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_self a))
  have haw' : a < w' := lt_of_lt_of_le (lt_succ_self a) haw
  have hX'pos : z < app B' (psi w' z z) := lt_of_lt_of_le (T.z_lt_psi _ _ _) hX'w
  have hcz : ∀ u, comps u z = [] := fun _ => rfl
  have hot : isOT (psi a (app B' (psi w' z z)) z) = true := by
    rw [isOT_psi_iff]
    refine ⟨haot, harg, rfl, z_le _, ?_⟩
    intro g hg
    rw [comps_app] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact lt_of_lt_of_le (comps_lt hmid g hg) (le_app_self _ _)
    · rw [comps_psi_z_of_ge (not_lt.mpr (le_of_lt haw')), hcz, List.nil_append] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hX'pos
      · rcases hWC a (fun h => lt_irrefl' _ (show a < a from h)) g hg with h | ⟨d, hd, _⟩
        · exact lt_of_lt_of_le (comp_lt_psi hg h) hX'w
        · rw [comps_self_nil haot] at hd; simp at hd
  refine ⟨by rw [hnew]; exact hot, hlhd, ?_⟩
  intro U ρ σ i hXi hX'i
  rw [hnew] at hX'i
  intro p y y' q hy hy' hpq hprem
  rw [hXi] at hy; rw [hX'i] at hy'
  simp only [psi.injEq] at hy hy'
  obtain ⟨rfl, rfl, -⟩ := hy
  obtain ⟨-, rfl, -⟩ := hy'
  have hXs : ∀ q ∈ summands X, psi v (app Y0 one) z ≤ q :=
    spArg_summands_ge ⟨v, app Y0 one, rfl⟩ (psi v (app Y0 one) z) B hX
      (fun q hq => by simp [summands] at hq; subst hq; exact le_refl _) hBX
  have hva : succ a ≤ v := le_trans haw (le_of_lt hW.1)
  have hloX : (split X (psi (succ a) z z)).2 = z :=
    split_snd_z_of_ge (fun q hq => not_lt.mpr (le_trans (psi_le_psi_z hva) (hXs q hq)))
  have hloX' : (split (app B' (psi w' z z)) (psi (succ a) z z)).2 = z := by
    apply split_snd_z_of_ge
    intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact not_lt.mpr (le_trans hθw (hB'leaf q hq))
    · simp [summands] at hq; subst hq; exact not_lt.mpr hθw
  have hHX := H_of_lo_z hOld hloX
  have hHX' := H_of_lo_z hot hloX'
  rw [hHX, hHX']
  have hR0 : RelRU U q B' X := by
    have := relR_prefix_lhdU (U := U) (q := q) (P := z) (copies_lhd_argG hm hOld hX hO hBX)
    simpa [app] using this
  apply relR_of_subU hR0 (le_app_self _ _)
  intro u hU hu g hg
  have hua : ¬ lt a u = true := fun h => hu (lt_of_le_of_lt (not_lt.mp hpq) (show a < u from h))
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact Or.inr (Or.inl hg)
  · rw [comps_psi_z_of_ge (fun h => hua (lt_trans haw' h)), hcz, List.nil_append] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Or.inl hX'pos
    · rcases hWC u hua g hg with h | ⟨d, hd, hgd⟩
      · exact Or.inl (lt_of_lt_of_le (comp_lt_psi hg h) hX'w)
      · rcases hprem u hU hu d hd with h | h | ⟨d', hd', hdd'⟩
        · exact Or.inl (lt_of_le_of_lt (le_trans hgd h) (lt_of_lt_of_le haθ (le_trans hθw hX'w)))
        · rw [hHX'] at h; exact Or.inl (lt_of_le_of_lt hgd h)
        · exact Or.inr (Or.inr ⟨d', hd', le_trans hgd hdd'⟩)

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **The weak seed node when `v(r) > v(g)`** (as `t0_S1AW_node`, with `weak_seed_hi`): the changed subscript `w′` of
the leaf stays at least `Ω_{v(g)+1}` (`hvch`, from `t0_shape3C`). -/
theorem t0_S1AW_nodeHi2 {g : Nat} (hg : par M 0 r = some g) {ρ' : Valn} (hcnt : Counted M g r)
    (hσG : ∀ c, c < r → ¬ DepX M (r + L) true c → σ.o c = ρ.o c)
    (hσvg : σ.v g = ρ.v g)
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ)
    (hσlast : σ.o (r + (n - 1) * L) = ρ'.o r)
    (hLast : Counted (TRIO.gexp M r L 0 0 n) g (r + (n - 1) * L))
    (hw : ∃ w', ρ'.o r = psi w' z z ∧ WkVA w' (ρ.v r) ∧ WCS2 (ρ.v g) w' ∧ isOT (psi w' z z) = true)
    (hy' : ∀ s' y', ρ'.o r = psi s' y' z → s' ≠ ρ.v r → y' = z)
    (hC1 : Cons (M.take (r + L)) ρ') (hGT : Good3 (M.take (r + L)) ρ')
    (hG0 : (∀ k, k + 1 < n → ¬ Counted (TRIO.gexp M r L 0 0 n) g (r + k * L)) →
      ∀ Lc0 : List Nat, CL M g = Lc0 ++ [r] → ∀ s y, ρ.o r = psi s y z →
        ¬ (lt (spArg (ρ.v g) z (sumN (Lc0.map ρ.o))) y = true ∧ lt (psi (ρ.v g) z z) (psi s y z) = true))
    (hav : ρ.v g < ρ.v r)
    (hvch : ∀ s' y', ρ'.o r = psi s' y' z → s' ≠ ρ.v r →
      ¬ psi (ρ.v r) z z < psi (succ (ρ.v g)) z z → ¬ psi s' z z < psi (succ (ρ.v g)) z z) :
    ∃ X X', ρ.o g = psi (ρ.v g) X z ∧ σ.o g = psi (ρ.v g) X' z ∧
      isOT (psi (ρ.v g) X' z) = true ∧ Lhd z (psi (ρ.v g) X' z) (psi (ρ.v g) X z) ∧
      ∀ U : T → Prop, RClaimU U ρ σ g := by
  have hx : r + L + 1 = M.length := hlen
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hgr : g < r := par_lt M 0 r g hg
  have hgM : g < M.length := by omega
  have hgN : g < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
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
    apply hσG d hdr
    intro hD
    exact p1_dep hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hdM hrg hdr hD hcnt
  have hLcv : Lc.map σ.o = Lc.map ρ.o := List.map_congr_left hσLc
  -- the values
  obtain ⟨hsM, hpM⟩ := cl_vals hC hG hgM
  have hsO0 : Single (omid M r L ρ) :=
    ⟨isOT_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN, by
      rw [(o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG).2]; exact ⟨_, _, rfl⟩⟩
  have hsLr : Single (ρ'.o r) := single_o hC1 hGT (by rw [List.length_take]; omega)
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
  have hpN : (Lc.map ρ.o ++ List.replicate Cm.length (omid M r L ρ) ++ [ρ'.o r]).Pairwise
      (fun a b => b ≤ a) := by
    have hOr : omid M r L ρ < ρ.o r := by
      rw [hom, hor]; exact psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, lt_app_one _⟩)
    have hlo : ρ'.o r ≤ omid M r L ρ := by
      obtain ⟨w', hw', hWk, _, _⟩ := hw
      rw [hw', hom]; exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl hWk.1))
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
  set Y0 := spArg (ρ.v r) z (sumN (((children M r).filter (fun c => decide (c < r + L))).map
    (cnt M ρ r))) with hY0
  set v := ρ.v r with hv
  set a := ρ.v g with ha
  set Lv := Lc.map ρ.o with hLv
  set m := Cm.length with hm
  have hOv : omid M r L ρ = psi v Y0 z := hom
  -- the sums
  have hsO : Single (omid M r L ρ) := by
    exact hsO0
  have hsumN : sumN (Lv ++ List.replicate m (omid M r L ρ) ++ [ρ'.o r]) =
      app (app (sumN Lv) (mulT (omid M r L ρ) m)) (ρ'.o r) := by
    have hp1 := List.pairwise_append.mp hpN
    rw [sumN_append_dec hsN hpN, sumN_append_dec (fun t ht => hsN t (List.mem_append_left _ ht)) hp1.1,
      sumN_replicate hsO m, sumN_singleton (hsN _ (by simp))]
  have hsumM : sumN (Lv ++ [ρ.o r]) = app (sumN Lv) (ρ.o r) := by
    rw [sumN_append_dec hsM hpM, sumN_singleton (hsM _ (by simp))]
  have hoN : σ.o g = psi a (spArg a (spArg a (spArg a z (sumN Lv)) (mulT (omid M r L ρ) m))
      (ρ'.o r)) z := by
    rw [o_cl_loc hCN hgN (by rw [hσvg]; exact hG.ot_v g hgM) hsCL hpN0, hclN]
    simp only [List.map_append, List.map_singleton]
    rw [hLcv, hCmv, hσlast, hsumN, spArg_app, spArg_app, hσvg]
  have hoM : ρ.o g = psi a (spArg a (spArg a z (sumN Lv)) (ρ.o r)) z := by
    rw [o_cl_eq hC hG hgM, hclM]
    simp only [List.map_append, List.map_singleton]
    rw [hsumM, spArg_app]
  have hLs := sumN_dec Lv (fun t ht => hsM t (List.mem_append_left _ ht)) (List.pairwise_append.mp hpM).1
  have hm1' : (∃ k, k + 1 < n ∧ Counted (TRIO.gexp M r L 0 0 n) g (r + k * L)) → 1 ≤ m := by
    rintro ⟨k, hk, hkc⟩
    have : r + k * L ∈ Cm := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
      by simpa using hkc⟩
    rw [hm]; exact List.length_pos_of_mem this
  have hXot : isOT (ρ.o r) = true := hG.ot_o r (by omega)
  rw [hor] at hoM hXot
  have hOld : isOT (psi a (spArg a (spArg a z (sumN Lv)) (psi v (app Y0 one) z)) z) = true := by
    rw [← hoM]; exact hG.ot_o g hgM
  have hBXs : ∀ q ∈ summands (spArg a z (sumN Lv)), psi v (app Y0 one) z ≤ q := by
    apply spArg_summands_ge ⟨v, _, rfl⟩ (sumN Lv) z hLs.1
    · rw [hLs.2]; intro q hq
      have := (List.pairwise_append.mp hpM).2.2 q hq (ρ.o r) (by simp)
      rwa [hor] at this
    · simp [summands]
  have hO0 : isOT (psi v Y0 z) = true := by rw [← hOv]; exact hsO.1
  have hOT' : isOT (spArg a (spArg a (spArg a z (sumN Lv)) (mulT (psi v Y0 z) m)) (ρ'.o r)) = true :=
    isOT_spArg a _ _ (isOT_spArg a _ _ (isOT_spArg a _ _ rfl hLs.1) (isOT_mulT hO0 ⟨_, _, rfl⟩ m)) hsLr.1
  have hm : 1 ≤ m ∨ ¬ (lt (spArg a z (sumN Lv)) (app Y0 one) = true ∧
      lt (psi a z z) (psi v (app Y0 one) z) = true) := by
    by_cases h : ∃ k, k + 1 < n ∧ Counted (TRIO.gexp M r L 0 0 n) g (r + k * L)
    · exact Or.inl (hm1' h)
    · exact Or.inr (hG0 (fun k hk hk' => h ⟨k, hk, hk'⟩) Lc hclM v (app Y0 one) hor)
  have hoN' : σ.o g = psi a (spArg a (spArg a (spArg a z (sumN Lv)) (mulT (psi v Y0 z) m)) (ρ'.o r)) z := by
    rw [hoN, hOv]
  obtain ⟨w',hw',hWk,hWC,hcw⟩ := hw
  have hres := hvch w' z hw' (ne_of_lt hWk.1) (not_lt.mpr (psi_le_psi_z (succ_le_of_lt hav)))
  have haw : succ a ≤ w' := not_lt.mp (fun h => hres (psi_lt_psi_z_iff.mpr (Or.inl h)))
  have hweak := weak_seed_hiG2 hm (isOT_spArg a _ _ rfl hLs.1) hOld hXot hO0 hBXs hWk hWC hcw haw
  rw [← hw'] at hweak
  refine ⟨_,_,hoM,hoN',hweak.1,hweak.2.1,?_⟩
  intro U
  exact hweak.2.2 U ρ σ g hoM hoN'

end

theorem t0NCtx2 {M : Mat} {ρ : Valn} {rkM : Bool → Nat → Nat} {r L : Nat} (I : Inv3C M ρ rkM)
    (D : T0DropF2 M ρ rkM) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    T0NCtx M ρ rkM r L n σ := by
  have hR0 := I.r0p; have hZ2 := I.z2; have hSD := I.sd; have hZ1 := I.z1; have hUAT := I.uat
  have hUAB := I.uab; have hC := I.cons; have hG := I.good; have hRM := I.rank
  have hn : 1 ≤ n := by omega
  have hx : r + L + 1 = M.length := hlen
  have hx2 : entry M 2 (r + L) = 0 := I.r12 _ he1
  have hDP := D.po
  have hDV := D.vt
  rw [show M.length - 1 = r + L by omega] at hDP hDV
  have hcnt := hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT
  have hRk1 : Rk (M.take (r + L)) rkM := rk_take (by omega) hRM hcnt
  set ρ' := drop1 M (r + L) rkM with hρ'
  have hC1 : Cons (M.take (r + L)) ρ' := cons_of_rk hRk1
  have hdrop : ∀ k, k < r + L → PO ρ ρ' k ∧ PV2 M ρ ρ' k := hDP
  have hoff := chg_off (show r + L + 1 = M.length from hlen) hC hG hC1 hRk1
  have hVT : ValInv (M.take (r + L)) ρ' := hDV
  have hnx : ¬ DepX M (r + L) false (r + L) := not_depX_v_x he1
  have hD := dep_strict02 (by omega) hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 hdrop hx2 hp hnx
  set N := TRIO.gexp M r L 0 0 n with hNdef
  have hlN : N.length = r + n * L := lenN0 hlen hn
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hnl : (n - 1) * L + L = n * L := by rw [← Nat.succ_mul]; congr 1; omega
  have hRN := rk_N0 hlen hL hp hn hR0 hZ2 hx2 hn2 hRM
  have hvC := t0_vals hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hn2 (depLike_chgX M (r + L))
    (read_not_chg hlen hL hp hR0 hZ2 hSD hZ1 hUAT hUAB) hC hG hC1
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  have hvD := t0_vals hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hx2 hn2 (depLike_depX M (r + L))
    (read_not_dep hlen hL hp hR0 hZ2 hSD hZ1 hUAT hUAB) hC hG hC1
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  have hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i) := by
    intro i hi
    have h := hvD i (by rw [hlN]; omega)
    exact ⟨fun hd => by rw [h.1 (fun h' => hd h'.2), tau_o_lt hi],
      fun hd => by rw [h.2 (fun h' => hd h'.2), tau_v_lt hi]⟩
  have hσB : ∀ i, r ≤ i → i < N.length → σ.o i = (tauN r L n ρ ρ' (omid M r L ρ)).o i :=
    fun i hri hiN => (hvC i hiN).1 (fun h => by omega)
  have hσBv : ∀ i, r ≤ i → i < N.length → σ.v i = (tauN r L n ρ ρ' (omid M r L ρ)).v i :=
    fun i hri hiN => (hvC i hiN).2 (fun h => by omega)
  have hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ := by
    intro k hk
    have : k * L + L ≤ n * L := by
      have := Nat.mul_le_mul_right L (show k + 1 ≤ n by omega); rw [Nat.succ_mul] at this; exact this
    rw [hσB _ (by omega) (by rw [hlN]; omega)]
    exact tau_o_root hk hL
  have hσlast : σ.o (r + (n - 1) * L) = ρ'.o r := by
    rw [hσB _ (by omega) (by rw [hlN]; omega)]
    have := tau_o_last (r := r) (L := L) (n := n) (ρ := ρ) (ρ' := ρ') (oMid := omid M r L ρ) hL
    rwa [Nat.add_zero, Nat.add_zero] at this
  obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 hx2 hn2 hC hG
  have hlt0 : ρ'.o r < ρ.o r :=
    hD true r (depLike_r hlen hL hp hx2 (depLike_depX M (r + L))) (by omega)
  have hO'le : ρ'.o r ≤ omid M r L ρ := by
    obtain ⟨_, s', y', hs'⟩ := (hdrop r (by omega)).1.2
    have h := hlt0
    rw [hs', hor] at h
    rw [hs', hom]
    rcases psi_lt_psi_z_iff.mp h with h1 | ⟨rfl, h2⟩
    · exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl h1))
    · exact psi_le_psi_arg ((lt_succ_iff (x := _)).mp h2)
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hy' : ∀ s' y', ρ'.o r = psi s' y' z → s' ≠ ρ.v r → y' = z := by
    intro s' y' hs hne
    obtain ⟨y0, hy0⟩ := o_psi_sub hC1 hrT
    rw [hs] at hy0; simp only [psi.injEq] at hy0
    have hv'ot := (hdrop r (by omega)).2.2
    rw [sf_ot hv'ot] at hy0
    have hCv : ChgX M (r + L) false r := by
      by_contra hn'; apply hne; rw [hy0.1]; exact (hoff r (by omega)).2 hn'
    have hT := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl (by omega)
    have ho := o_of_no_counted hC1 hrT hv'ot hT.2.1
    rw [hs] at ho; simp only [psi.injEq] at ho; exact ho.2.1
  have hnzr : ∀ w, ρ.o r ≠ psi w z z := by
    intro w hw
    rw [hor] at hw; simp only [psi.injEq] at hw
    have := lt_app_one (spArg (ρ.v r) z
      (sumN (((children M r).filter (fun c => decide (c < r + L))).map (cnt M ρ r))))
    rw [hw.2.1] at this; exact T.not_lt_z _ this
  exact ⟨hC1, hVT.g, hoffD, fun i hri hiN => ⟨hσB i hri hiN, hσBv i hri hiN⟩, hσmid, hσlast, hlt0, hO'le,
    hy', hnzr⟩

/-- **Seed S1 as a node when `r ≠ x − 1`** (`Bad2`, `t = 0`): the drop at `r` is `◁` (`t0_S1N_of`), a weak leaf with
`v(r) ≤ v(g)` (`t0_S1N_of`; then `r − 1` does not upgrade to `r` by `v_par0_lt_of_upg_prev`, so the first copy root
counts at `g` in `N` by `hcN`), or a weak leaf with `v(r) > v(g)` (`t0_S1AW_nodeHi`, with any number of counted
middle copies, also none: 2026-10-29, the first copy root need not count in `N`). -/
theorem t0_S1_core {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
    (hcN : ∀ g, par M 0 r = some g → Counted M g r →
      (topped (M.take (r + L)) r = true → upg M (r - 1) ≠ some r) → Counted (TRIO.gexp M r L 0 0 n) g r) :
    ∀ g, par M 0 r = some g → Counted M g r → ∃ X X', ρ.o g = psi (ρ.v g) X z ∧ σ.o g = psi (ρ.v g) X' z ∧
      isOT (psi (ρ.v g) X' z) = true ∧ Lhd z (psi (ρ.v g) X' z) (psi (ρ.v g) X z) ∧
      ∀ U : T → Prop, RClaimU U ρ σ g := by
  intro g hg hcnt
  have K := t0NCtx2 I D hlen hL hp he1 hn2 hCN
  have hx : r + L + 1 = M.length := hlen
  have hx2 : entry M 2 (r + L) = 0 := I.r12 _ he1
  have hgr : g < r := par_lt M 0 r g hg
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hDP := D.po
  rw [show M.length - 1 = r + L by omega] at hDP
  obtain ⟨hPO, hPV⟩ := hDP r (by omega)
  have hLast := fun hc => counted_last0 hlen hL hp he1 I.r0p I.z2 I.sd I.z1 I.uab I.r12 hn2 hg hc
  have hvch := t0_shape3C2 hM hS I D hlen hL hp he1 g hg
  have hG0 := t0IVResC_holds M ρ rk r L hM hS I hlen hL hp he1 n hn2 g hg
  rcases po_lhd_or_weak2 I.cons I.good K.C1 (by omega) (by omega) hPO hPV hg K.nz K.lt with hl | ⟨_, hw⟩
  · exact t0_S1N_of hlen hL hp (by omega) I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg K.C1
      K.GT K.offD K.σmid K.σlast (Or.inl hl) K.y' hLast hvch hG0 hcnt
  by_cases hva : ρ.v r ≤ ρ.v g
  · have hσvg : σ.v g = ρ.v g := (K.offD g hgr).2 (fun hd =>
      uncnt_of_depv hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hx2 hp (by omega) hd hrg hcnt)
    exact t0_S1AW_node2 hlen hL hp (by omega) I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg
      hcnt (fun c hc hd => (K.offD c hc).1 hd) hσvg K.σmid K.σlast (hLast hcnt) hw K.y' K.C1 K.GT
      (hcN g hg hcnt (fun _ hu => absurd hva
        (not_le.mpr (v_par0_lt_of_upg_prev I.r0p I.cons I.good I.rank (by omega) hg hu)))) hva
  · have hσvg : σ.v g = ρ.v g := (K.offD g hgr).2 (fun hd =>
      uncnt_of_depv hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hx2 hp (by omega) hd hrg hcnt)
    exact t0_S1AW_nodeHi2 hlen hL hp (by omega) I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg
      hcnt (fun c hc hd => (K.offD c hc).1 hd) hσvg K.σmid K.σlast (hLast hcnt) hw K.y' K.C1 K.GT
      (hG0 hcnt) (lt_of_not_ge hva) hvch


/-- **The node S1 of `T0SeedsN` at a step of the induction**: no open lemma is used. -/
theorem t0_S1_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) {n : Nat} (hn2 : 2 ≤ n) {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → Counted M g r → ∃ X X', ρ.o g = psi (ρ.v g) X z ∧ σ.o g = psi (ρ.v g) X' z ∧
      isOT (psi (ρ.v g) X' z) = true ∧ Lhd z (psi (ρ.v g) X' z) (psi (ρ.v g) X z) ∧
      ∀ U : T → Prop, RClaimU U ρ σ g := by
  have IC := coreC C.S C.I
  have D := C.drop (show 2 ≤ M.length from by omega)
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hVT : ValInv (M.take (r + L)) (drop1 M (r + L) rk) :=
    ⟨I1.good, I1.vs, I1.fc, I1.fo, I1.kd, I1.td⟩
  have hDC : T0DropF2 M ρ rk := by
    refine ⟨D.1, ?_⟩
    rwa [show M.length - 1 = r + L from by omega]
  exact t0_S1_core C.std C.ne IC hDC hlen hL hp he1 hn2 hCN
    (fun g hg hc hno => counted_first0G hlen hL hp hn2 C.S.r0p C.S.z2 C.S.sibDec C.S.z1c C.S.uab
      (C.S.r12 _ he1) hg hc hno)

end Ytosk.AT0

#print axioms Ytosk.AT0.t0_S1_step

