import Ytosk.V3LBT0B

/-! # Two-sided bounds on all calls before the copied block
Adapted from Ytosk.V3LBT0Main.t0_engine. Retain both projections of
lb_engine_gen, including the information on sums in subscripts.
-/
namespace Ytosk.LB
open T Ytosk Ytosk.WfQrL1

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (hR12 : R12 M) (hBE : BumpE2 M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} {rkM : Bool → Nat → Nat} (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) (hGN : Good3 (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE he1 he2 hn2 hC hG hRM hCN hGN

/-- The common part of the two evaluations has a two-sided bound on each
dependent call, even outside the row-zero ancestor path. -/
theorem horizontal_bounds {k : Nat} (hnk : n = k + 2)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hmidO : ∀ q, 0 < q → q < L → σ.o (r + q) = ρ.o (r + q))
    (hmidV : ∀ q, q < L → σ.v (r + q) = ρ.v (r + q))
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ)
    (hUBg : ∀ g, par M 0 r = some g → Counted M g r → σ.o g ≤ ρ.o g)
    (hBvB : ∀ g, par M 0 r = some g → col M r = bump M g → RS (natT k) (ρ.v g) (σ.v g))
    (hBvP : ∀ g p, par M 0 r = some g → par M 0 g = some p → col M g = bump M p →
      RS (natT k) (ρ.v p) (σ.v p)) :
    ∀ i, i < r →
      (DepX M (r + L) true i → RO (natT k) (ρ.o i) (σ.o i)) ∧
      (DepX M (r + L) false i → RS (natT k) (ρ.v i) (σ.v i)) := by
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  have hDr : DepX M (r + L) true r := depLike_r hlen hL hp he2 (depLike_depX M (r + L))
  -- the glue is the valuation of `N`
  have hτo : ∀ j, (glueQ M (r + L) ρ σ σ.o σ.v).o j = σ.o j := by
    intro j
    rcases Nat.lt_or_ge j (r + L) with hj | hj
    · by_cases hd : DepX M (r + L) true j
      · exact glueQ_o_dep hj hd
      · rw [glueQ_o_lt hj hd]
        rcases Nat.lt_or_ge j r with hjr | hjr
        · exact ((hoffD j hjr).1 hd).symm
        · have hne : j ≠ r := fun h => hd (h ▸ hDr)
          have := hmidO (j - r) (by omega) (by omega)
          rw [show r + (j - r) = j by omega] at this
          exact this.symm
    · exact glueQ_o_ge hj
  have hτv : ∀ j, (glueQ M (r + L) ρ σ σ.o σ.v).v j = σ.v j := by
    intro j
    rcases Nat.lt_or_ge j (r + L) with hj | hj
    · by_cases hd : DepX M (r + L) false j
      · exact glueQ_v_dep hj hd
      · rw [glueQ_v_lt hj hd]
        rcases Nat.lt_or_ge j r with hjr | hjr
        · exact ((hoffD j hjr).2 hd).symm
        · have := hmidV (j - r) (by omega)
          rw [show r + (j - r) = j by omega] at this
          exact this.symm
    · exact glueQ_v_ge hj
  -- the base at `g`
  have hbase : ∀ g, par M 0 r = some g → Counted M g r →
      fsD (ρ.o g) (natT k) < σ.o g ∧ ∃ X, ρ.o g = psi (ρ.v g) X z ∧ X ≠ z ∧ isSucc X = false := by
    intro g hg hcnt
    have hgr : g < r := par_lt M 0 r g hg
    have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
    have hDg : DepX M (r + L) true g := DepX.ochild hrg hcnt.1 hcnt.2 hDr
    have hnvg : ¬ DepX M (r + L) false g := fun hv =>
      uncnt_of_depv hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hv hrg hcnt
    exact t0_og_lb hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 he1 he2 hn2 hC hG hCN hGN hnk hg hcnt
      (fun c hc hd => (hoffD c hc).1 hd) ((hoffD g hgr).2 hnvg) hσmid
  have key := lb_engine_gen (η := natT k) (ρN := σ) hC hG hlen hRM rfl (X := r) (by omega)
    (Bo := fun i => par M 0 r = some i ∧ Counted M i r)
    (Bv := fun i => (par M 0 r = some i ∧ col M r = bump M i) ∨
      (∃ g, par M 0 r = some g ∧ par M 0 g = some i ∧ col M g = bump M i))
    (by
      -- hBo
      rintro i ⟨hg, hcnt⟩
      obtain ⟨hlt, X, hoX, hXz, hXs⟩ := hbase i hg hcnt
      have hgr : i < r := par_lt M 0 r i hg
      obtain ⟨_, s', y', hs'⟩ := single_o hCN hGN (show i < (TRIO.gexp M r L 0 0 n).length by omega)
      refine ⟨ρ.v i, X, s', y', hoX, hs', hG.ot_o i (by omega), hGN.ot_o i (by omega), hXs, ?_,
        le_of_lt hlt, hUBg i hg hcnt, Or.inr hlt⟩
      rw [hoX]; intro h1; unfold one at h1
      obtain ⟨-, h2, -⟩ := T.psi.inj h1
      exact hXz h2)
    (by
      -- hBv
      rintro i (⟨hg, hb⟩ | ⟨g, hg, hpg, hb⟩)
      · exact hBvB i hg hb
      · exact hBvP g i hg hpg hb)
    (by
      -- hEo
      intro i hi hB hd
      have hiN : i < (TRIO.gexp M r L 0 0 n).length := by omega
      rw [(hCN i hiN).1]
      have e1 : oRhs M (glueQ M (r + L) ρ σ σ.o σ.v) i = oRhs M σ i :=
        oRhs_congr (hτv i) (fun c _ _ _ => hτo c)
      rw [e1]
      by_cases hig : par M 0 r = some i
      · -- `i = g`, `r` is a bump child
        have hrg : r ∈ children M i := mem_children_iff.mpr ⟨by omega, hig⟩
        have hb : col M r = bump M i := by
          rcases t0_counted_or_bump hlen hL hp he2 (g := i) with h | h
          · exact absurd ⟨hig, h⟩ hB
          · exact h
        have h2 : entry M 2 i = 1 := hBE i r hrg hb
        have h1 : entry M 1 i ≠ 0 := by intro h; have := hR12 i h; omega
        have hvg : DepX M (r + L) false i := DepX.vbump h1 (by omega) hrg hb hxr DepX.leaf
        have hnc : ∀ d ∈ children M i, col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true) :=
          fun d hd' => not_counted_iff
            (uncnt_of_depv hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hvg hd')
        have hncN : ∀ d ∈ children (TRIO.gexp M r L 0 0 n) i,
            col (TRIO.gexp M r L 0 0 n) d = bump (TRIO.gexp M r L 0 0 n) i ∨
              (isUpg (TRIO.gexp M r L 0 0 n) d = true ∧ topped (TRIO.gexp M r L 0 0 n) d = true) := by
          intro d hd'
          rw [children_g0 hlen hL hp hn hig] at hd'
          rcases List.mem_append.mp hd' with hdM | hdc
          · have hdr := children_g_le hlen hL hp hig hdM
            rcases Nat.lt_or_ge d r with hlt | hge
            · apply not_counted_iff
              rw [counted_lt0 hlen hL hp hn hR0 hZ2 he2 hn2 hi hlt]
              intro hcn
              rcases hnc d hdM with h | h
              · exact hcn.1 h
              · exact hcn.2 h
            · have hde : d = r := by omega
              subst hde
              left
              rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]; exact hb
          · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hdc
            have hk'n := List.mem_range.mp hk'
            left
            rw [col_root0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]; exact hb
        rw [WfQrL10.oRhs_sub hnc, WfQrL10.oRhs_sub hncN]
      · -- `i ≠ g`: the same frame
        unfold oRhs
        rw [children_pre0 hlen hL hp hn hi hig]
        congr 3
        apply List.map_congr_left
        intro c hc
        have hcr' := children_lt_r hlen hL hp hi hig hc
        unfold cnt
        rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega),
          isUpg_pre0 hlen hL hp hn hR0 hZ2 he2 hn2 hcr', topped_lt0 hlen hL hp hn hn2 hcr'])
    (by
      -- hEv
      intro i hi hB hd
      have hiN : i < (TRIO.gexp M r L 0 0 n).length := by omega
      rw [(hCN i hiN).2]
      have e1 : vRhs M (glueQ M (r + L) ρ σ σ.o σ.v) i = vRhs M σ i :=
        vRhs_congr (fun m _ _ => hτv m) (fun k' _ _ _ => hτv k') (fun j _ _ _ _ k' _ => hτo k')
      rw [e1]
      by_cases hig : par M 0 r = some i
      · -- `i = g`: `r` counts at `g`, so `v(g)` is not in `D`
        exfalso
        have hrg : r ∈ children M i := mem_children_iff.mpr ⟨by omega, hig⟩
        rcases t0_counted_or_bump hlen hL hp he2 (g := i) with h | h
        · exact uncnt_of_depv hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hd hrg h
        · exact hB (Or.inl ⟨hig, h⟩)
      · unfold vRhs
        rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), par1_pre0 hlen hL hp hn hi,
          upg_pre0 hlen hL hp hn (by omega), children_pre0 hlen hL hp hn hi hig]
        have hbt : (children M i).map (bumpTerm (TRIO.gexp M r L 0 0 n) σ i) =
            (children M i).map (bumpTerm M σ i) := by
          apply List.map_congr_left
          intro c hc
          have hcr' := children_lt_r hlen hL hp hi hig hc
          unfold bumpTerm
          rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]
          by_cases hcb : col M c = bump M i
          · rw [if_pos hcb, if_pos hcb]
            have hcg : par M 0 r ≠ some c := by
              intro hcg
              exact hB (Or.inr ⟨c, hcg, (mem_children_iff.mp hc).2, hcb⟩)
            rw [children_pre0 hlen hL hp hn hcr' hcg]
          · rw [if_neg hcb, if_neg hcb]
        rw [hbt])
    (fun i hi _ hd => oShapeD_of_oShape (by omega) hd
      (hOS_t1 hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp i (by omega) hd))
    (fun i hi _ hd => dv_shape hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hd)
    (fun c hc _ => single_o hCN hGN (by omega))
    (fun i hi _ => hGN.ot_v i (by omega))
    (by
      -- hScO
      intro i c hi hB hc hcb hcu _
      by_cases hig : par M 0 r = some i
      · have hcr' := children_g_le hlen hL hp hig hc
        rcases Nat.lt_or_ge c r with h | h
        · exact Or.inl h
        · have hce : c = r := by omega
          subst hce
          exact absurd ⟨hig, ⟨hcb, hcu⟩⟩ hB
      · exact Or.inl (children_lt_r hlen hL hp hi hig hc))
    (by
      -- hScU
      intro i hi _ hd
      by_cases hir : i + 1 = r
      · rw [hir] at hd
        exact absurd hd (not_depX_v_r hlen hL hp hR0 hZ2 hSD hZ1 hUAT hUAB he1)
      · exact Or.inl (by omega))
    (by
      -- hScB
      intro i j k' hi hB hj hjb hk' _
      by_cases hig : par M 0 r = some i
      · have hjr := children_g_le hlen hL hp hig hj
        rcases Nat.lt_or_ge j r with h | h
        · have hjg : par M 0 r ≠ some j := by
            intro hjg; rw [hig] at hjg
            have := (mem_children hj).1
            have : i = j := Option.some.inj hjg
            omega
          exact Or.inl (children_lt_r hlen hL hp h hjg hk')
        · have hje : j = r := by omega
          subst hje
          exact absurd (Or.inl ⟨hig, hjb⟩) hB
      · have hjr := children_lt_r hlen hL hp hi hig hj
        by_cases hjg : par M 0 r = some j
        · exact absurd (Or.inr ⟨j, hjg, (mem_children_iff.mp hj).2, hjb⟩) hB
        · exact Or.inl (children_lt_r hlen hL hp hjr hjg hk'))
    (by
      -- hLeaf
      rintro i Lc c' R hi hB hd hv hch ⟨hg, hcnt⟩
      right; right
      obtain ⟨_, X, hoX, hXz, _⟩ := hbase c' hg hcnt
      intro s hs
      rw [hoX] at hs
      obtain ⟨-, h2, -⟩ := T.psi.inj hs
      exact hXz h2)
  exact fun i hi =>
    ⟨fun h => (key _ true i (Nat.lt_succ_self _) h (Or.inl hi)).1,
     fun h => key _ false i (Nat.lt_succ_self _) h (Or.inl hi)⟩
end

#print axioms horizontal_bounds
end Ytosk.LB
