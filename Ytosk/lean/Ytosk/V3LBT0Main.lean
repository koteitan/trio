/-
**t = 0 の下界: エンジンへの当てはめ。2026-11-15。**

`N = gexp M r L 0 0 n`（`n = k + 2`）、`x = r + L`、範囲は `r` より前の列。基の呼び出しは
- `Bo g`  : `g = P_0(r)` で `r` が `g` の数える子（`t0_og_lb`）
- `Bv g`  : `r` が `g` の bump の子（仮定 `hBvB`）
- `Bv p`  : `g` が親 `p` の bump の子（仮定 `hBvP`）

`t0_engine` は `N` の値 `σ` についての事実（`D` の外で `ρ` と同じ、写しの根の値）を仮定として受け取り、
`r` の行 0 の祖先 `c < r` のすべてで `fsD(o_M(c), k) ≤ o_N(c)` を返す。

`N` の等式が `M` の等式と同じになること: `i < r`、`i ≠ g` では `children_pre0` などの構造の補題、
`i = g` では子がすべて数えない場合だけ（`r` が bump の子）が基でない呼び出しとして残る。
-/
import Ytosk.V3LBT0
import Ytosk.V3LBT1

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

omit hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE he1 hn2 hC hG hRM hCN hGN in
/-- `r` is not topped in `M`: its last child `x` is not a bump column. -/
theorem t0_r_not_topped : topped M r = false := by
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  have hlast : (children M r).getLast? = some (r + L) := by
    rw [children_split_x (x := r + L) hlen hxr]; simp
  unfold topped
  rw [hlast]
  show decide (col M (r + L) = bump M r) = false
  rw [decide_eq_false_iff_not]
  intro h
  have : entry M 2 (r + L) = (col M (r + L)).2.2 := rfl
  rw [this, h] at he2; simp [bump] at he2

omit hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE he1 hn2 hC hG hRM hCN hGN in
/-- `r` counts at `g` unless it is a bump child. -/
theorem t0_counted_or_bump {g : Nat} : Counted M g r ∨ col M r = bump M g := by
  by_cases hb : col M r = bump M g
  · exact Or.inr hb
  · left
    refine ⟨hb, fun h => ?_⟩
    rw [t0_r_not_topped hlen hL hp he2] at h
    exact absurd h.2 (by simp)

/-- **The lower bound on the path above `r`** (`t = 0`), from the facts on the valuation of `N` and the two
`v` bases. -/
theorem t0_engine {k : Nat} (hnk : n = k + 2)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hmidO : ∀ q, 0 < q → q < L → σ.o (r + q) = ρ.o (r + q))
    (hmidV : ∀ q, q < L → σ.v (r + q) = ρ.v (r + q))
    (hσmid : ∀ k, k + 1 < n → σ.o (r + k * L) = omid M r L ρ)
    (hUBg : ∀ g, par M 0 r = some g → Counted M g r → σ.o g ≤ ρ.o g)
    (hBvB : ∀ g, par M 0 r = some g → col M r = bump M g → RS (natT k) (ρ.v g) (σ.v g))
    (hBvP : ∀ g p, par M 0 r = some g → par M 0 g = some p → col M g = bump M p →
      RS (natT k) (ρ.v p) (σ.v p)) :
    ∀ c, Anc0 M c r → c < r → fsD (ρ.o c) (natT k) ≤ σ.o c := by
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
  intro c hcA hcr
  have hcD : DepX M (r + L) true c :=
    dep_anc_x hUAT hZ2 hR12 hBE hlen he2 (hcA.trans (anc0_of_par M 0 r (r + L) hp))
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
    (rkM true c + 1) true c (Nat.lt_succ_self _) hcD (Or.inl hcr)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hLB, _⟩ := key.1
  exact hLB

end

/-! ## 文脈（標準形 `A`、`t = 0`）から `t0_engine` へ -/

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **The `v` base when `r` is a bump child of `g`** (`t = 0`): the sandwich at `v(g)`. -/
def HT0BaseB : Prop :=
  ∀ A, Std A → A ≠ SRO → ∀ r L, r + L + 1 = A.length → 0 < L → par A 0 (r + L) = some r →
    entry A 1 (r + L) = 0 → ∀ ρ rkA, Cons A ρ → Rk A rkA →
    ∀ k σ rk, Cons (TRIO.gexp A r L 0 0 (k + 2)) σ → Rk (TRIO.gexp A r L 0 0 (k + 2)) rk →
    ∀ g, par A 0 r = some g → col A r = bump A g → RS (natT k) (ρ.v g) (σ.v g)

/-- **The `v` base when `g = P_0(r)` is a bump child of `p`** (`t = 0`): the sandwich at `v(p)`. -/
def HT0BaseP : Prop :=
  ∀ A, Std A → A ≠ SRO → ∀ r L, r + L + 1 = A.length → 0 < L → par A 0 (r + L) = some r →
    entry A 1 (r + L) = 0 → ∀ ρ rkA, Cons A ρ → Rk A rkA →
    ∀ k σ rk, Cons (TRIO.gexp A r L 0 0 (k + 2)) σ → Rk (TRIO.gexp A r L 0 0 (k + 2)) rk →
    ∀ g p, par A 0 r = some g → par A 0 g = some p → col A g = bump A p → RS (natT k) (ρ.v p) (σ.v p)

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **The lower bound on the path above `r`** for a standard matrix of type `t = 0`. -/
theorem t0_path (hDV : HDropV3) (hF : HFrameV3)
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hBB : HT0BaseB) (hBP : HT0BaseP) :
    ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 0 →
    ∀ r, BRoot A r → ∀ ρ rkA, Cons A ρ → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ c, Anc0 A c r → c < r → fsD (ρ.o c) (natT k) ≤ σ.o c := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht r hr ρ rkA hC hRA k σ rk hCN hRN c hcA hcr
  have I := sInv_std hAs hS
  have hpos : 0 < A.length := List.length_pos_of_ne_nil hE
  have hr0 : par A 0 (A.length - 1) = some r := by
    have := hr; unfold BRoot at this; rw [ht] at this; exact this
  have hrx : r < A.length - 1 := par_lt A 0 _ r hr0
  obtain ⟨L, hLd⟩ : ∃ L, L = A.length - 1 - r := ⟨_, rfl⟩
  have hlen : r + L + 1 = A.length := by omega
  have hL : 0 < L := by omega
  have hxe : A.length - 1 = r + L := by omega
  have hp : par A 0 (r + L) = some r := by rw [← hxe]; exact hr0
  have hn : 1 ≤ k + 2 := by omega
  have hn2 : 2 ≤ k + 2 := by omega
  obtain ⟨he1, he2⟩ := e12_zero_of_lastTy0 ht
  rw [hxe] at he1 he2
  have hsrow : TRIO.srow A (A.length - 1) = 0 := by rw [← WfCofH1.lastTy_eq]; exact ht
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := fun h => hz ((col_zero_iff A _).mpr h)
  have hpar : par A (TRIO.srow A (A.length - 1)) (A.length - 1) = some r := by rw [hsrow]; exact hr0
  have hexp : expand A (k + 2) = TRIO.gexp A r L 0 0 (k + 2) := by
    rw [expand_eq_gexp_t0 A (k + 2) (by omega) hzT hpar hsrow, ← hLd]
  have hGA := hG A ρ rkA hAs hS hE hC hRA
  have hNs : Std (TRIO.gexp A r L 0 0 (k + 2)) := by rw [← hexp]; exact Std.exp _ hAs
  rw [hexp] at hCN hRN
  have hlN : (TRIO.gexp A r L 0 0 (k + 2)).length = r + (k + 2) * L := lenN0 hlen hn
  have hnL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L hn2
  have hNne : TRIO.gexp A r L 0 0 (k + 2) ≠ [] := by
    intro h; rw [h] at hlN; simp at hlN; omega
  have hGN : Good3 (TRIO.gexp A r L 0 0 (k + 2)) σ := hG _ σ rk hNs (ne_SRO_of_rk hRN) hNne hCN hRN
  have hcnt := hcnt_t1 hlen I.r0p I.z2 I.sibDec I.z1c I.uat
  have hRk1 : Rk (A.take (r + L)) rkA := rk_take (by omega) hRA hcnt
  have hC1 : Cons (A.take (r + L)) (drop1 A (r + L) rkA) := cons_of_rk hRk1
  have hoff := chg_off hlen hC hGA hC1 hRk1
  have hvD := t0_vals hlen hL hp hn I.r0p I.z2 I.sibDec I.z1c I.uat I.uab he2 hn2 (depLike_depX A (r + L))
    (read_not_dep hlen hL hp I.r0p I.z2 I.sibDec I.z1c I.uat I.uab) hC hGA hC1
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  have hoffD : ∀ i, i < r → (¬ DepX A (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX A (r + L) false i → σ.v i = ρ.v i) := by
    intro i hi
    have h := hvD i (by rw [hlN]; omega)
    exact ⟨fun hd => by rw [h.1 (fun h' => hd h'.2), tau_o_lt hi],
      fun hd => by rw [h.2 (fun h' => hd h'.2), tau_v_lt hi]⟩
  have hmidO : ∀ q, 0 < q → q < L → σ.o (r + q) = ρ.o (r + q) := by
    intro q hq0 hq
    rw [(hvD (r + q) (by rw [hlN]; omega)).1 (fun h => by omega)]
    have := tau_o_mid (r := r) (L := L) (n := k + 2) (ρ := ρ) (ρ' := drop1 A (r + L) rkA)
      (oMid := omid A r L ρ) (k := 0) (q := q) (by omega) hq hq0
    simpa using this
  have hmidV : ∀ q, q < L → σ.v (r + q) = ρ.v (r + q) := by
    intro q hq
    rw [(hvD (r + q) (by rw [hlN]; omega)).2 (fun h => by omega)]
    exact tau_v_x hn2 (by omega)
  have hσmid : ∀ k', k' + 1 < k + 2 → σ.o (r + k' * L) = omid A r L ρ := by
    intro k' hk'
    have : k' * L + L ≤ (k + 2) * L := by
      have := Nat.mul_le_mul_right L (show k' + 1 ≤ k + 2 by omega); rw [Nat.succ_mul] at this; exact this
    rw [(hvD (r + k' * L) (by rw [hlN]; omega)).1 (fun h => by omega)]
    exact tau_o_root hk' hL
  -- the upper bound at `g` from the seed residual
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hsd := hSeeds A ρ0 rk0 C0 r L hlen hL hp he1 (k + 2) hn2 σ hCN
  have hUBg : ∀ g, par A 0 r = some g → Counted A g r → σ.o g ≤ ρ.o g := by
    intro g hg hcnt'
    have hgr : g < r := par_lt A 0 r g hg
    obtain ⟨X, X', hX, hX', -, hl, -⟩ := (hsd g hg).1 hcnt'
    rw [← (hag0 g (by omega)).1, hX, hX']
    exact le_of_lt hl.1
  exact t0_engine hlen hL hp hn I.r0p I.z2 I.sibDec I.z1c I.uat I.uab I.r12 I.bumpE2 he1 he2 hn2
    hC hGA hRA hCN hGN rfl hoffD hmidO hmidV hσmid hUBg
    (fun g hg hb => hBB A hAs hS r L hlen hL hp he1 ρ rkA hC hRA k σ rk hCN hRN g hg hb)
    (fun g p hg hpg hb => hBP A hAs hS r L hlen hL hp he1 ρ rkA hC hRA k σ rk hCN hRN g p hg hpg hb)
    c hcA hcr

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntAtG0`** from the path lower bound. -/
theorem hCntAtG0_of (hDV : HDropV3) (hF : HFrameV3)
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hBB : HT0BaseB) (hBP : HT0BaseP) : WfCofC5.HCntAtG0 := by
  intro A hAs hS hE hz ht tA _ a b _ r hr ρ rkA hC hRA k σ rk hCN hRN g hg
  exact t0_path hDV hF hSeeds hInv hBB hBP A hAs hS hE hz ht r hr ρ rkA hC hRA k σ rk hCN hRN g
    (anc0_of_par A 0 g r hg) (par_lt A 0 r g hg)

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HCntStep0`** from the path lower bound (the antecedent is not used). -/
theorem hCntStep0_of (hDV : HDropV3) (hF : HFrameV3)
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk)
    (hBB : HT0BaseB) (hBP : HT0BaseP) : WfCofC5.HCntStep0 := by
  intro A hAs hS hE hz ht tA _ a b _ r hr ρ rkA hC hRA k σ rk hCN hRN c d hcd hdr hdlt _
  exact t0_path hDV hF hSeeds hInv hBB hBP A hAs hS hE hz ht r hr ρ rkA hC hRA k σ rk hCN hRN c
    ((anc0_of_par A 0 c d hcd).trans hdr) (by have := par_lt A 0 d c hcd; omega)

end Ytosk.LB

#print axioms Ytosk.LB.t0_engine
#print axioms Ytosk.LB.hCntAtG0_of
#print axioms Ytosk.LB.hCntStep0_of

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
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

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- Surjectivity with three leaves: the two `t = 0` leaves are reduced to the two `v` bases
(`r` a bump child of `g`, `g` a bump child of `p`); `HCntRoot2` (`t = 2`) remains. -/
theorem translation_surj_res38
    (hBB : LB.HT0BaseB) (hBP : LB.HT0BaseP)
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res37 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (LB.hCntAtG0_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
      hBB hBP)
    (LB.hCntStep0_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP)
      hBB hBP)
    hC hot hvN hlt

end

#print axioms translation_surj_res38

end Ytosk.V3Main.SeedPF
