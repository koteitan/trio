/-
**t = 2, class upg: `HCntRoot2` restricted to the class (2026-11-15, agent LbU).**

Class upg (`UpgCls A`, V3ALbUBase): `x` is not the bump child of its parent and `x − 1` upgrades to `x`. Then
`q = P_0(x) = r` and `x` is not a counted child of `r` in `A`, so the calls that reach `o(x)` (`DepX A x`) do
not contain `(o, r)`: `lb_engine_gen` does not apply. The chain above the base `(o, r)` is described in the
prefix `T = A.take x` (type `t = 1`, last column `x − 1`, bad root `r`):

- `EU M r L b i` : the call `(b, i)` reaches `o(x − 1)` in `T`, and `i < r` or it is `(o, r)`.
- `t2_engine_upg` : `lb_chain_fsD` (V3ALbESet, agent LbE) with `D = E = EU`, base `Bo = {r}`, scope `X = r + 1`.
  The shapes are those of `T` (`hOS_t1`, `dv_shape`), moved to `M` (the columns before `r` have the same
  children, counted children, upgrades in `M`, `T` and `N`); `v(r)` is not in the set (`not_depX_v_r1`);
  off the set `N` has the values of `M` (`agree_off_at`).
- `hCntRoot2Upg_of` : `HCntRoot2Upg` from `HDropV3`, `HFrameV3`, `Inv3V3` of every standard matrix,
  `T2BelowAtV3U2` (its seed field: the upper bound at the base) and the residual `UpgARes` (the lower bound
  at the base, `base_upg`).
-/
import Ytosk.V3ALbUBase
import Ytosk.V3ALbESet

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The chain above the base `(o, r)`** (class upg): the calls at the columns before `r` that reach
`o(x − 1)` in `M.take x`, and `(o, r)`. -/
def EU (M : Mat) (r L : Nat) : Bool → Nat → Prop := fun b i =>
  DepX (M.take (r + L)) (r + L - 1) b i ∧ (i < r ∨ (b = true ∧ i = r))

/-- The calls outside which `N` is compared with `M`: every call after `r`, `(o, r)`, and `EU` before `r`. -/
def EUA (M : Mat) (r L : Nat) : Bool → Nat → Prop := fun b i =>
  r < i ∨ (b = true ∧ i = r) ∨ (i < r ∧ DepX (M.take (r + L)) (r + L - 1) b i)

/-- **The lower bound on the path above `r`** (`t = 2`, `q = r`, `x − 1` upgrades to `x`), from the sandwich
at the base `(o, r)`. -/
theorem t2_engine_upg {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
    {n : Nat} (hn : 2 ≤ n) {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hGN : Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    {η : T} (hBase : RO η (ρ.o r) (σ.o r)) (hrArg : ∀ s, ρ.o r ≠ psi s z z) :
    ∀ c, Anc0 M c r → fsD (ρ.o c) η ≤ σ.o c := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have htP := topP_sv hlen I.z2 I.z1 hr hq hux
  obtain ⟨hcntN, hcntT⟩ := sv_cnt hM hS I hz h2 hlen hr hq hux htP hn
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  set N := TRIO.gexp M r L d0 d1 n with hN
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hL0 : 0 < L := by omega
  have hrM : r < M.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  have hd0e : entry M 0 (r + L) = entry M 0 r + d0 := by omega
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < M.length by omega) hr
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  have hlN : N.length = r + n * L := TRIO.gexp_length hlen
  have hnL2 : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  -- the prefix `T = M.take x`
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 I (Ctx.drop hlen2) hlen
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hxT : r + L - 1 + 1 = (M.take (r + L)).length := by rw [hlT]; omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp1 : expand M 1 = TRIO.gexp M r L d0 d1 1 := by
    have h := expand_eq_gexp M 1 hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hTs : Std (M.take (r + L)) := by
    rw [← gexp_one_gen (d0 := d0) (d1 := d1) hlen, ← hexp1]; exact Std.exp 1 hM
  have ST := sInv_std hTs (ne_SRO_of_rk hR0)
  obtain ⟨hp1x, -, he2l⟩ := sv_last_facts I hlen hr hux
  have he2T : entry (M.take (r + L)) 2 (r + L - 1) = 0 := by
    rw [entry_take M 2 (by omega)]; exact he2l
  have hAx1 : Anc0 M r (r + L - 1) := anc_between hA (r + L - 1) (by omega) (by omega)
  obtain ⟨q', hq'⟩ := par0_of_anc hAx1 hrx1
  have hqT : par (M.take (r + L)) 0 (r + L - 1) = some q' := by
    rw [par_take M 0 _ (by omega)]; exact hq'
  have hnvr : ¬ DepX (M.take (r + L)) (r + L - 1) false r := by
    have h := not_depX_v_r1 (M := M.take (r + L)) (r := r) (L := L - 1) (by rw [hlT]; omega) ST.r0p ST.z2
      ST.sibDec ST.z1c ST.uat ST.uab
      (by rw [show r + (L - 1) = r + L - 1 by omega, par_take M 1 _ (by omega)]; exact hp1x)
      (by rw [show r + (L - 1) = r + L - 1 by omega]; exact he2T)
    rwa [show r + (L - 1) = r + L - 1 by omega] at h
  have hDanc : ∀ c, Anc0 M c r → DepX (M.take (r + L)) (r + L - 1) true c := fun c hc =>
    dep_anc_x ST.uat ST.z2 ST.r12 ST.bumpE2 hxT he2T (WfTerm.anc0_take (hc.trans hAx1) (by omega))
  have hDr := hDanc r (Anc0.refl r)
  -- the columns before `r` have the same frames in `M`, `T` and `N`
  have hkid : ∀ i, i < r → ∀ c ∈ children M i, c ≤ r := by
    intro i hi c hc
    by_contra hcr
    obtain ⟨hcl, hpc⟩ := mem_children_iff.mp hc
    have hAc : Anc0 M r c := anc_between hA c (by omega) (by omega)
    have := (anc0_par hAc (by omega) hpc).le
    omega
  have hchT : ∀ i, i < r → children (M.take (r + L)) i = children M i := by
    intro i hi
    rw [children_take, List.filter_eq_self]
    intro c hc
    have := hkid i hi c hc
    simp only [decide_eq_true_eq]; omega
  have hchN : ∀ i, i < r + L → children N i = children M i := fun i hi =>
    children_N2 hlen hL0 hq hd0e (by omega) hn hi
  have hoR : ∀ i, i < r → oRhs N σ i = oRhs M σ i := by
    intro i hi
    unfold oRhs
    rw [hchN i (by omega)]
    congr 3
    apply List.map_congr_left
    intro c hc
    have hcr := hkid i hi c hc
    exact cnt_eq_of (hcntN i c (by omega) (by omega)) rfl
  have hupgN : ∀ i, i ≤ r → upg N i = upg M i := by
    intro i hi
    have hj : i + 1 < r + L := by omega
    rw [← upg_take _ hj, gexp_take_x hlen (by omega), upg_take M hj]
  have hvR : ∀ i, i ≤ r → vRhs N σ i = vRhs M σ i := by
    intro i hi
    have hiL : i < r + L := by omega
    apply vRhs_eq_of (entry_gexp_pre hlen (by omega) 1 hiL) (entry_gexp_pre hlen (by omega) 2 hiL)
    · intro _; rw [par_gexp_pre hlen (by omega) 1 hiL]
    · intro _ _; rw [hupgN i hi]
    · intro _ h2'
      have hir : i < r := by
        rcases Nat.lt_or_ge i r with h | h
        · exact h
        · exfalso
          have : i = r := by omega
          rw [this] at h2'; exact h2' he2r
      rw [hchN i hiL]
      congr 2
      apply List.map_congr_left
      intro j hj
      have hjr := hkid i hir j hj
      apply bumpTerm_eq_of
      · rw [col_gexp_pre hlen (by omega) (show j < r + L by omega)]
        unfold bump
        rw [entry_gexp_pre hlen (by omega) 0 hiL, entry_gexp_pre hlen (by omega) 1 hiL]
      · intro _
        rw [hchN j (by omega)]
  -- off the chain, `N` has the values of `M` at the columns up to `r`
  have hag := agree_off_at (M := N) (M' := M) (ρ := σ) (ρ' := ρ) (EUA M r L)
    hCN I.cons I.rank (by rw [hlN, ← hlen]; omega)
    (by
      intro i hi hnE
      have hir : i < r := by
        rcases Nat.lt_or_ge r i with h' | h'
        · exact absurd (Or.inl h') hnE
        · rcases Nat.lt_or_ge i r with h'' | h''
          · exact h''
          · exact absurd (Or.inr (Or.inl ⟨rfl, by omega⟩)) hnE
      exact (hoR i hir).symm)
    (by
      intro i hi hnE
      have hir : i ≤ r := by
        rcases Nat.lt_or_ge r i with h' | h'
        · exact absurd (Or.inl h') hnE
        · exact h'
      exact (hvR i hir).symm)
    (by
      intro i hi hnE
      have hir : i < r := by
        rcases Nat.lt_or_ge r i with h' | h'
        · exact absurd (Or.inl h') hnE
        · rcases Nat.lt_or_ge i r with h'' | h''
          · exact h''
          · exact absurd (Or.inr (Or.inl ⟨rfl, by omega⟩)) hnE
      have hnd : ¬ DepX (M.take (r + L)) (r + L - 1) true i := fun h => hnE (Or.inr (Or.inr ⟨hir, h⟩))
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
        · omega
        · cases h
        · exact hnd (DepX.ov h)
      · intro c hc hcnt hEc
        have hcr := hkid i hir c hc
        have hdc : DepX (M.take (r + L)) (r + L - 1) true c := by
          rcases hEc with h | ⟨_, h⟩ | ⟨_, h⟩
          · omega
          · rw [h]; exact hDr
          · exact h
        have hcT : Counted (M.take (r + L)) i c := (hcntT i c (by omega) (by omega)).mpr hcnt
        exact hnd (DepX.ochild (by rw [hchT i hir]; exact hc) hcT.1 hcT.2 hdc))
    (by
      intro i hi hnE h1
      have hir : i ≤ r := by
        rcases Nat.lt_or_ge r i with h' | h'
        · exact absurd (Or.inl h') hnE
        · exact h'
      have hiL : i < r + L := by omega
      have hnd : ¬ DepX (M.take (r + L)) (r + L - 1) false i := by
        rcases Nat.lt_or_ge i r with h | h
        · exact fun hd => hnE (Or.inr (Or.inr ⟨h, hd⟩))
        · have : i = r := by omega
          rw [this]; exact hnvr
      have h1T : entry (M.take (r + L)) 1 i ≠ 0 := by rw [entry_take M 1 hiL]; exact h1
      refine ⟨?_, ?_, ?_⟩
      · intro m hm
        have hmi := par_lt M 1 i m hm
        rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
        · omega
        · cases h
        · exact hnd (DepX.vpar h1T (by rw [par_take M 1 i hiL]; exact hm) h)
      · intro h2' k hk
        have hkr : k ≤ r := by
          obtain ⟨_, _, _, _, hcase⟩ := upg_spec hk
          rcases hcase with h | ⟨_, h⟩
          · rcases Nat.lt_or_ge i r with h' | h'
            · omega
            · exfalso
              have hie : i = r := by omega
              rw [hie] at hk
              have := upg_lt_of_child (anc_between hA (r + 1) (by omega) (by omega)) hk
              omega
          · omega
        rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
        · omega
        · cases h
        · exact hnd (DepX.vupg h1T (by rw [entry_take M 2 hiL]; exact h2')
            (by rw [upg_take M (show i + 1 < r + L by omega)]; exact hk) h)
      · intro h2' j hj hjb k hk
        have hir' : i < r := by
          rcases Nat.lt_or_ge i r with h | h
          · exact h
          · exfalso
            have : i = r := by omega
            rw [this] at h2'; exact h2' he2r
        have hjr := hkid i hir' j hj
        have hjr' : j < r := by
          rcases Nat.lt_or_ge j r with h | h
          · exact h
          · exfalso
            have hje : j = r := by omega
            rw [hje] at hjb
            have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
            omega
        have hkr := hkid j hjr' k hk
        intro hEk
        have hdk : DepX (M.take (r + L)) (r + L - 1) true k := by
          rcases hEk with h | ⟨_, h⟩ | ⟨_, h⟩
          · omega
          · rw [h]; exact hDr
          · exact h
        exact hnd (DepX.vbump h1T (by rw [entry_take M 2 hiL]; exact h2')
          (by rw [hchT i hir']; exact hj)
          (by rw [col_take M (show j < r + L by omega), bump_take M hiL]; exact hjb)
          (by rw [hchT j hjr']; exact hk) hdk))
  -- the engine
  intro c hcA
  have hcr : c ≤ r := hcA.le
  have hEc : EU M r L true c := ⟨hDanc c hcA, by
    rcases Nat.lt_or_ge c r with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩⟩
  exact ALbE.lb_chain_fsD (M := M) (ρ := ρ) (σ := σ) I.cons I.good I.rank
    (D := EU M r L) (E := EU M r L) (Bo := fun i => i = r) (Bv := fun _ => False) (X := r + 1) (by omega)
    (by
      rintro b i ⟨_, h | ⟨_, h⟩⟩ <;> omega)
    (by
      intro i hi hnE
      rcases Nat.lt_or_ge i r with h | h
      · exact ((hag i (by omega)).1 (by
          rintro (h' | ⟨_, h'⟩ | ⟨_, h'⟩)
          · omega
          · omega
          · exact hnE ⟨h', Or.inl h⟩)).symm
      · exfalso
        have hie : i = r := by omega
        exact hnE ⟨hie ▸ hDr, Or.inr ⟨rfl, hie⟩⟩)
    (by
      intro i hi hnE
      exact ((hag i (by omega)).2 (by
        rintro (h' | ⟨h', _⟩ | ⟨h1', h'⟩)
        · omega
        · cases h'
        · exact hnE ⟨h', Or.inl h1'⟩)).symm)
    (by intro i hi; rw [hi]; exact hBase)
    (by intro i h; exact h.elim)
    (by
      intro i hE hB
      have hir : i < r := by
        rcases hE.2 with h | ⟨_, h⟩
        · exact h
        · exact absurd h hB
      rw [(hCN i (by rw [hlN]; omega)).1]; exact hoR i hir)
    (by
      intro i hE _
      have hir : i < r := by
        rcases hE.2 with h | ⟨h, _⟩
        · exact h
        · cases h
      rw [(hCN i (by rw [hlN]; omega)).2]; exact hvR i (by omega))
    (by
      intro i hE hB
      have hir : i < r := by
        rcases hE.2 with h | ⟨_, h⟩
        · exact h
        · exact absurd h hB
      have hix : i < r + L - 1 := by omega
      have hcT : ∀ d, d ∈ children M i → (Counted (M.take (r + L)) i d ↔ Counted M i d) := fun d hd =>
        hcntT i d (by omega) (by have := hkid i hir d hd; omega)
      rcases oShapeD_of_oShape hix hE.1
        (hOS_t1 hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT i hix hE.1)
        with ⟨hv, hnc⟩ | ⟨hv, Lc, c', R, hch, hcb, hcu, hR, hLnd, hcd⟩
      · refine Or.inl ⟨⟨hv, Or.inl hir⟩, fun d hd => not_counted_iff (fun hc => ?_)⟩
        have hcT' := (hcT d hd).mpr hc
        rcases hnc d (by rw [hchT i hir]; exact hd) with h | h
        · exact hcT'.1 h
        · exact hcT'.2 h
      · rw [hchT i hir] at hch
        have hc'm : c' ∈ children M i := by rw [hch]; simp
        have hc'r := hkid i hir c' hc'm
        have hcM := (hcT c' hc'm).mp ⟨hcb, hcu⟩
        refine Or.inr ⟨fun h => hv h.1, Lc, c', R, hch, hcM.1, hcM.2, ?_, ?_, ⟨hcd, ?_⟩⟩
        · intro d hd
          have hdm : d ∈ children M i := by rw [hch]; simp [hd]
          apply not_counted_iff
          intro hc
          have hcT' := (hcT d hdm).mpr hc
          rcases hR d hd with h | h
          · exact hcT'.1 h
          · exact hcT'.2 h
        · intro d hd hc h
          have hdm : d ∈ children M i := by rw [hch]; simp [hd]
          exact hLnd d hd ((hcT d hdm).mpr hc) h.1
        · rcases Nat.lt_or_ge c' r with h | h
          · exact Or.inl h
          · exact Or.inr ⟨rfl, by omega⟩)
    (by
      intro i hE _
      have hir : i < r := by
        rcases hE.2 with h | ⟨h, _⟩
        · exact h
        · cases h
      have hix : i < r + L - 1 := by omega
      have hiL : i < r + L := by omega
      obtain ⟨h1, hpd, hcase⟩ :=
        dv_shape hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT hix hE.1
      rw [entry_take M 1 hiL] at h1
      refine ⟨h1, fun m hm h => hpd m (by rw [par_take M 1 i hiL]; exact hm) h.1, ?_⟩
      rcases hcase with ⟨h2', hu, hk, hkd⟩ | ⟨h2', Lc, K, j, k, hch, hjb, hchj, hkd, hKnd, hLnd⟩
      · rw [entry_take M 2 hiL] at h2'
        rw [upg_take M (show i + 1 < r + L by omega)] at hu
        refine Or.inl ⟨h2', i + 1, hu, hkd, ?_⟩
        rcases Nat.lt_or_ge (i + 1) r with h | h
        · exact Or.inl h
        · exfalso
          have hie : i + 1 = r := by omega
          rw [hie] at hkd; exact hnvr hkd
      · rw [entry_take M 2 hiL] at h2'
        rw [hchT i hir] at hch
        have hjm : j ∈ children M i := by rw [hch]; simp
        have hjr := hkid i hir j hjm
        rw [col_take M (show j < r + L by omega), bump_take M hiL] at hjb
        have hjr' : j < r := by
          rcases Nat.lt_or_ge j r with h | h
          · exact h
          · exfalso
            have hje : j = r := by omega
            rw [hje] at hjb
            have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
            omega
        rw [hchT j hjr'] at hchj
        have hkm : k ∈ children M j := by rw [hchj]; simp
        have hkr := hkid j hjr' k hkm
        refine Or.inr ⟨h2', Lc, K, j, k, hch, hjb, hchj, ⟨hkd, ?_⟩, fun d hd h => hKnd d hd h.1, ?_⟩
        · rcases Nat.lt_or_ge k r with h | h
          · exact Or.inl h
          · exact Or.inr ⟨rfl, by omega⟩
        · intro d hd hdb e he h
          have hdm : d ∈ children M i := by rw [hch]; simp [hd]
          have hdr := hkid i hir d hdm
          have hdr' : d < r := by
            rcases Nat.lt_or_ge d r with h' | h'
            · exact h'
            · exfalso
              have hde : d = r := by omega
              rw [hde] at hdb
              have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hdb)
              omega
          exact (hLnd d hd e (by rw [hchT d hdr']; exact he)).2 h.1)
    (fun i hE => single_o hCN hGN (by
      have : i ≤ r := by rcases hE.2 with h | ⟨_, h⟩ <;> omega
      rw [hlN]; omega))
    (fun i hE => hGN.ot_v i (by
      have : i ≤ r := by rcases hE.2 with h | ⟨_, h⟩ <;> omega
      rw [hlN]; omega))
    (by
      intro i Lc c' R _ _ _ _ hc'
      right; right
      rw [hc']; intro s hs; exact absurd hs (hrArg s))
    hEc

/-! ## The class theorem -/

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` restricted to class upg.** -/
def HCntRoot2Upg : Prop :=
  ∀ A, Std A → A ≠ SRO → A ≠ [] → col A (A.length - 1) ≠ (0, 0, 0) → lastTy A = 2 → UpgCls A →
    ∀ tA, Val A tA → ∀ a b, SuccAt a b tA → ∀ ρA rkA, Cons A ρA → Rk A rkA →
    ∀ k σ rk, Cons (expand A (k + 2)) σ → Rk (expand A (k + 2)) rk →
    ∀ Rt, Anc0 A Rt (A.length - 1) → col A Rt = (0, 0, 0) →
      (∀ j, Rt < j → j ≤ A.length - 1 → entry A 0 j ≠ 0) →
      fsD (ρA.o Rt) (natT k) ≤ σ.o Rt

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.WfCofC3 in
/-- **`HCntRoot2` on class upg**, from the order residuals `HDropV3`, `HFrameV3`, `Inv3V3` of every standard
matrix and `T2BelowAtV3U2` (the seed field: the upper bound at the base `(o, r)`), and from the residual
`UpgARes` of this class (the lower bound at the base). -/
theorem hCntRoot2Upg_of (hDV : HDropV3) (hF : HFrameV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hUA : T2AtV3 (fun M ρ => UpgARes M ρ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) : HCntRoot2Upg := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS hE hz ht hcls tA _ a b _ ρ rkA hC hRA k σ rk hCN hRN Rt hRA0 hR0 _
  obtain ⟨hX, hJ⟩ := sInvXJ_std hAs hS
  have hsrow : TRIO.srow A (A.length - 1) = 2 := by rw [← WfCofH1.lastTy_eq]; exact ht
  obtain ⟨r, L, hlen, hr2, hq, hux⟩ := upg_ctx hAs hS hz hsrow hcls
  have hxe : A.length - 1 = r + L := by omega
  have hrx : r < r + L := par_lt A 0 _ _ hq
  have hL : 0 < L := by omega
  have hRA0' : Anc0 A Rt (r + L) := by rw [← hxe]; exact hRA0
  -- the expansion
  set d0 := entry A 0 (r + L) - entry A 0 r with hd0def
  set d1 := entry A 1 (r + L) - entry A 1 r with hd1def
  have hlen2 : 2 ≤ A.length := by omega
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := fun h => hz ((col_zero_iff A _).mpr h)
  have hexp : ∀ m, expand A m = TRIO.gexp A r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp A m hlen2 hzT (by rw [hsrow, show A.length - 1 = r + L by omega]; exact hr2)
    rw [hsrow, show A.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  rw [hexp (k + 2)] at hCN hRN
  have hlN : (TRIO.gexp A r L d0 d1 (k + 2)).length = r + (k + 2) * L := TRIO.gexp_length hlen
  have hkL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L (by omega)
  -- the invariant and `Good3`
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have IW : Inv3W A ρ0 rk0 := coreW C0.S C0.I
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp A r L d0 d1 m) τ → Good3 (TRIO.gexp A r L d0 d1 m) τ := by
    intro m hm τ hτ
    obtain ⟨rk', hR'⟩ := rk_expand_t2 hX hJ hz hsrow I0.rank m hm
    rw [hexp m] at hR'
    have hNs : Std (TRIO.gexp A r L d0 d1 m) := by rw [← hexp m]; exact Std.exp _ hAs
    have hNne : TRIO.gexp A r L d0 d1 m ≠ [] := by
      intro h
      have hl : (TRIO.gexp A r L d0 d1 m).length = r + m * L := TRIO.gexp_length hlen
      rw [h] at hl
      have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
      simp at hl; omega
    exact hG _ τ rk' hNs (ne_SRO_of_rk hR') hNne hτ hR'
  have hGN := hGood (k + 2) (by omega) σ hCN
  have hrA : r < A.length := by omega
  -- the base: lower bound
  obtain ⟨hlt, ⟨X, hoX, hXz, hXs⟩, -⟩ :=
    base_upg hAs hS IW C0 hz hsrow hlen hr2 hq hux (hUA A ρ0 rk0 C0 hz hsrow) hGood hCN
  -- the base: upper bound, from the seed field of `T2BelowAtV3U2`
  have hB := hBXU2 A ρ0 rk0 C0 hz hsrow r L hlen hr2 (k + 2) (by omega)
    (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN (fun b j _ hj => by
      cases b
      · exact hGN.ot_v j hj
      · exact hGN.ot_o j hj)
  have hUB : σ.o r ≤ ρ0.o r := le_of_lt (hB.2.1 r (Or.inl ⟨hq, rfl⟩)).1.1
  have hBase : RO (natT k) (ρ0.o r) (σ.o r) := by
    obtain ⟨_, s', y', hs'⟩ := single_o hCN hGN (show r < (TRIO.gexp A r L d0 d1 (k + 2)).length by omega)
    refine ⟨ρ0.v r, X, s', y', hoX, hs', IW.good.ot_o r hrA, hGN.ot_o r (by omega), hXs, ?_,
      le_of_lt hlt, hUB, Or.inr hlt⟩
    rw [hoX]; intro h1; unfold one at h1
    obtain ⟨-, h2, -⟩ := T.psi.inj h1
    exact hXz h2
  have hrArg : ∀ s, ρ0.o r ≠ psi s z z := by
    intro s hs
    rw [hoX] at hs
    obtain ⟨-, h2, -⟩ := T.psi.inj hs
    exact hXz h2
  -- `Rt` is an ancestor of `r`
  have hRtr : Anc0 A Rt r := by
    apply anc0_par hRA0' _ hq
    intro hRx
    apply hz; rw [hxe, ← hRx]; exact hR0
  have h := t2_engine_upg hAs hS IW C0 hz hsrow hlen hr2 hq hux (show 2 ≤ k + 2 by omega) hCN hGN hBase
    hrArg Rt hRtr
  rwa [(hag0 Rt (by have := hRtr.le; omega)).1] at h

end Ytosk.ALbU

#print axioms Ytosk.ALbU.t2_engine_upg
#print axioms Ytosk.ALbU.hCntRoot2Upg_of
