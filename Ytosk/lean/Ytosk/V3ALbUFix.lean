/-
**t = 2, class upg: the chain inside the subtree of `r`, static facts (2026-11-15, agent LbU).**

`M` of class upg (`q = r`, `x − 1` upgrades to `x`), `T = M.take x`, `τ = drop1 M x rk` its valuation,
`V = v_M(r)`, `σ = sh V (V + 1)`. `D = DepX T (x − 1)` (the calls that reach `o(x − 1)` in `T`).

- `upg_T_ctx`  : the context of `T` (valuation, invariants, the last column, `v(r)` and `v(x − 1)` not in `D`).
- `chgX_sub`   : a call before `x` that changes between `M` and `T` (`ChgX M x`) is in `D` or is `(v, x − 1)`.
- `off_chain`  : off `D` (and off `(v, x − 1)`), `τ` has the values of `ρ`.
- `chain_high` : a column `i > r` with a call in `D` is in the high region `HighD M r i`.
- `tvis_of`    : a column whose parent is `r` or high is visible (`TVis`).
- `fix_o`, `fix_v` : a visible column off `D` is fixed by `σ` (`sv_main`, V3SVFix).
-/
import Ytosk.V3ALbUSub

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- A column whose row-1 parent is `r` or high is high. -/
theorem highD_of_par1 {M : Mat} {r i m : Nat} (hm : par M 1 i = some m) (h : m = r ∨ HighD M r m) :
    HighD M r i := by
  obtain ⟨hmi, hlt, he1, hbet⟩ := par1_facts hm
  rcases h with rfl | hH
  · refine ⟨hmi, by omega, fun q hrq hqi hqr => ?_⟩
    by_cases hqi' : q = i
    · rw [hqi']; exact he1
    · have := hbet q hrq hqi hqr hqi'; omega
  · have he1m : entry M 1 r < entry M 1 m := hH.2.2 m hH.1 (Anc0.refl m) (fun h => hH.2.1 h.symm)
    refine ⟨hH.1.trans hmi, by have := hH.1.le; omega, fun q hrq hqi hqr => ?_⟩
    rcases anc0_total hqi hmi with hqm | hmq
    · exact hH.2.2 q hrq hqm hqr
    · by_cases hqm : q = m
      · rw [hqm]; exact he1m
      · by_cases hqi' : q = i
        · rw [hqi']; omega
        · have := hbet q hmq hqi hqm hqi'; omega

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
  (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
  (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
  {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
include hM hS I Ctx hz h2 hlen hr hq hux

/-- **The context of `T = M.take x`** in the class upg. -/
theorem upg_T_ctx :
    Cons (M.take (r + L)) (drop1 M (r + L) rk) ∧ Rk (M.take (r + L)) rk ∧
    Good3 (M.take (r + L)) (drop1 M (r + L) rk) ∧ SInv (M.take (r + L)) ∧
    SInvX (M.take (r + L)) ∧ RowJ (M.take (r + L)) ∧
    r + L - 1 + 1 = (M.take (r + L)).length ∧ entry (M.take (r + L)) 2 (r + L - 1) = 0 ∧
    (∃ q', par (M.take (r + L)) 0 (r + L - 1) = some q') ∧
    ¬ DepX (M.take (r + L)) (r + L - 1) false r ∧
    ¬ DepX (M.take (r + L)) (r + L - 1) false (r + L - 1) ∧
    (drop1 M (r + L) rk).v r = ρ.v r := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hlen2 : 2 ≤ M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 I (Ctx.drop hlen2) hlen
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hxT : r + L - 1 + 1 = (M.take (r + L)).length := by rw [hlT]; omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp1 : expand M 1 = TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) 1 := by
    have h := expand_eq_gexp M 1 hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hTs : Std (M.take (r + L)) := by
    rw [← gexp_one_gen (d0 := entry M 0 (r + L) - entry M 0 r) (d1 := entry M 1 (r + L) - entry M 1 r) hlen,
      ← hexp1]
    exact Std.exp 1 hM
  have hTne := ne_SRO_of_rk hR0
  have ST := sInv_std hTs hTne
  obtain ⟨hXT, hJT⟩ := sInvXJ_std hTs hTne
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
  have hnvx : ¬ DepX (M.take (r + L)) (r + L - 1) false (r + L - 1) := fun h => by
    have h1 := (WfQnL4.depX_rk hR0 (show r + L - 1 < (M.take (r + L)).length by omega) h).2
    have h2' := (hR0 (r + L - 1) (by omega)).1
    omega
  have hvr := (sv_children_ctxV3 hM hS I Ctx hlen hr hq hux hC0).2.1
  exact ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩

/-- **A changed call before `x`** is in `D` or is `(v, x − 1)`. -/
theorem chgX_sub {b : Bool} {i : Nat} (h : ChgX M (r + L) b i) : i < r + L →
    DepX (M.take (r + L)) (r + L - 1) b i ∨ (b = false ∧ i = r + L - 1) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have htP := topP_sv hlen I.z2 I.z1 hr hq hux
  obtain ⟨-, hcntT⟩ := sv_cnt hM hS I hz h2 hlen hr hq hux htP (le_refl 2)
  have hrx : r < r + L := par_lt M 0 _ _ hq
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < M.length by omega) hr
  obtain ⟨hp1x, -, he2l⟩ := sv_last_facts I hlen hr hux
  have hxbr : col M (r + L) ≠ bump M r := fun h => by
    have := e1_of_col (show col M (r + L) = (entry M 0 r + 1, entry M 1 r, 1) from h); omega
  have hxunc : isUpg M (r + L) = true ∧ topped M (r + L) = true := by
    refine ⟨?_, ?_⟩
    · unfold isUpg
      rw [List.any_eq_true]
      exact ⟨r + L - 1, List.mem_range.mpr (by omega), by simpa using hux⟩
    · unfold topped; rw [children_last hlen]; rfl
  have hmemT : ∀ {i c : Nat}, c ∈ children M i → c < r + L → c ∈ children (M.take (r + L)) i := by
    intro i c hc hcx; rw [children_take]; exact List.mem_filter.mpr ⟨hc, by simpa using hcx⟩
  induction h with
  | leaf => intro h; omega
  | supg _ => intro _; exact Or.inr ⟨rfl, rfl⟩
  | @scnt i c hc hcx hn => intro hi; exact absurd (hcntT i c hi hcx) hn
  | @snb i h1 h2' hxi hb =>
    intro hi
    exfalso
    have hpi := (mem_children_iff.mp hxi).2
    rw [hq] at hpi; cases hpi
    exact hxbr hb
  | @ochild i c hc hcb hcu _ ih =>
    intro hi
    have hcx : c < r + L := by
      by_contra h'
      have hce : c = r + L := by have := (mem_children hc).2; omega
      rw [hce] at hcu; exact hcu hxunc
    rcases ih hcx with h | ⟨h, _⟩
    · have hcT := (hcntT i c hi hcx).mpr ⟨hcb, hcu⟩
      exact Or.inl (DepX.ochild (hmemT hc hcx) hcT.1 hcT.2 h)
    · cases h
  | @ov i _ ih =>
    intro hi
    rcases ih hi with h | ⟨_, h⟩
    · exact Or.inl (DepX.ov h)
    · left; rw [h]; exact DepX.leaf
  | @vpar i m h1 hp _ ih =>
    intro hi
    have hmi := par_lt M 1 i m hp
    rcases ih (by omega) with h | ⟨_, h⟩
    · exact Or.inl (DepX.vpar (by rw [entry_take M 1 hi]; exact h1)
        (by rw [par_take M 1 i hi]; exact hp) h)
    · omega
  | @vupg i k h1 h2' hu _ ih =>
    intro hi
    by_cases hix : i = r + L - 1
    · exact Or.inr ⟨rfl, hix⟩
    · obtain ⟨m, _, _, hcol, hcase⟩ := upg_spec hu
      have hk : k < r + L := by rcases hcase with h | ⟨_, h⟩ <;> omega
      rcases ih hk with h | ⟨_, h⟩
      · exact Or.inl (DepX.vupg (by rw [entry_take M 1 hi]; exact h1)
          (by rw [entry_take M 2 hi]; exact h2')
          (by rw [upg_take M (show i + 1 < r + L by omega)]; exact hu) h)
      · exfalso
        have := e2_of_col hcol
        rw [h] at this; omega
  | @vbump i j k h1 h2' hj hjb hk _ ih =>
    intro hi
    have hkx : k < r + L := by
      by_contra h'
      have hke : k = r + L := by have := (mem_children hk).2; omega
      have hpk := (mem_children_iff.mp hk).2
      rw [hke, hq] at hpk; cases hpk
      have := e2_of_col (show col M r = (entry M 0 i + 1, entry M 1 i, 1) from hjb)
      omega
    have hjx : j < r + L := by have := (mem_children hk).1; omega
    rcases ih hkx with h | ⟨h, _⟩
    · exact Or.inl (DepX.vbump (by rw [entry_take M 1 hi]; exact h1)
        (by rw [entry_take M 2 hi]; exact h2')
        (hmemT hj hjx) (by rw [col_take M hjx, bump_take M hi]; exact hjb) (hmemT hk hkx) h)
    · cases h

/-- **Off the chain** (and off `(v, x − 1)`) the values of `T` are those of `M`. -/
theorem off_chain : ∀ i, i < r + L →
    (¬ DepX (M.take (r + L)) (r + L - 1) true i → (drop1 M (r + L) rk).o i = ρ.o i) ∧
    (¬ DepX (M.take (r + L)) (r + L - 1) false i → i ≠ r + L - 1 →
      (drop1 M (r + L) rk).v i = ρ.v i) := by
  obtain ⟨hC0, hR0, -⟩ := upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  intro i hi
  have h := chg_off hlen I.cons I.good hC0 hR0 i hi
  refine ⟨fun hn => h.1 (fun hc => ?_), fun hn hne => h.2 (fun hc => ?_)⟩
  · rcases chgX_sub hM hS I Ctx hz h2 hlen hr hq hux hc hi with h' | ⟨h', _⟩
    · exact hn h'
    · cases h'
  · rcases chgX_sub hM hS I Ctx hz h2 hlen hr hq hux hc hi with h' | ⟨_, h'⟩
    · exact hn h'
    · exact hne h'

/-- **The chain columns inside the subtree of `r` are high.** -/
theorem chain_high : ∀ n i, r + L - i ≤ n → r < i → i < r + L →
    (DepX (M.take (r + L)) (r + L - 1) false i → HighD M r i) ∧
    (DepX (M.take (r + L)) (r + L - 1) true i → HighD M r i) := by
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  obtain ⟨hp1x, -, he2l⟩ := sv_last_facts I hlen hr hux
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hparT : ∀ {c p : Nat}, c ∈ children (M.take (r + L)) p → par M 0 c = some p := by
    intro c p hc
    have h1 := (mem_children_iff.mp hc).2
    have h2' := (mem_children hc).2
    rwa [par_take M 0 c (by omega)] at h1
  intro n
  induction n with
  | zero => intro i h1 h2' h3; omega
  | succ n ih =>
    intro i hn hri hiL
    have hAi : Anc0 M r i := anc_between hA i (by omega) (by omega)
    have hv : DepX (M.take (r + L)) (r + L - 1) false i → HighD M r i := by
      intro hd
      have hix : i < r + L - 1 := by
        rcases Nat.lt_or_ge i (r + L - 1) with h | h
        · exact h
        · exfalso
          have hie : i = r + L - 1 := by omega
          rw [hie] at hd; exact hnvx hd
      obtain ⟨h1, hpd, hcase⟩ :=
        dv_shape hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT hix hd
      rcases hcase with ⟨h2', hu, hk, hkd⟩ | ⟨h2', Lc, K, j, k, hch, hjb, hchj, hkd, _, _⟩
      · rw [upg_take M (show i + 1 < r + L by omega)] at hu
        have hH := (ih (i + 1) (by omega) (by omega) (by omega)).1 hkd
        obtain ⟨m, hm1, hm2, _, _⟩ := upg_spec hu
        obtain ⟨m', hm', hmr⟩ := high_par1 I.e00 I.r01 hH
        rw [hm2] at hm'; cases hm'
        exact highD_of_par1 hm1 hmr
      · have hjm : j ∈ children (M.take (r + L)) i := by rw [hch]; simp
        have hkm : k ∈ children (M.take (r + L)) j := by rw [hchj]; simp
        have hij := (mem_children hjm).1
        have hjk := (mem_children hkm).1
        have hkl := (mem_children hkm).2
        have hH := (ih k (by omega) (by omega) (by omega)).2 hkd
        exact highD_of_anc hH hAi (Anc0.step (hparT hkm) (Anc0.step (hparT hjm) (Anc0.refl i)))
          (by omega)
    refine ⟨hv, fun hd => ?_⟩
    by_cases hix : i = r + L - 1
    · rw [hix]; exact highD_of_par1 hp1x (Or.inl rfl)
    · have hix' : i < r + L - 1 := by omega
      rcases oShapeD_of_oShape hix' hd
        (hOS_t1 hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT i hix' hd)
        with ⟨hvd, _⟩ | ⟨_, Lc, c', R, hch, _, _, _, _, hcd⟩
      · exact hv hvd
      · have hcm : c' ∈ children (M.take (r + L)) i := by rw [hch]; simp
        have hic := (mem_children hcm).1
        have hcl := (mem_children hcm).2
        have hH := (ih c' (by omega) (by omega) (by omega)).2 hcd
        exact highD_of_anc hH hAi (Anc0.step (hparT hcm) (Anc0.refl i)) (by omega)

/-- **A column whose parent is `r` or high is visible.** -/
theorem tvis_of {d : Nat} (hrd : r < d) (hdx : d < r + L)
    (hp : ∀ p, par M 0 d = some p → p = r ∨ HighD M r p) :
    TVis (M.take (r + L)) (drop1 M (r + L) rk) r (r + L) d := by
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  refine ⟨hrd, hdx, fun p hrp hpd hne => ?_⟩
  have hpdM : Anc0 M p d := WfTerm.anc0_of_take hpd hdx
  have hAd : Anc0 M r d := anc_between hA d (by omega) (by omega)
  obtain ⟨p0, hp0⟩ := par0_of_anc hAd (by omega)
  have hpp0 : Anc0 M p p0 := anc0_par hpdM hne hp0
  have hpl : p < r + L := by have := hpdM.le; omega
  have hpH : HighD M r p := by
    rcases hp p0 hp0 with h | h
    · exfalso; rw [h] at hpp0; have := hpp0.le; omega
    · exact highD_of_anc h (anc_between hA p (by omega) (by omega)) hpp0 (by omega)
  exact (high_v I.e00 I.r01 (show r + L ≤ M.length by omega) hC0 hG0 hR0 rfl p hpl hpH).1

/-- **A visible column off the chain has `o` fixed by `σ`.** -/
theorem fix_o {d : Nat} (hT : TVis (M.take (r + L)) (drop1 M (r + L) rk) r (r + L) d)
    (hnd : ¬ DepX (M.take (r + L)) (r + L - 1) true d) :
    sh (ρ.v r) (succ (ρ.v r)) ((drop1 M (r + L) rk).o d) = (drop1 M (r + L) rk).o d := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have h := (sv_main hX hJ I hlen hr hq hux hXT hJT hC0 hG0 hR0 (rk true d) d hT).1 (le_refl _)
  rw [hvr] at h
  rcases h with h | ⟨hc, _⟩
  · exact h
  · rcases chgX_sub hM hS I Ctx hz h2 hlen hr hq hux hc hT.2.1 with h' | ⟨h', _⟩
    · exact absurd h' hnd
    · cases h'

/-- **A visible column off the chain (other than `x − 1`) with `v > V` has `v` fixed by `f`.** -/
theorem fix_v {d : Nat} (hT : TVis (M.take (r + L)) (drop1 M (r + L) rk) r (r + L) d)
    (hVd : ρ.v r < (drop1 M (r + L) rk).v d)
    (hnd : ¬ DepX (M.take (r + L)) (r + L - 1) false d) (hdx : d ≠ r + L - 1) :
    shf (ρ.v r) (succ (ρ.v r)) ((drop1 M (r + L) rk).v d) = (drop1 M (r + L) rk).v d := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨hC0, hR0, hG0, ST, hXT, hJT, hxT, he2T, ⟨q', hqT⟩, hnvr, hnvx, hvr⟩ :=
    upg_T_ctx hM hS I Ctx hz h2 hlen hr hq hux
  have h := (sv_main hX hJ I hlen hr hq hux hXT hJT hC0 hG0 hR0 (rk false d) d hT).2 (le_refl _)
    (by rw [hvr]; exact hVd)
  rw [hvr] at h
  rcases h with h | ⟨hc, _⟩
  · exact h
  · rcases chgX_sub hM hS I Ctx hz h2 hlen hr hq hux hc hT.2.1 with h' | ⟨_, h'⟩
    · exact absurd h' hnd
    · exact absurd h' hdx

end

end Ytosk.ALbU

#print axioms Ytosk.ALbU.chgX_sub
#print axioms Ytosk.ALbU.off_chain
#print axioms Ytosk.ALbU.chain_high
#print axioms Ytosk.ALbU.tvis_of
#print axioms Ytosk.ALbU.fix_o
#print axioms Ytosk.ALbU.fix_v
