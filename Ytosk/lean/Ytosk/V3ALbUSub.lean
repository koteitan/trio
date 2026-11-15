/-
**t = 2, class upg: the engine inside the subtree of `r` (2026-11-15, agent LbU).**

`M` of class upg (`q = r`, `x − 1` upgrades to `x`), `T = M.take x`. The calls of the columns `r ≤ i < x` that
reach `o(x − 1)` in `T` (`ES`) form the chain from the leaf `x − 1` up to `(o, r)`. `upg_sub_engine` runs
`lb_engine_chain'` (V3ALbESet, agent LbE) on this chain for an arbitrary second valuation `ν`:
if `ν` has the values of `ρ` off the chain (and off `(v, x − 1)`), satisfies the equations of `M` at the calls of
the chain other than the base `(o, x − 1)`, and the sandwich holds at the base, then it holds at `(o, r)`.
The shapes are those of `T` (`hOS_t1`, `dv_shape`); at `r` the last child `x` of `M` is not counted.
-/
import Ytosk.V3ALbUBase
import Ytosk.V3ALbESet

namespace Ytosk.ALbU
open T Classical Ytosk Ytosk.LB Ytosk.WfQrL1 Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The chain in the subtree of `r`**: the calls at the columns `r ≤ i < x` that reach `o(x − 1)` in
`M.take x`. -/
def ES (M : Mat) (r L : Nat) : Bool → Nat → Prop := fun b i =>
  DepX (M.take (r + L)) (r + L - 1) b i ∧ r ≤ i ∧ i < r + L

/-- The calls of the subtree that may change: the chain and `(v, x − 1)`. -/
def DS (M : Mat) (r L : Nat) : Bool → Nat → Prop := fun b i =>
  ES M r L b i ∨ (b = false ∧ i = r + L - 1)

/-- **The engine on the chain of the subtree of `r`**, for a second valuation `ν`. -/
theorem upg_sub_engine {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hux : upg M (r + L - 1) = some (r + L))
    {ν : Valn} {η : T}
    (hOffO : ∀ i, i < r + L → ¬ DS M r L true i → ν.o i = ρ.o i)
    (hOffV : ∀ i, i < r + L → ¬ DS M r L false i → ν.v i = ρ.v i)
    (hBase : RO η (ρ.o (r + L - 1)) (ν.o (r + L - 1)))
    (hBz : ∀ s, ρ.o (r + L - 1) = psi s z z → ∃ s', ν.o (r + L - 1) = psi s' z z)
    (hEo : ∀ i, ES M r L true i → i ≠ r + L - 1 → ν.o i = oRhs M ν i)
    (hEv : ∀ i, ES M r L false i → ν.v i = vRhs M ν i)
    (hSo : ∀ i, ES M r L true i → Single (ν.o i))
    (hSv : ∀ i, ES M r L false i → isOT (ν.v i) = true) :
    RO η (ρ.o r) (ν.o r) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have htP := topP_sv hlen I.z2 I.z1 hr hq hux
  obtain ⟨-, hcntT⟩ := sv_cnt hM hS I hz h2 hlen hr hq hux htP (le_refl 2)
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hL0 : 0 < L := by omega
  have hrM : r < M.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (show r + L < M.length by omega) hr
  have hrx1 : r ≠ r + L - 1 := rx_of_sv hlen I.z2 I.z1 hr hux
  -- the prefix `T = M.take x`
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
  have hnvx : ¬ DepX (M.take (r + L)) (r + L - 1) false (r + L - 1) := fun h => by
    have h1 := (WfQnL4.depX_rk hR0 (show r + L - 1 < (M.take (r + L)).length by omega) h).2
    have h2' := (hR0 (r + L - 1) (by omega)).1
    omega
  have hDr : DepX (M.take (r + L)) (r + L - 1) true r :=
    dep_anc_x ST.uat ST.z2 ST.r12 ST.bumpE2 hxT he2T (WfTerm.anc0_take hAx1 (by omega))
  -- the frames of the subtree are those of `T`
  have hkx : ∀ i, r < i → ∀ c ∈ children M i, c < r + L := by
    intro i hi c hc
    obtain ⟨hcl, hpc⟩ := mem_children_iff.mp hc
    by_contra hcx
    have hce : c = r + L := by omega
    rw [hce, hq] at hpc
    cases hpc; omega
  have hchT : ∀ i, r < i → children (M.take (r + L)) i = children M i := by
    intro i hi
    rw [children_take, List.filter_eq_self]
    intro c hc
    have := hkx i hi c hc
    simp only [decide_eq_true_eq]; exact this
  have hxc : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hq⟩
  have hchr : children M r = children (M.take (r + L)) r ++ [r + L] := by
    rw [children_take]; exact children_split_x hlen hxc
  have hxunc : isUpg M (r + L) = true ∧ topped M (r + L) = true := by
    refine ⟨?_, ?_⟩
    · unfold isUpg
      rw [List.any_eq_true]
      exact ⟨r + L - 1, List.mem_range.mpr (by omega), by simpa using hux⟩
    · unfold topped; rw [children_last hlen]; rfl
  have hcT : ∀ i d, i < r + L → d < r + L → (Counted (M.take (r + L)) i d ↔ Counted M i d) := hcntT
  have unc_of : ∀ i d, i < r + L → d < r + L →
      (col (M.take (r + L)) d = bump (M.take (r + L)) i ∨
        (isUpg (M.take (r + L)) d = true ∧ topped (M.take (r + L)) d = true)) →
      (col M d = bump M i ∨ (isUpg M d = true ∧ topped M d = true)) := by
    intro i d hi hd h
    apply not_counted_iff
    intro hc
    have hc' := (hcT i d hi hd).mpr hc
    rcases h with h | h
    · exact hc'.1 h
    · exact hc'.2 h
  have hEr : ES M r L true r := ⟨hDr, le_refl r, hrx⟩
  refine (ALbE.lb_engine_chain' (M := M) (ρ := ρ) (σ := ν) (η := η) I.cons I.good I.rank
    (D := DS M r L) (E := ES M r L) (Bo := fun i => i = r + L - 1) (Bv := fun _ => False) (X := r + L)
    (by omega) (fun b i h => h.2.2) hOffO hOffV
    (by intro i hi; rw [hi]; exact hBase)
    (by intro i h; exact h.elim)
    (fun i hE hB => hEo i hE hB)
    (fun i hE _ => hEv i hE)
    ?_ ?_ hSo hSv ?_).1 r hEr
  · -- hOS
    intro i hE hB
    have hix : i < r + L - 1 := by have := hE.2.2; omega
    have hiL : i < r + L := hE.2.2
    rcases oShapeD_of_oShape hix hE.1
      (hOS_t1 hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT i hix hE.1)
      with ⟨hv, hnc⟩ | ⟨hv, Lc, c', R, hch, hcb, hcu, hR, hLnd, hcd⟩
    · have hir : r < i := by
        rcases Nat.lt_or_ge r i with h | h
        · exact h
        · exfalso
          have hie : i = r := by have := hE.2.1; omega
          rw [hie] at hv; exact hnvr hv
      refine Or.inl ⟨⟨hv, hE.2.1, hE.2.2⟩, fun d hd => ?_⟩
      exact unc_of i d hiL (hkx i hir d hd) (hnc d (by rw [hchT i hir]; exact hd))
    · have hc'T : c' ∈ children (M.take (r + L)) i := by rw [hch]; simp
      have hc'l : c' < r + L := by have := (mem_children hc'T).2; omega
      have hic' : i < c' := (mem_children hc'T).1
      have hcM := (hcT i c' hiL hc'l).mp ⟨hcb, hcu⟩
      have hLT : ∀ d ∈ Lc, d < r + L := fun d hd => by
        have : d ∈ children (M.take (r + L)) i := by rw [hch]; simp [hd]
        have := (mem_children this).2; omega
      have hRT : ∀ d ∈ R, d < r + L := fun d hd => by
        have : d ∈ children (M.take (r + L)) i := by rw [hch]; simp [hd]
        have := (mem_children this).2; omega
      have hnD : ¬ DS M r L false i := by
        rintro (h | ⟨_, h⟩)
        · exact hv h.1
        · omega
      have hLD : ∀ d ∈ Lc, Counted M i d → ¬ DS M r L true d := by
        intro d hd hc h
        rcases h with h | ⟨h, _⟩
        · exact hLnd d hd ((hcT i d hiL (hLT d hd)).mpr hc) h.1
        · cases h
      have hEc : ES M r L true c' := ⟨hcd, by have := hE.2.1; omega, hc'l⟩
      by_cases hir : i = r
      · subst hir
        refine Or.inr ⟨hnD, Lc, c', R ++ [i + L], by rw [hchr, hch]; simp, hcM.1, hcM.2, ?_, hLD, hEc⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact unc_of i d hiL (hRT d hd) (hR d hd)
        · simp at hd; rw [hd]; exact Or.inr hxunc
      · have hir' : r < i := by have := hE.2.1; omega
        rw [hchT i hir'] at hch
        refine Or.inr ⟨hnD, Lc, c', R, hch, hcM.1, hcM.2, ?_, hLD, hEc⟩
        intro d hd
        exact unc_of i d hiL (hRT d hd) (hR d hd)
  · -- hVS
    intro i hE _
    have hir : r < i := by
      rcases Nat.lt_or_ge r i with h | h
      · exact h
      · exfalso
        have hie : i = r := by have := hE.2.1; omega
        rw [hie] at hE; exact hnvr hE.1
    have hix : i < r + L - 1 := by
      rcases Nat.lt_or_ge i (r + L - 1) with h | h
      · exact h
      · exfalso
        have hie : i = r + L - 1 := by have := hE.2.2; omega
        rw [hie] at hE; exact hnvx hE.1
    have hiL : i < r + L := hE.2.2
    obtain ⟨h1, hpd, hcase⟩ :=
      dv_shape hxT ST.r0p ST.z2 ST.sibDec ST.z1c ST.uat ST.uab he2T hqT hix hE.1
    rw [entry_take M 1 hiL] at h1
    refine ⟨h1, ?_, ?_⟩
    · intro m hm
      have hmi := par_lt M 1 i m hm
      rintro (h | ⟨_, h⟩)
      · exact hpd m (by rw [par_take M 1 i hiL]; exact hm) h.1
      · omega
    rcases hcase with ⟨h2', hu, hk, hkd⟩ | ⟨h2', Lc, K, j, k, hch, hjb, hchj, hkd, hKnd, hLnd⟩
    · rw [entry_take M 2 hiL] at h2'
      rw [upg_take M (show i + 1 < r + L by omega)] at hu
      exact Or.inl ⟨h2', i + 1, hu, hkd, by omega, by omega⟩
    · rw [entry_take M 2 hiL] at h2'
      rw [hchT i hir] at hch
      have hjm : j ∈ children M i := by rw [hch]; simp
      have hjL := hkx i hir j hjm
      have hij := (mem_children hjm).1
      rw [col_take M hjL, bump_take M hiL] at hjb
      rw [hchT j (by omega)] at hchj
      have hkm : k ∈ children M j := by rw [hchj]; simp
      have hkL := hkx j (by omega) k hkm
      have hjk := (mem_children hkm).1
      refine Or.inr ⟨h2', Lc, K, j, k, hch, hjb, hchj, ⟨hkd, by omega, hkL⟩, ?_, ?_⟩
      · intro d hd h
        rcases h with h | ⟨h, _⟩
        · exact hKnd d hd h.1
        · cases h
      · intro d hd hdb e he h
        have hdm : d ∈ children M i := by rw [hch]; simp [hd]
        have hid := (mem_children hdm).1
        rcases h with h | ⟨h, _⟩
        · exact (hLnd d hd e (by rw [hchT d (by omega)]; exact he)).2 h.1
        · cases h
  · -- hLeaf
    intro i Lc c' R _ _ _ _ hc'
    right; right
    rw [hc']; exact hBz

end Ytosk.ALbU

#print axioms Ytosk.ALbU.upg_sub_engine
