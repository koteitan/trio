/-
**`C1LevTM` from a frame-local statement** (2026-12-11).

`C1LevTM` (`V3C1LevM.lean`) asks that every path level of `r` in `M` is a level of `r` in `T = M.take x` (case C1).
A path level comes from a chain of rewriting frames `(k, c)` whose columns `c` are row-0 ancestors of `r` (or `r`).
So it follows from the frame-local `C1AncRw`: at every counted frame `(k, c)` of `M` with `c` a row-0 ancestor of `r`
(or `r`) that rewrites in `M`, the same frame of `T` exists, has the same `v(k)` and the same earlier counted values,
and rewrites in `T`.  The frame of `T` is proved (`anc_frame_take`: `c ≤ r < q`, so `c` stays counted); what is left
is the value statement `C1AncRwV`: at such a frame, a rewrite in `M` is a rewrite in `T`.  Its subscript part is proved
too (`c1AncRwV_of_Y`: a nonzero argument in `T` keeps `v`), so the residual is `C1AncRwY`: `B < y ⇒ B < y′` for the
arguments `y`, `y′` of `o_M(c)`, `o_T(c)`.  Measured (agents/.../c1-lev-t, `probe_mt_anc.py`): at every such frame, also above frames that
do not rewrite and above uncounted links, a rewrite in `M` is a rewrite in `T`, except at one frame of 2,449,431
matrices: on the standard matrix (0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)(2,2,1)
(3,2,1)(4,1,0)(3,2,1) the frame `(0, r)`, `r = 7`, has `B = y′`.  So `C1AncRw`, `C1AncRwV`, `C1AncRwY` are false
(2026-12-11), and so was the former form of `C1LevTM`; `C1LevTM` now has the alternative `C1DomAt`.
-/
import Ytosk.V3C1LevM

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **Residual (t2, C1), frame-local:** a counted frame `(k, c)` of `M` with `c` a row-0 ancestor of `r` (or `r`)
that rewrites in `M` is a frame of `M.take x` with the same `v(k)` and earlier counted values, and rewrites there. -/
def C1AncRw (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ k (Lc : List Nat) c (R : List Nat) s y, CL M k = Lc ++ c :: R → Anc0 M c r → ρ.o c = psi s y z →
      (lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v k) z z) (psi s y z) = true) →
      ∃ (R' : List Nat) (s' y' : T), CL (M.take (r + L)) k = Lc ++ c :: R' ∧ τ.v k = ρ.v k ∧
        Lc.map τ.o = Lc.map ρ.o ∧ τ.o c = psi s' y' z ∧
        (lt (spArg (τ.v k) z (sumN (Lc.map τ.o))) y' = true ∧ lt (psi (τ.v k) z z) (psi s' y' z) = true)

/-- **A counted frame of `M` at a row-0 ancestor of `r` (or `r`) is a frame of `M.take x`** (case `q ≠ r`), with the same
`v(k)` and the same earlier counted values: `c ≤ r < q`, so `c` is not the row-0 parent `q` of `x` and stays counted
(`counted_take_of` at `q`); the counted children of `M.take x` are a prefix of those of `M` (`cl_prefix`). -/
theorem anc_frame_take {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {τ : Valn} (hτ : Cons (M.take (r + L)) τ)
    {k : Nat} {Lc : List Nat} {c : Nat} {R : List Nat} (hcl : CL M k = Lc ++ c :: R) (hanc : Anc0 M c r) :
    ∃ R', CL (M.take (r + L)) k = Lc ++ c :: R' ∧ τ.v k = ρ.v k ∧ Lc.map τ.o = Lc.map ρ.o := by
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hpq : par M 0 q = some r := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hcr : c ≤ r := hanc.le
  have hcCL : c ∈ CL M k := by rw [hcl]; simp
  have hcc := cl_mem_children hcCL
  have hkc : k < c := (mem_children hcc).1
  have hcnt : Counted M k c := by unfold CL at hcCL; simpa using (List.mem_filter.mp hcCL).2
  have hL' : 0 < r + L - q := by omega
  have hlen' : q + (r + L - q) + 1 = M.length := by omega
  have hp' : par M 0 (q + (r + L - q)) = some q := by rw [show q + (r + L - q) = r + L by omega]; exact hq
  have hcntT' := counted_take_of hlen' hL' hp' (show c < q + (r + L - q) by omega) (by omega) hcnt (by omega)
  rw [show q + (r + L - q) = r + L by omega] at hcntT'
  have hccT : c ∈ children (M.take (r + L)) k := by
    rw [children_take, List.mem_filter]; exact ⟨hcc, by simp; omega⟩
  have hcT : c ∈ CL (M.take (r + L)) k := by
    unfold CL; exact List.mem_filter.mpr ⟨hccT, by simpa using hcntT'⟩
  obtain ⟨Tl, hTl⟩ := cl_prefix (show r + L + 1 = M.length from hlen) I.r0p I.z2 I.sd I.z1 I.uat
    (show k < r + L by omega)
  have hcLc : c ∉ Lc := by
    intro h
    have hs := cl_sorted M k
    rw [hcl] at hs
    have := (List.pairwise_append.mp hs).2.2 c h c (by simp)
    omega
  rw [hTl] at hcl
  obtain ⟨R', hR'⟩ : ∃ R', CL (M.take (r + L)) k = Lc ++ c :: R' := by
    rcases List.append_eq_append_iff.mp hcl with ⟨a', hA, _⟩ | ⟨c', hl1, hc'⟩
    · exact absurd (by rw [hA]; exact List.mem_append_left _ hcT) hcLc
    · cases c' with
      | nil => simp at hl1; rw [hl1] at hcT; exact absurd hcT hcLc
      | cons e c'' =>
        simp at hc'
        obtain ⟨rfl, _⟩ := hc'
        exact ⟨c'', hl1⟩
  have hRk : Rk (M.take (r + L)) rk := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (r + L) (by omega)
  obtain ⟨hv, hLm, _⟩ := frame_take (show r + L + 1 = M.length from hlen) I.r0p I.z2 I.sd I.z1 I.uat I.uab
    I.cons I.good hτ hRk (show k < r + L by omega) hR'
  exact ⟨R', hR', hv, hLm⟩

/-- **Residual (t2, C1), values only:** at a counted frame `(k, c)` of `M` and of `M.take x` with `c` a row-0 ancestor
of `r` (or `r`), the same `v(k)` and the same earlier counted values, a rewrite in `M` is a rewrite in `M.take x`. -/
def C1AncRwV (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ k (Lc : List Nat) c (R R' : List Nat) s y s' y', CL M k = Lc ++ c :: R → CL (M.take (r + L)) k = Lc ++ c :: R' →
      Anc0 M c r → ρ.o c = psi s y z → τ.o c = psi s' y' z →
      (lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v k) z z) (psi s y z) = true) →
      (lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y' = true ∧ lt (psi (ρ.v k) z z) (psi s' y' z) = true)

theorem c1AncRw_of_V {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1AncRwV M ρ) :
    C1AncRw M ρ := by
  intro r L hlen hr q hq hqr hncl hupg τ hτ k Lc c R s y hcl hanc hsy ht
  obtain ⟨R', hR', hv, hLm⟩ := anc_frame_take C hlen hr hq hqr hτ hcl hanc
  have hτG : ∃ s' y', τ.o c = psi s' y' z := by
    have I := coreW C.S C.I
    have hrx : r < r + L := par_lt M 2 _ _ hr
    have hx1 : M.length - 1 = r + L := by omega
    have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
    have hG := good3_take_anyV3U I (C.drop (by omega)) (by omega) hτ'
    rw [hx1] at hG
    have hcT : c ∈ CL (M.take (r + L)) k := by rw [hR']; simp
    have hkT : k < (M.take (r + L)).length := by
      have h1 := (mem_children (cl_mem_children hcT)).1; have h2 := (mem_children (cl_mem_children hcT)).2; omega
    obtain ⟨hsT, _⟩ := cl_vals hτ hG hkT
    rw [hR'] at hsT
    exact (hsT (τ.o c) (by simp)).2
  obtain ⟨s', y', hsy'⟩ := hτG
  refine ⟨R', s', y', hR', hv, hLm, hsy', ?_⟩
  rw [hv, hLm]
  exact h r L hlen hr q hq hqr hncl hupg τ hτ k Lc c R R' s y s' y' hcl hR' hanc hsy hsy' ht

/-- **Residual (t2, C1), the argument only:** at a counted frame `(k, c)` of `M` and of `M.take x` with `c` a row-0
ancestor of `r` (or `r`), if `o_M(c) = ψ_s(y)` rewrites in `M` (`B < y` and `ψ_{v(k)}(0) < ψ_s(y)`, `B` the state before
`c`), then `B < y′` for `o_T(c) = ψ_{s′}(y′)`. -/
def C1AncRwY (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ →
    ∀ k (Lc : List Nat) c (R R' : List Nat) s y s' y', CL M k = Lc ++ c :: R → CL (M.take (r + L)) k = Lc ++ c :: R' →
      Anc0 M c r → ρ.o c = psi s y z → τ.o c = psi s' y' z →
      lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true → lt (psi (ρ.v k) z z) (psi s y z) = true →
      lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y' = true

/-- **`C1AncRwV` from `C1AncRwY`:** the subscripts agree (a nonzero argument in `M.take x` keeps `v`,
`new_rewrite_same_vNC` with the drop lemma `DropV3`), so the second condition of the rewrite carries over. -/
theorem c1AncRwV_of_Y {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1AncRwY M ρ) :
    C1AncRwV M ρ := by
  intro r L hlen hr q hq hqr hncl hupg τ hτ k Lc c R R' s y s' y' hcl hclT hanc hsy hsy' ht
  have hy' := h r L hlen hr q hq hqr hncl hupg τ hτ k Lc c R R' s y s' y' hcl hclT hanc hsy hsy' ht.1 ht.2
  refine ⟨hy', ?_⟩
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hcr : c ≤ r := hanc.le
  have hcx : c < r + L := by omega
  have hRk : Rk (M.take (r + L)) rk := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab (r + L) (by omega)
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rk) := cons_of_rk hRk
  have hD := (C.drop (by omega)).1
  rw [show M.length - 1 = r + L by omega] at hD
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PVnc M ρ (drop1 M (r + L) rk) i :=
    fun i hi => ⟨(hD i hi).1, (hD i hi).2.toNC⟩
  have hcT : c < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hag := agree_of_cons hτ hC1 hRk c hcT
  have hsy1 : (drop1 M (r + L) rk).o c = psi s' y' z := by rw [← hag.1]; exact hsy'
  have hv1 := new_rewrite_same_vNC (show r + L + 1 = M.length from hlen) I.r0p I.z2 I.sd I.z1 I.uat I.uab
    I.cons I.good hC1 hRk hdrop hcx hsy1 (ne_z_of_lt hy')
  have hvc : τ.v c = ρ.v c := by rw [hag.2]; exact hv1
  obtain ⟨y0, hy0⟩ := o_psi_sub hτ hcT
  rw [hsy'] at hy0; simp only [psi.injEq] at hy0
  obtain ⟨y1, hy1⟩ := o_psi_sub I.cons (show c < M.length by omega)
  rw [hsy] at hy1; simp only [psi.injEq] at hy1
  have hss : s' = s := by rw [hy0.1, hy1.1, hvc]
  subst hss
  have hz : z < y' := by
    cases y' with
    | z => exact absurd rfl (ne_z_of_lt hy')
    | psi a b c => exact z_lt_psi a b c
  rcases psi_lt_psi_z_iff.mp ht.2 with h1 | ⟨h1, _⟩
  · exact psi_lt_psi_z_iff.mpr (Or.inl h1)
  · exact psi_lt_psi_z_iff.mpr (Or.inr ⟨h1, hz⟩)

/-- **A path level in `M` of a row-0 ancestor of `r` is a path level in `M.take x`**, from `C1AncRw`. -/
theorem pathLv_M_T {M : Mat} {ρ : Valn} (h : C1AncRw M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hupg : upg M (r + L - 1) = none) {τ : Valn} (hτ : Cons (M.take (r + L)) τ) :
    ∀ c u, PathLvAll M ρ c u → Anc0 M c r → PathLvAll (M.take (r + L)) τ c u := by
  have hpar : ∀ {k c : Nat} {Lc R : List Nat}, CL M k = Lc ++ c :: R → par M 0 c = some k := by
    intro k c Lc R hcl
    exact (mem_children_iff.mp (cl_mem_children (show c ∈ CL M k by rw [hcl]; simp))).2
  intro c u hP
  induction hP with
  | top hcl hsy ht =>
    intro hanc
    obtain ⟨R', s', y', hclT, hv, hLm, hsy', ht'⟩ :=
      h r L hlen hr q hq hqr hncl hupg τ hτ _ _ _ _ _ _ hcl hanc hsy ht
    rw [← hv]
    exact PathLvAll.top hclT hsy' ht'
  | step hcl hsy ht _ ih =>
    intro hanc
    obtain ⟨R', s', y', hclT, hv, hLm, hsy', ht'⟩ :=
      h r L hlen hr q hq hqr hncl hupg τ hτ _ _ _ _ _ _ hcl hanc hsy ht
    exact PathLvAll.step hclT hsy' ht' (ih ((anc0_of_par M 0 _ _ (hpar hcl)).trans hanc))

theorem c1LevTM_of_anc {M : Mat} {ρ : Valn} (h : C1AncRw M ρ) : C1LevTM M ρ := by
  intro r L hlen hr q hq hqr hncl hupg τ hτ u hu _
  exact Or.inl (Or.inr (pathLv_M_T h hlen hr hq hqr hncl hupg hτ r u hu (Anc0.refl r)))

theorem c1LevTM_of_ancAt (h : T2AtV3 (fun M ρ => C1AncRw M ρ)) : T2AtV3 (fun M ρ => C1LevTM M ρ) :=
  fun M ρ rk C hz h2 => c1LevTM_of_anc (h M ρ rk C hz h2)

theorem c1LevTM_of_ancV (h : T2AtV3 (fun M ρ => C1AncRwV M ρ)) : T2AtV3 (fun M ρ => C1LevTM M ρ) :=
  fun M ρ rk C hz h2 => c1LevTM_of_anc (c1AncRw_of_V C (h M ρ rk C hz h2))

theorem c1LevTM_of_ancY (h : T2AtV3 (fun M ρ => C1AncRwY M ρ)) : T2AtV3 (fun M ρ => C1LevTM M ρ) :=
  fun M ρ rk C hz h2 => c1LevTM_of_anc (c1AncRw_of_V C (c1AncRwV_of_Y C (h M ρ rk C hz h2)))

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR14 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR14 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hAnc : T2AtV3 (fun M ρ => ACpF.C1AncRwV M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL hAnc hLast2 hCopy hKG3

/-- **The top theorem with `C1AncRwV`** (2026-12-11): `res69` with `C1LevTM` derived from the frame-local value
statement `C1AncRwV` (`c1LevTM_of_ancV`: the frame of `M.take x` is `anc_frame_take`). -/
theorem translation_order_res70
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res69 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (c1LevTM_of_ancV hAnc) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res80
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res79 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (c1LevTM_of_ancV hAnc) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR14 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR14 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hAncY : T2AtV3 (fun M ρ => ACpF.C1AncRwY M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL hAncY hLast2 hCopy hKG3

/-- **The top theorem with `C1AncRwY`** (2026-12-11): `res69` with `C1LevTM` derived from `C1AncRwY`, which asks only
`B < y ⇒ B < y′` at the counted frames above `r` (`c1LevTM_of_ancY`). -/
theorem translation_order_res71
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res69 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (c1LevTM_of_ancY hAncY) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res81
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res79 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR14 hInL
    (c1LevTM_of_ancY hAncY) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.ACpF.pathLv_M_T
#print axioms Ytosk.ACpF.c1LevTM_of_anc
#print axioms Ytosk.ACpF.anc_frame_take
#print axioms Ytosk.ACpF.c1AncRw_of_V
#print axioms Ytosk.ACpF.c1AncRwV_of_Y
#print axioms Ytosk.V3Main.SeedPF.translation_order_res70
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res80
#print axioms Ytosk.V3Main.SeedPF.translation_order_res71
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res81
