/-
**esc-with-vra: the levels above `V` of the guarded copy columns (2026-11-16, agent CpF).**

`qVRAt_sh_high` (V3ACpFHigh) transports `QVRAt` from a level `u′ > V` of a guarded column `i` of `P = M[n − 1]` to the
level `f(u′)` of its copy `i + L` in `N = M[n]`, with no frame condition (`copyFrame_VRA_high`).  So the user does not
have to refute the premise of `T2VRACopyEsc3` at such a level: it is enough to know that the level has this form.
`T2VRACopyEsc4` is `T2VRACopyEsc3` with this second way to satisfy the conclusion:

  `u` is a level of `i` in `P` (and `u ≤ V` if `i` is guarded),  or  `i` is guarded and `u = f(u′)` for a level `u′ > V`
  of `i` in `P`.

`vsmallRAll_expand_t2V3U4` is the user with this residual; `hN_of_in4`, `hN_res6`, `inv3V3_resCpF4` are the forms of
`hN_of_in3`, `hN_res4`, `inv3V3_resCpF3` with it.
-/
import Ytosk.V3ACpFHigh
import Ytosk.V3ACpFInv

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- A level of a column is a `v` of some column, hence in standard form. -/
theorem levAt_ot {P : Mat} {ρ : Valn} (hGP : Good3 P ρ) {i : Nat} {u : T} (hi : i < P.length)
    (h : LevAt P ρ i u) : isOT u = true := by
  rcases h with rfl | h
  · exact hGP.ot_v i hi
  · clear hi
    induction h with
    | @top k c Lc R s y hcl _ _ =>
      have hc : c ∈ CL P k := by rw [hcl]; simp
      have h1 := (mem_children (cl_mem_children hc)).1
      have h2 := (mem_children (cl_mem_children hc)).2
      exact hGP.ot_v k (by omega)
    | step _ _ _ _ ih => exact ih

/-- **A copy frame of `N` at the level `f(u′)`** from the frame of `P` at a level `u′ > V`, at a guarded column. -/
theorem copyFrame_VRA_high {N P : Mat} {σ ρ : Valn} {r L : Nat} {V' : T} {g : Nat → Prop}
    (hF : CopyFacts N P σ ρ r L V' g) (hCP : Cons P ρ) (hGP : Good3 P ρ) (hrP : r < P.length)
    (hV' : isOT V' = true) (hVV : ρ.v r < V')
    {i : Nat} (hri : r ≤ i) (hi : i < P.length) (hgi : g i) {u : T} (hu : isOT u = true) (hVu : ρ.v r < u)
    (hQP : ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL P i = Lc ++ c :: R →
      QVRAt (ρ.v i) (Lc.map ρ.o) (ρ.o c) u) :
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL N (i + L) = Lc ++ c :: R →
      QVRAt (σ.v (i + L)) (Lc.map σ.o) (σ.o c) (shf (ρ.v r) V' u) := by
  set V := ρ.v r with hVdef
  have hVo : isOT V = true := hGP.ot_v r hrP
  intro Lc c R h
  obtain ⟨hcl, hgc, hngc⟩ := hF i hri hi
  rw [hcl] at h
  obtain ⟨Lc0, rest, hsplit, hLc, hrest⟩ := List.map_eq_append_iff.mp h
  obtain ⟨c0, R0, hrest0, hc, _⟩ := List.map_eq_cons_iff.mp hrest
  rw [hrest0] at hsplit
  have hQ := hQP Lc0 c0 R0 hsplit
  subst hLc; subst hc
  obtain ⟨hsM, hpM⟩ := cl_vals hCP hGP hi
  rw [hsplit] at hsM hpM
  have hmem : ∀ d ∈ Lc0 ++ [c0], d ∈ CL P i := fun d hd => by
    rw [hsplit]
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ h
    · simp at h; rw [h]; simp
  have hS' : ∀ t ∈ Lc0.map ρ.o ++ [ρ.o c0], Single t := fun t ht => by
    apply hsM
    rw [List.map_append, List.map_cons]
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ h
    · simp at h; rw [h]; simp
  have hP' : (Lc0.map ρ.o ++ [ρ.o c0]).Pairwise (fun a b => b ≤ a) := by
    rw [List.map_append, List.map_cons] at hpM
    have h1 := List.pairwise_append.mp hpM
    refine List.pairwise_append.mpr ⟨h1.1, by simp, fun a ha b hb => ?_⟩
    simp at hb; rw [hb]; exact h1.2.2 a ha _ (by simp)
  rw [List.map_map]
  obtain ⟨hv, hVi, hlt, hd⟩ := hgc hgi
  have hmap : Lc0.map (σ.o ∘ (· + L)) = (Lc0.map ρ.o).map (sh V V') := by
    rw [List.map_map]; apply List.map_congr_left; intro d hd'
    exact (hd d (hmem d (List.mem_append_left _ hd'))).1
  rw [hv, hmap, (hd c0 (hmem c0 (by simp))).1]
  have hlevel : V < ρ.v i ∨ ∀ t ∈ Lc0.map ρ.o ++ [ρ.o c0], V < lev t := by
    rcases Nat.lt_or_ge r i with h1 | h1
    · exact Or.inl (hlt h1)
    · have hir : i = r := by omega
      right
      intro t ht
      have hdl : ∀ d ∈ Lc0 ++ [c0], V < lev (ρ.o d) := by
        intro d hd'
        have hdC := hmem d hd'
        obtain ⟨y', hy'⟩ := o_form hCP hGP (mem_children (cl_mem_children hdC)).2
        rw [hy']; exact (hd d hdC).2 hir
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp h
        exact hdl d (List.mem_append_left _ hd')
      · simp at h; rw [h]; exact hdl c0 (by simp)
  exact qVRAt_sh_high hVo hV' hVV (hGP.ot_v i hi) hVi hS' hP' hlevel hu hVu hQ

/-- **R-copy (VSmallRAll) with the levels above `V`**: as `T2VRACopyEsc3`; the conclusion also holds when the column
is guarded and `u = f(u′)` for a level `u′ > V` of the source column. -/
def T2VRACopyEsc4 (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    ∀ s y, σ.o c = psi s y z →
    (lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧ lt (psi (σ.v (i + L)) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ u, LevAt (G2 M r L n) σ (i + L) u → ¬ lt (σ.v (i + L)) u = true →
    ∀ g ∈ comps u s, psi s z z < g →
      spArg (σ.v (i + L)) z (sumN (Lc.map σ.o)) < g →
      (u = σ.v (i + L) ∨ app (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) (psi s z z) < g) →
      (¬ ∃ d ∈ comps u (σ.v (i + L)), g ≤ d) →
      (LevAt (G2 M r L (n - 1)) ρP i u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)) ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ ∃ u', LevAt (G2 M r L (n - 1)) ρP i u' ∧ ρP.v r < u' ∧
        u = shf (ρP.v r) (σ.v (r + L)) u')

theorem t2VRACopyEsc4_of_3 {M : Mat} (h : T2VRACopyEsc3 M) : T2VRACopyEsc4 M :=
  fun r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3 =>
    Or.inl (h r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3)

/-- `vsmallRAll_expand_t2V3U3` with `T2VRACopyEsc4`. -/
theorem vsmallRAll_expand_t2V3U4 {K : T → T → T → List T → T → T → Prop} (hsh : QVRAshK K) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (D : DropV3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hVM : VSmallRAll M ρ)
    (hVT : ∀ τ, Cons (M.take (M.length - 1)) τ → VSmallRAll (M.take (M.length - 1)) τ)
    (hSeed : T2VRASeed M) (hPre : T2VRAPre M ρ) (hCopy : T2VRACopyEsc4 M) (hKM : T2VRAK K M) :
    ∀ n, 1 ≤ n → ∀ σ, Cons (expand M n) σ → VSmallRAll (expand M n) σ := by
  have hGall := good3_expand_t2V3 hM hS I D hz h2 (t2BelowXE_V3U hB hM hS I D hz h2)
    (t2CopyResV3 hM hS I hz h2)
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨r, hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  rw [h2] at hr
  have hrx : r < M.length - 1 := par_lt M 2 _ r hr
  have hlen2 : 2 ≤ M.length := by omega
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  have hlen : r + L + 1 = M.length := by omega
  have hL0 : 0 < L := by omega
  rw [hL] at hr hVT
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by omega
  have hd0 : 0 < entry M 0 (r + L) - entry M 0 r := by omega
  have hd1 : 0 < entry M 1 (r + L) - entry M 1 r := by omega
  have hexp : ∀ n, expand M n = G2 M r L n := by
    intro n
    have h := expand_eq_gexp M n hlen2 hzT (by rw [h2]; rw [hL]; exact hr)
    rw [h2, hL] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hG : ∀ m, 1 ≤ m → ∀ σ, Cons (G2 M r L m) σ → Good3 (G2 M r L m) σ :=
    fun m hm σ hσ => by rw [← hexp m] at hσ ⊢; exact hGall m hm σ hσ
  have hRk : ∀ m, 1 ≤ m → ∃ rk, Rk (G2 M r L m) rk := fun m hm => by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank m hm
    rw [hexp m] at h'; exact ⟨rk', h'⟩
  have hBE : ∀ m, 1 ≤ m → BumpE2 (G2 M r L m) := fun m _ => by
    rw [← hexp m]; exact (sInvX_expand hX m).loc.2.2.1
  have hCR := t2CopyResV3 hM hS I hz h2 r L hlen hr
  have hBS := t2BelowXS_V3U hB hM hS I D hz h2 hlen hr
  have hSD := hX.loc.1
  have key : ∀ n, 1 ≤ n → ∀ σ, Cons (G2 M r L n) σ → VSmallRAll (G2 M r L n) σ := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · subst hm0
        intro σ hσ
        unfold G2 at hσ ⊢
        rw [gexp_one_gen hlen] at hσ ⊢
        exact hVT σ hσ
      · intro σ hCN
        have hn2 : 2 ≤ m + 1 := by omega
        obtain ⟨rkP, hRP⟩ := hRk m hm0
        set ρP := rhsIt (G2 M r L m) (rkBound (G2 M r L m) rkP) with hρP
        have hCP : Cons (G2 M r L m) ρP := cons_of_rk hRP
        have hGP := hG m hm0 _ hCP
        have hQP := ih hm0 _ hCP
        have hm : m + 1 - 1 = m := by omega
        obtain ⟨hKV, hB', hV', hVV⟩ := hCR (m + 1) hn2 σ _ hCN (by rw [hm]; exact hCP) (by rw [hm]; exact hGP)
        have hK := t2GuardKids_gexp hlen hL0 hA hd0e hn2 hd0 hd1 hgx he2r (by rw [hm]; exact hBE m hm0)
        have hRK := t2RootKids_gexp hlen hL0 hA hd0e hn2 hd0 hd1 hgx he2r hX.r0p hSD
        have hF := copy_facts_gexp hlen hL0 hA hd0e hn2 hd0 hd1 hgx he2r (by rw [hm]; exact hBE m hm0)
          hCN (by rw [hm]; exact hCP) (by rw [hm]; exact hGP) (by rw [hm]; exact hRP) hK hKV hRK hB' hV' hVV
        rw [hm] at hF
        have hlN : (G2 M r L (m + 1)).length = r + (m + 1) * L := TRIO.gexp_length hlen
        have hlP : (G2 M r L m).length = r + m * L := TRIO.gexp_length hlen
        have hmL : (m + 1) * L = m * L + L := Nat.succ_mul m L
        have hrP : r < (G2 M r L m).length := by
          have : L ≤ m * L := Nat.le_mul_of_pos_left L hm0
          omega
        have hGN := hG (m + 1) (by omega) σ hCN
        apply vsmallRAll_iff.mpr
        intro k Lc c Rr hCL u hu
        rcases Nat.lt_or_ge k (r + L) with hix | hix
        · by_cases hsc : T2SeedCol M r L k
          · exact hSeed r L hlen hr (m + 1) hn2 σ hCN hGN k hsc Lc c Rr hCL u hu
          · have hshp := (hBS (m + 1) hn2 (fun k hk1 _ τ hτ => hG k hk1 τ hτ) σ hCN
              (fun j _ hj => ⟨hGN.ot_o j hj, hGN.ot_v j hj⟩) k hix).2.2.2.1 hsc
            have hlevM : LevAt M ρ k u := by
              rcases hu with hu | hu
              · left
                rw [hu]
                rcases hshp with ((⟨hv, _, _⟩ | ⟨hv, _⟩ | ⟨hN, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩
                · exact hv
                · exact hv
                · rw [hN] at hCL; simp at hCL
                · exact hv
                · exact hv
              · exact Or.inr (hPre r L hlen hr (m + 1) hn2 σ hCN hGN k hix hsc u hu)
            exact WfT2X.clField_of_shapeSXU (Q := fun a Lv cv => QVRAt a Lv cv u)
              (fun a Lv cv cv' h1 h2 h3 h4 h5 => qVRAt_low a Lv cv cv' u h1 h2 h3 h4 h5)
              (WfT2X.qVRAt_lowV u) (WfT2X.qVRAt_lowVG u) I.cons I.good hCN hGN hshp
              (fun Lc0 c0 R0 h => (vsmallRAll_iff.mp hVM) k Lc0 c0 R0 h u hlevM) Lc c Rr hCL
        · obtain ⟨a, rfl⟩ : ∃ a, k = r + a + L := ⟨k - L - r, by omega⟩
          have hia : r + a < (G2 M r L m).length := by
            have hkN : r + a + L < (G2 M r L (m + 1)).length :=
              (mem_children (cl_mem_children (show c ∈ CL _ (r + a + L) by rw [hCL]; simp))).1.trans
                (mem_children (cl_mem_children (show c ∈ CL _ (r + a + L) by rw [hCL]; simp))).2
            omega
          intro s y hsy ht hhi hku g hg
          by_cases hOmega : g ≤ psi s z z
          · exact Or.inl hOmega
          by_cases hState : g ≤ spArg (σ.v (r + a + L)) z (sumN (Lc.map σ.o))
          · exact Or.inr (Or.inl (Or.inl hState))
          by_cases hWeak : u ≠ σ.v (r + a + L) ∧
              g ≤ app (spArg (σ.v (r + a + L)) z (sumN (Lc.map σ.o))) (psi s z z)
          · exact Or.inr (Or.inl (Or.inr hWeak))
          have hEscape : u = σ.v (r + a + L) ∨
              app (spArg (σ.v (r + a + L)) z (sumN (Lc.map σ.o))) (psi s z z) < g := by
            by_cases he : u = σ.v (r + a + L)
            · exact Or.inl he
            · exact Or.inr (lt_of_not_ge (fun h => hWeak ⟨he, h⟩))
          by_cases hOwn : ∃ d ∈ comps u (σ.v (r + a + L)), g ≤ d
          · exact Or.inr (Or.inr hOwn)
          rcases hCopy r L hlen hr (m + 1) hn2 σ _ hCN hGN hCP hGP hQP (r + a) (by omega) hia
            Lc c Rr hCL s y hsy ht hhi u hu hku g hg (lt_of_not_ge hOmega) (lt_of_not_ge hState) hEscape hOwn with
            ⟨hu1, huV⟩ | ⟨hgd, u', hu1', hVu', hueq⟩
          · exact copyFrame_VRA hsh hF hCP hGP hrP hV' hVV (i := r + a) (by omega) hia huV
              (fun hg Lc0 c0 R0 h => hKM r L hlen hr (m + 1) hn2 σ _ hCN hCP hGP (r + a) (by omega) hia hg
                Lc0 c0 R0 h u hu1 (huV hg))
              (fun Lc0 c0 R0 h => (vsmallRAll_iff.mp hQP) (r + a) Lc0 c0 R0 h u hu1) Lc c Rr hCL
              s y hsy ht hhi hku g hg
          · subst hueq
            exact copyFrame_VRA_high hF hCP hGP hrP hV' hVV (i := r + a) (by omega) hia hgd
              (levAt_ot hGP hia hu1') hVu'
              (fun Lc0 c0 R0 h => (vsmallRAll_iff.mp hQP) (r + a) Lc0 c0 R0 h u' hu1') Lc c Rr hCL
              s y hsy ht hhi hku g hg
  intro n hn σ hσ
  rw [hexp n] at hσ ⊢
  exact key n hn σ hσ

/-- **The three fields of `M[n]`** (`t2_small_of_framesV3U4`) with the copy residuals `FDIn`, `T2VRACopyEsc4`,
`T2VRAK KG2T`. -/
theorem t2_small_of_frames_in4 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (C : StepCtx3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hB : T2BelowAtV3U M ρ)
    (hVS : T2SeedFrames QVSF M) (hFC : T2SeedFrames QFC M) (hSeedFO : T2SeedFrames QFO M)
    (hIn : T2CopyK FDIn M)
    (hSeed : T2VRASeed M) (hPre : T2VRAPre M ρ) (hCopy : T2VRACopyEsc4 M) (hAG : T2VRAK KG2T M) :
    ∀ n, 2 ≤ n → ∀ σ rkN, Cons (expand M n) σ → Rk (expand M n) rkN →
    Good3 (expand M n) σ → PH3cG (expand M n) σ →
      VSmallF (expand M n) σ ∧ FrameClosed (expand M n) σ ∧ VSmallRAll (expand M n) σ := by
  have hl : 2 ≤ M.length := len2_of_t2 C hz h2
  have I := coreW C.S C.I
  have D := C.drop hl
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have hag : ∀ τ, Cons (M.take (M.length - 1)) τ →
      Agree (M.take (M.length - 1)) (drop1 M (M.length - 1) rk) τ :=
    fun τ hτ => agree_of_cons I1.cons hτ I1.rank
  have hVSN := vsmallF_expand_t2VV3U hB C.std C.ne I D hz h2
    (fun τ hτ => ⟨good3_congr I1.good (hag τ hτ), vsmallF_of_clField hτ (good3_congr I1.good (hag τ hτ))
      (clField_congr (Q := QVSF) (clField_of_vsmallF I1.cons I1.good I1.vs) (hag τ hτ))⟩) hVS
  have hFCN := frameClosed_expand_t2KV3U hB C.std C.ne I D hz h2
    (fun τ hτ => clField_congr (Q := QFC) I1.fc (hag τ hτ)) hFC
    (t2CopyK_FDshAt_of_in3 C hz h2 hB hSeedFO hIn hAG)
  have hVRA := vsmallRAll_expand_t2V3U4 qVRAshK_KVRA6 hB C.std C.ne I D hz h2 C.I.vra
    (fun τ hτ => vsmallRAll_congr (hag τ hτ) I1.vra) hSeed hPre hCopy
    (t2VRAK_KVRA6_of_in C hz h2 hIn hAG)
  intro n hn σ _ hCN _ hGN _
  exact ⟨hVSN n (by omega) σ hCN hGN, hFCN n (by omega) σ hCN, hVRA n (by omega) σ hCN⟩

/-- **The input `hN`** (`T2SmallV3`) without `hVD`, `hFD`, `hCopy`: from `FDIn`, `T2VRACopyEsc4`, `T2VRAK KG2T`, the
seed residuals, and the facts `T2BelowAtV3U`, `T2SeedFrames QFO`, `SeedVFResV3`, `T2C2Kids` of the chain (the inputs of
`hN_of5` and the input `hFO` of the engines). -/
theorem hN_of_in4 (hBXU : T2AtV3 T2BelowAtV3U)
    (hFO : T2AtV3 (fun M _ => T2SeedFrames QFO M))
    (hVF : T2AtV3 (fun M ρ => SeedVFResV3 M ρ))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hAG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc4 M)) :
    T2SmallV3 := by
  intro M ρ rk C hz h2
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hS := seed_frames_VFV3 C hz h2 (hVF M ρ rk C hz h2)
  have hVS : T2SeedFrames QVSF M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).1
  have hFC : T2SeedFrames QFC M :=
    fun r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl => (hS r L hlen hr n hn hlow σ hσ hG i hi Lc c R hcl).2.2
  have hPre : T2VRAPre M ρ := hPre_of hBXU (fun M ρ rk C hz h2 => (hVF M ρ rk C hz h2).pf) hK M ρ rk C hz h2
  have hSeed : T2VRASeed M :=
    t2VRASeed_ofV3 (hBXU M ρ rk C hz h2) C.std C.ne I C hz h2 C.I.vra (hVF M ρ rk C hz h2).pf
      hPre (hQN M ρ rk C hz h2) (hC M ρ rk C hz h2)
      (fun r L q k hlen hr hq hqr hcl hu =>
        t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (hK M ρ rk C hz h2 r L q k hlen hr hq hqr hcl hu))
  exact t2_small_of_frames_in4 C hz h2 (hBXU M ρ rk C hz h2) hVS hFC (hFO M ρ rk C hz h2)
    (hIn M ρ rk C hz h2) hSeed hPre (hE3 M ρ rk C hz h2) (hAG M ρ rk C hz h2)

/-- **`T2SmallV3`** from the hypotheses `hBXU2`, `hSib3`, `hVF21`, `hK6`, `hC2R4`, `hQNd`, `hSC` of
`translation_order_res30` and the three residuals of the copy frames `FDIn`, `KG2T`, `T2VRACopyEsc4`. -/
theorem hN_res6 (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hIn : T2AtV3 (fun M _ => T2CopyK FDIn M))
    (hE4 : T2AtV3 (fun M _ => T2VRACopyEsc4 M)) :
    T2SmallV3 :=
  hN_of_in4 (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4) (chain_hVF hBXU2 hSib3 hVF21 hK6 hQNd hSC) (chain_hK hK6)
    hQNd hSC hKG hIn hE4

/-- **Every standard matrix has `Inv3V3`** from the hypotheses of `translation_order_res30` with `hFD`, `hCopy`, `hVD`,
`hAGP`, `hSC` replaced by `FDInLow2`, `KG2T`, `T2VRACopyEsc4`, `T2VRACDomT`, `T2VRASeedCLast2`. -/
theorem inv3V3_resCpF4 (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hDom : T2AtV3 (fun M ρ => T2VRACDomT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ))
    (hKG : T2AtV3 (fun M _ => T2VRAK KG2T M))
    (hLow : T2AtV3 (fun M _ => T2CopyK FDInLow2 M))
    (hE4 : T2AtV3 (fun M _ => T2VRACopyEsc4 M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk := by
  have hSib : HSibColV2 := hSibColV2_of_3 hSib3
  have hCan : HCanon := hCanon_of_hard (hCanonHard_of_2 (hCanonHard2_of_3 (hCanonHard3_of_sibCol hSib)))
  exact inv3V3_all (hDropV3_of_inputs hDI) hF (expOutV3_of_core hF (expCore0_of_seedsU hAbsU hSeeds))
    (expOut1_of_step_inputs hF hQR hQN)
    (expOut2_of_inputsU hF (chain_hBXU hBXU2) (chain_hFO hK6 hC2R4)
      (hSF_of4 hCan (chain_hPF3 hSib3 hVF21) (chain_hK hK6) (chain_hC2R hK6 hC2R4))
      (hSP_of4 hCan (chain_hPF3 hSib3 hVF21) (chain_hK hK6) (chain_hC2R hK6 hC2R4))
      (hN_res6 hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd (hSC_res hBXU2 hSib3 hVF21 hK6 hDom hLast2) hKG
        (hIn_of_low2 hLow) hE4))

#print axioms levAt_ot
#print axioms copyFrame_VRA_high
#print axioms vsmallRAll_expand_t2V3U4
#print axioms hN_of_in4
#print axioms hN_res6
#print axioms inv3V3_resCpF4

end Ytosk.ACpF
