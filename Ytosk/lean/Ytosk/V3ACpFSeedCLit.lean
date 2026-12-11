/-
**vra-seed-c, C1: the last frame from a containment of components and a statement about levels (2026-11-16, agent CpF).**

`T = M.take x`, `X₁ = t2X1 M r L τ` (the argument of `o_T(r)`), `s′ = qnS`.  In C1 every summand of `X₁` is at least
`Ω_{V+1}` (`x1_high`, from `decP`), and `r` is an ancestor of the last column of `T`.  So every level `u` of `r` in `T` is
`v_T(k)` for a column `k` with `o_T(k) = ψ_u(X₁)` (`path_arg`: a rewriting frame passes a high argument on unchanged;
the lemmas `cl_last_of_anc`, `frame_up`, `path_arg` are those of agent QN, V3AQNPath, repeated here), and the standard
form of `o_T(k)` gives: every component of `X₁` at `u` is below `X₁` (`x1_closed`).

The frame of `q` in `M[n]` has the subscript `s′` and the state `X₁` (`seed_last_CV3`).  So `QVRAt` there follows from
- `C1Lit`: a component of `s′` at a level `u ≤ V` of `r` in `T` is a component of `V` or of `X₁` at `u` (a statement
  about the shape of the terms, in `M` and `T` only), and
- `C1LevT`: a path level `u ≤ V` of `r` in `M[n]` is a level of `r` in `T` (the own level `V` is one), or the frame
  of `q` satisfies its condition at `u` (`C1DomAt`; restated 2026-12-11, the former form is false).
`t2VRASeedCLast_of_lit`, `hSC_of_lit`, `hSC_res_lit`.  `T2VRACDomT` (V3ACpFSeedCDom) is not used.
-/
import Ytosk.V3ACpFSeedCDom
import Ytosk.V3ACpFChain

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- **An ancestor of the last column is the last counted child of its parent.** -/
theorem cl_last_of_anc {M : Mat} {x k c : Nat} {Lc R : List Nat} (hx : x + 1 = M.length)
    (hcl : CL M k = Lc ++ c :: R) (hA : Anc0 M c x) : R = [] := by
  have hcmem : c ∈ CL M k := by rw [hcl]; simp
  have hpar : par M 0 c = some k := (mem_children_iff.mp (cl_mem_children hcmem)).2
  have hp : (CL M k).Pairwise (· < ·) := by
    unfold CL; exact List.Pairwise.filter _ (children_sorted M k)
  rw [hcl] at hp
  cases R with
  | nil => rfl
  | cons d R' =>
    exfalso
    have hd : d ∈ CL M k := by rw [hcl]; simp
    have hle := children_le_of_anc_last hA hx hpar d (cl_mem_children hd)
    have hlt : c < d := by
      have h1 := (List.pairwise_append.mp hp).2.1
      exact (List.pairwise_cons.mp h1).1 d (by simp)
    omega

/-- **One rewriting frame above an ancestor of the last column passes the argument on**: if `o(c) = ψ_{v(c)}(y)` with
every summand of `y` at least `Ω_{v(c)+1}` and the frame `(k, c)` rewrites, then `o(k) = ψ_{v(k)}(y)` and the summands
of `y` are at least `Ω_{v(k)+1}`. -/
theorem frame_up {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {x : Nat} (hx : x + 1 = M.length)
    {k c : Nat} {Lc R : List Nat} {s y : T} (hcl : CL M k = Lc ++ c :: R) (hA : Anc0 M c x)
    (hsy : ρ.o c = psi s y z)
    (ht : lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v k) z z) (psi s y z) = true)
    (hsv : s = ρ.v c) (hhigh : ∀ g ∈ summands y, ¬ g < psi (succ s) z z) :
    k < M.length ∧ Anc0 M k x ∧ ρ.o k = psi (ρ.v k) y z ∧
      (∀ g ∈ summands y, ¬ g < psi (succ (ρ.v k)) z z) := by
  have hcmem : c ∈ CL M k := by rw [hcl]; simp
  have hck := cl_mem_children hcmem
  have hpar : par M 0 c = some k := (mem_children_iff.mp hck).2
  have hcM : c < M.length := (mem_children_iff.mp hck).1
  have hkc : k < c := par_lt M 0 c k hpar
  have hkM : k < M.length := by omega
  have hR := cl_last_of_anc hx hcl hA
  subst hR
  obtain ⟨hs, hp⟩ := cl_vals hC hG hkM
  have hok := o_last_form hC hkM (hG.ot_v k hkM) hcl (fun c hc => hs _ (List.mem_map_of_mem hc)) hp hsy
  have hsot : isOT s = true := by rw [hsv]; exact hG.ot_v c hcM
  unfold step at hok
  rw [if_pos ht, H_of_high hsot hhigh] at hok
  refine ⟨hkM, (Anc0.step hpar (Anc0.refl k)).trans hA, hok, fun g hg hlt => hhigh g hg ?_⟩
  have hks : ρ.v k ≤ s := by
    rcases psi_lt_psi_z_iff.mp ht.2 with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  rcases (le_iff _ _).mp hks with h | h
  · exact lt_trans hlt (psi_lt_psi_z_iff.mpr (Or.inl (lt_of_le_of_lt (succ_le_of_lt h) (lt_succ_self s))))
  · rw [← h]; exact hlt

/-- **Every path level of an ancestor `c` of the last column** whose value is `ψ_{v(c)}(Y)` with high summands is
`v(k)` for a column `k` with `o(k) = ψ_{v(k)}(Y)`. -/
theorem path_arg {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {x : Nat} (hx : x + 1 = M.length)
    {Y : T} : ∀ {c : Nat} {u : T}, PathLvAll M ρ c u → Anc0 M c x → ρ.o c = psi (ρ.v c) Y z →
      (∀ g ∈ summands Y, ¬ g < psi (succ (ρ.v c)) z z) →
      ∃ k, k < M.length ∧ u = ρ.v k ∧ ρ.o k = psi (ρ.v k) Y z := by
  intro c u h
  induction h with
  | top hcl hsy ht =>
    intro hA hoc hhigh
    rw [hoc] at hsy
    injection hsy with hs hy _
    subst hs; subst hy
    obtain ⟨hkM, _, hok, _⟩ := frame_up hC hG hx hcl hA hoc ht rfl hhigh
    exact ⟨_, hkM, rfl, hok⟩
  | step hcl hsy ht _ ih =>
    intro hA hoc hhigh
    rw [hoc] at hsy
    injection hsy with hs hy _
    subst hs; subst hy
    obtain ⟨hkM, hAk, hok, hhk⟩ := frame_up hC hG hx hcl hA hoc ht rfl hhigh
    exact ih hAk hok hhk

/-- Every column between an ancestor and its descendant is a descendant of the ancestor. -/
theorem anc0_mid {M : Mat} {r x : Nat} (hA : Anc0 M r x) : ∀ d, r + d ≤ x → Anc0 M r (r + d)
  | 0, _ => Anc0.refl r
  | d + 1, h => anc0_next (anc0_mid hA d (by omega)) (anc0_interval hA (r + d + 1) (by omega) (by omega))

/-- **Residual (t2, C1): the components of `s′`** at a level `u ≤ V` of `r` in `M.take x` are components of `V` or of
`X₁` at `u`. -/
def C1Lit (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, LevAt (M.take (r + L)) τ r u → ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (qnS M ρ r L q), g ∈ comps u (ρ.v r) ∨ g ∈ comps u (t2X1 M r L τ)

/-- The condition of the frame of `q` at a level `u` (case C1): every component `g` of `s′ = qnS` at `u` is at most
`Ω_{s′}`, at most `X₁`, at most `X₁ + Ω_{s′}` when `u ≠ V`, or at most a component of `V` at `u` (the conclusion of
`QVRAt` at the frame of `q` in `M[n]`, whose state is `X₁`). -/
def C1DomAt (M : Mat) (ρ : Valn) (r L q : Nat) (τ : Valn) (u : T) : Prop :=
  ∀ g ∈ comps u (qnS M ρ r L q),
    g ≤ psi (qnS M ρ r L q) z z ∨
      (g ≤ t2X1 M r L τ ∨ (u ≠ ρ.v r ∧ g ≤ app (t2X1 M r L τ) (psi (qnS M ρ r L q) z z))) ∨
      ∃ d ∈ comps u (ρ.v r), g ≤ d

/-- **Residual (t2, C1): a path level `u ≤ V` of `r` in `M[n]`** is a level of `r` in `M.take x`, or the frame of `q`
satisfies its condition there (`C1DomAt`). (The own level `v_N(r) = V = v_T(r)` needs nothing.)
Restated 2026-12-11: the former form without the second alternative is false (a standard matrix of 15 columns where
`0` is a path level of `r` in `M[n]`, `n = 2, 3`, and not in `M.take x`). -/
def C1LevT (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, PathLvAll (G2 M r L n) σ r u → ¬ lt (ρ.v r) u = true →
      LevAt (M.take (r + L)) τ r u ∨ C1DomAt M ρ r L q τ u

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hdecP : ∀ τ, Cons (M.take (r + L)) τ → ∀ Lc c0, CL (M.take (r + L)) r = Lc ++ [c0] →
    ∃ s y, τ.o c0 = psi s y z ∧ qnS M ρ r L q < s)
include I Ctx hlen hr hdecP

/-- **The summands of `X₁` are at least `Ω_{V+1}`** (C1, from `decP`; the first part of the proof of `c_hi_of_decP`). -/
theorem x1_high : ∀ τ, Cons (M.take (r + L)) τ → ∀ g ∈ summands (t2X1 M r L τ),
    ¬ g < psi (succ (ρ.v r)) z z := by
  intro τ hτ
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hVV := qnS_gt M ρ r L q
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hcntd : ∀ d ∈ CL (M.take (r + L)) r, qnS M ρ r L q < τ.v d := by
    intro d hdCL
    obtain ⟨hsing, hdec⟩ := cl_vals hτ hG hrT
    rcases (CL (M.take (r + L)) r).eq_nil_or_concat with hnil | ⟨Lc, c0, hLc⟩
    · rw [hnil] at hdCL; simp at hdCL
    rw [List.concat_eq_append] at hLc
    obtain ⟨s, y, hc0, hs0⟩ := hdecP τ hτ Lc c0 hLc
    have hc0T : c0 < (M.take (r + L)).length :=
      (mem_children (cl_mem_children (show c0 ∈ CL (M.take (r + L)) r by rw [hLc]; simp))).2
    have hdT := (mem_children (cl_mem_children hdCL)).2
    have hvc0 : τ.v c0 = s := by
      rw [o_cl_eq hτ hG hc0T] at hc0; simp only [psi.injEq] at hc0; exact hc0.1
    have hle : τ.o c0 ≤ τ.o d := by
      rw [hLc] at hdCL hdec
      rcases List.mem_append.mp hdCL with h | h
      · exact (List.pairwise_append.mp (List.pairwise_map.mp hdec)).2.2 d h c0 (by simp)
      · simp at h; rw [h]
    have hl := lev_le_of_le hle
    rw [o_cl_eq hτ hG hc0T, o_cl_eq hτ hG hdT] at hl
    simp only [lev_psi] at hl
    rw [hvc0] at hl
    exact lt_of_lt_of_le hs0 hl
  have hq1 : ∀ g ∈ summands (t2X1 M r L τ), ¬ g < Om (succ (qnS M ρ r L q)) := by
    unfold t2X1
    have hsing : ∀ t ∈ (CL (M.take (r + L)) r).map τ.o, Single t := by
      intro t ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact single_o hτ hG (mem_children (cl_mem_children hd)).2
    apply summands_spArg_ge _ z (isOT_sumN _ (fun t ht => (hsing t ht).1)) (by simp [summands])
    intro g hg hlt
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (summands_sumN_sub hsing g hg)
    have hdT := (mem_children (cl_mem_children hd)).2
    have hlt' := hcntd d hd
    obtain ⟨y, hy⟩ := o_psi_sub hτ hdT
    rw [sf_ot (hG.ot_v d hdT)] at hy
    rw [hy, Om] at hlt
    rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
    · exact lt_irrefl' _ (lt_of_lt_of_le h (succ_le_of_lt hlt'))
    · exact not_lt_z _ h
  intro g hg hlt
  apply hq1 g hg
  have hOm : psi (succ (ρ.v r)) z z < Om (succ (qnS M ρ r L q)) := by
    rw [Om]
    exact psi_lt_psi_z_iff.mpr (Or.inl (lt_of_le_of_lt (succ_le_of_lt hVV) (lt_succ_self _)))
  exact lt_trans hlt hOm

/-- **The components of `X₁` at a level of `r` in `M.take x` are below `X₁`** (C1): the level is `v_T(k)` for a column
`k` with `o_T(k) = ψ_u(X₁)` in standard form. -/
theorem x1_closed (hv0 : ∀ τ, Cons (M.take (r + L)) τ → τ.v r = ρ.v r) :
    ∀ τ, Cons (M.take (r + L)) τ → ∀ u, LevAt (M.take (r + L)) τ r u →
      ∀ h ∈ comps u (t2X1 M r L τ), h < t2X1 M r L τ := by
  intro τ hτ u hu h hh
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx1 : M.length - 1 = r + L := by omega
  have hτ' : Cons (M.take (M.length - 1)) τ := by rw [hx1]; exact hτ
  have hG := good3_take_anyV3U I (Ctx.drop (by omega)) (by omega) hτ'
  rw [hx1] at hG
  have hTlen : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hrT : r < (M.take (r + L)).length := by omega
  have hor : τ.o r = psi (τ.v r) (t2X1 M r L τ) z := o_cl_eq hτ hG hrT
  have hhigh : ∀ g ∈ summands (t2X1 M r L τ), ¬ g < psi (succ (τ.v r)) z z := by
    rw [hv0 τ hτ]; exact x1_high I Ctx hlen hr hdecP τ hτ
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have hA1 : Anc0 M r (r + (L - 1)) := anc0_mid hA (L - 1) (by omega)
  have hAT : Anc0 (M.take (r + L)) r (r + (L - 1)) := anc0_to_take hA1 (by omega)
  have hk : ∃ k, k < (M.take (r + L)).length ∧ u = τ.v k ∧ τ.o k = psi (τ.v k) (t2X1 M r L τ) z := by
    rcases hu with hu | hu
    · exact ⟨r, hrT, hu, hor⟩
    · exact path_arg hτ hG (x := r + (L - 1)) (by omega) hu hAT hor hhigh
  obtain ⟨k, hkT, rfl, hok⟩ := hk
  have hot := hG.ot_o k hkT
  rw [hok] at hot
  exact (isOT_psi_iff.mp hot).2.2.2.2 h hh

end

/-- **`T2VRASeedCLast`** from `C1Lit` and `C1LevT` (C1) and `T2VRASeedCLast2` (C2). -/
theorem t2VRASeedCLast_of_lit {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hC1 : ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none → CRel M ρ r L q ∧ T2SeedCBig M ρ r L q)
    (hLit : C1Lit M ρ) (hLev : C1LevT M ρ) (hLast2 : T2VRASeedCLast2 M ρ) :
    T2VRASeedCLast M ρ := by
  have hM := Ctx.std
  have hS := Ctx.ne
  have I : Inv3W M ρ rk := coreW Ctx.S Ctx.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hGall := good3_expand_t2V3 hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2
    (t2BelowXE_V3U hB hM hS I (Ctx.drop (len2_of_t2 Ctx hz h2)) hz h2) (t2CopyResV3 hM hS I hz h2)
  intro r L hlen hr q hq hqr hncl n hn σ hCN hGN u hu
  cases hu' : upg M (r + L - 1) with
  | some k => exact hLast2 r L hlen hr q hq hqr hncl k hu' n hn σ hCN hGN u hu
  | none =>
    have hx : M.length - 1 = r + L := by omega
    have hrx : r < r + L := par_lt M 2 _ _ hr
    have hlen2 : 2 ≤ M.length := by omega
    have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
        TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
    have hexp : ∀ m, expand M m = G2 M r L m := by
      intro m
      have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, hx]; exact hr)
      rw [h2, hx] at h
      simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
        Nat.add_sub_cancel_left] at h
      exact h
    have hGlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ :=
      fun m hm _ τ hτ => by rw [← hexp m] at hτ ⊢; exact hGall m hm τ hτ
    obtain ⟨hCR, hBig⟩ := hC1 r L q hlen hr hq hqr hncl hu'
    have hFix := t2SeedCFix_ofV3 hM hS I Ctx hlen hr hq hqr hncl hCR hBig
    have hcnt := counted_take_last (M := M) (by omega) I.r0p I.z2 I.sd I.z1 I.uat
    rw [hx] at hcnt
    have hRk1 : Rk (M.take (r + L)) rk := rk_take (by omega) I.rank hcnt
    obtain ⟨τ0, hC0⟩ : ∃ τ0, Cons (M.take (r + L)) τ0 := ⟨_, cons_of_rk hRk1⟩
    obtain ⟨_, _, hCLN, hval, hvr, _, _, hoq, _, _⟩ :=
      seed_last_CV3 hM hS I Ctx hz h2 hlen hr hq hqr hncl hCR hFix hC0 hRk1 n hn hGlow σ hCN hGN
    have hv0 : ∀ τ, Cons (M.take (r + L)) τ → τ.v r = ρ.v r :=
      fun τ hτ => v_take_of_untopped I hlen hrx (topP_C hM hS I hlen hr hq hqr) hτ
    have hCLM : CL M r = CL (M.take (r + L)) r := cl_C hM hS I hlen hr hq hqr hncl hu'
    have hstate : spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) = t2X1 M r L τ0 := by
      rw [hCLM, List.map_congr_left hval]
      unfold t2X1
      rw [hv0 τ0 hC0]
    rw [hoq]
    intro s y hsy _ _ hu2 g hg
    simp only [psi.injEq] at hsy
    obtain ⟨rfl, -⟩ := hsy
    rw [hstate]
    have huT : LevAt (M.take (r + L)) τ0 r u ∨ C1DomAt M ρ r L q τ0 u := by
      rcases hu with hu | hu
      · exact Or.inl (Or.inl (by rw [hu, hvr, hv0 τ0 hC0]))
      · exact hLev r L hlen hr q hq hqr hncl hu' n hn σ hCN hGN τ0 hC0 u hu hu2
    rcases huT with huT | hdom
    · rcases hLit r L hlen hr q hq hqr hncl hu' τ0 hC0 u huT hu2 g hg with h | h
      · exact Or.inr (Or.inr ⟨g, h, le_refl _⟩)
      · exact Or.inr (Or.inl (Or.inl (le_of_lt (x1_closed I Ctx hlen hr hCR.decP hv0 τ0 hC0 u huT g h))))
    · exact hdom g hg

/-- **The residual `hSC` of `translation_order_res30`** from `C1Lit`, `C1LevT` (C1) and the last frame at the C2
configurations, with the chain facts of `hSC_of_last`. -/
theorem hSC_of_lit (hBXU : T2AtV3 T2BelowAtV3U) (hPF : T2AtV3 (fun M ρ => SeedPFResV3 M ρ))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hLit : T2AtV3 (fun M ρ => C1Lit M ρ)) (hLev : T2AtV3 (fun M ρ => C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) :
    T2AtV3 (fun M _ => T2VRASeedC M) :=
  hSC_of_last hBXU hPF hK (fun M ρ rk C hz h2 =>
    t2VRASeedCLast_of_lit (hBXU M ρ rk C hz h2) C hz h2 (hPF M ρ rk C hz h2).C1
      (hLit M ρ rk C hz h2) (hLev M ρ rk C hz h2) (hLast2 M ρ rk C hz h2))

/-- `hSC_of_lit` with hypotheses of `translation_order_res30` only (`hBXU2`, `hSib3`, `hVF21`, `hK6`). -/
theorem hSC_res_lit (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hLit : T2AtV3 (fun M ρ => C1Lit M ρ)) (hLev : T2AtV3 (fun M ρ => C1LevT M ρ))
    (hLast2 : T2AtV3 (fun M ρ => T2VRASeedCLast2 M ρ)) :
    T2AtV3 (fun M _ => T2VRASeedC M) :=
  hSC_of_lit (chain_hBXU hBXU2) (chain_hPF hSib3 hVF21 hK6) (chain_hK hK6) hLit hLev hLast2

#print axioms x1_closed
#print axioms t2VRASeedCLast_of_lit
#print axioms hSC_of_lit
#print axioms hSC_res_lit

end Ytosk.ACpF
