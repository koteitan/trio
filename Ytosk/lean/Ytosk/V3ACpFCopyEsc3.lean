/-
**vra-copy-esc: the weaker residual `T2VRACopyEsc3` (2026-11-15, agent CpF).**

The premise of `T2VRACopyEsc2` (a component `g` of the subscript at a copy frame of `N = M[n]` and a level `u` of `N`
that escapes the three bounds of `QVRAt`) contradicts `VSmallRAll N`, so the statement is true only because its
premise never holds.  Its present form gives `Good3` of `P = M[n − 1]` but not `VSmallRAll P`: at an unguarded copy
column the frame of `N` is the frame of `P`, and at a level `u > V` of `P` the conclusion `u ≤ V` is false, so a proof
has to refute the premise from `VSmallRAll P`, that is, it has to rebuild `VSmallRAll (M[n − 1])` inside.

`T2VRACopyEsc3` adds the hypothesis `VSmallRAll P` and asks `u ≤ V` only at the guarded columns (this is what the
consumer `copyFrame_VRA` reads).  `vsmallRAll_expand_t2V3U3` is `vsmallRAll_expand_t2V3U2` with this residual (the
induction on `n` has `VSmallRAll P` at hand).  `hCopy_of_esc3` gives the residual `hCopy` of
`translation_order_res30` in its exact form: `VSmallRAll (M[n])` from the consumer refutes the premise.
-/
import Ytosk.V3KAG2Prefix

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **R-copy (VSmallRAll), with `VSmallRAll` of `M[n − 1]` as a hypothesis** and `u ≤ V` asked only at the guarded
copy columns. -/
def T2VRACopyEsc3 (M : Mat) : Prop :=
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
      LevAt (G2 M r L (n - 1)) ρP i u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)

theorem t2VRACopyEsc3_of_2 {M : Mat} (h : T2VRACopyEsc2 M) : T2VRACopyEsc3 M :=
  fun r L hlen hr n hn σ ρP hCN hGN hCP hGP _ i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3 =>
    ⟨(h r L hlen hr n hn σ ρP hCN hGN hCP hGP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3).1,
      fun _ => (h r L hlen hr n hn σ ρP hCN hGN hCP hGP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3).2⟩

/-- `vsmallRAll_expand_t2V3U2` with `T2VRACopyEsc3`. -/
theorem vsmallRAll_expand_t2V3U3 {K : T → T → T → List T → T → T → Prop} (hsh : QVRAshK K) {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hB : T2BelowAtV3U M ρ)
    (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) (D : DropV3 M ρ rk) (hz : col M (M.length - 1) ≠ (0, 0, 0))
    (h2 : TRIO.srow M (M.length - 1) = 2) (hVM : VSmallRAll M ρ)
    (hVT : ∀ τ, Cons (M.take (M.length - 1)) τ → VSmallRAll (M.take (M.length - 1)) τ)
    (hSeed : T2VRASeed M) (hPre : T2VRAPre M ρ) (hCopy : T2VRACopyEsc3 M) (hKM : T2VRAK K M) :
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
          obtain ⟨hu1, huV⟩ := hCopy r L hlen hr (m + 1) hn2 σ _ hCN hGN hCP hGP hQP (r + a) (by omega) hia
            Lc c Rr hCL s y hsy ht hhi u hu hku g hg (lt_of_not_ge hOmega) (lt_of_not_ge hState) hEscape hOwn
          exact copyFrame_VRA hsh hF hCP hGP hrP hV' hVV (i := r + a) (by omega) hia huV
            (fun hg Lc0 c0 R0 h => hKM r L hlen hr (m + 1) hn2 σ _ hCN hCP hGP (r + a) (by omega) hia hg
              Lc0 c0 R0 h u hu1 (huV hg))
            (fun Lc0 c0 R0 h => (vsmallRAll_iff.mp hQP) (r + a) Lc0 c0 R0 h u hu1) Lc c Rr hCL
            s y hsy ht hhi hku g hg
  intro n hn σ hσ
  rw [hexp n] at hσ ⊢
  exact key n hn σ hσ

/-- **`T2VRACopyEsc2` from `VSmallRAll` of the expansions**: its premise contradicts `VSmallRAll (M[n])`. -/
theorem t2VRACopyEsc2_of_vra {M : Mat}
    (hV : ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n → ∀ σ,
      Cons (G2 M r L n) σ → VSmallRAll (G2 M r L n) σ) : T2VRACopyEsc2 M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3
  exfalso
  rcases (vsmallRAll_iff.mp (hV r L hlen hr n hn σ hCN)) (i + L) Lc c R hCL u hu s y hsy ht hhi hku g hg with
    h | h | h
  · exact lt_irrefl' _ (lt_of_lt_of_le h1 h)
  · rcases h with h | ⟨hne, h⟩
    · exact lt_irrefl' _ (lt_of_lt_of_le h2 h)
    · rcases hE with he | he
      · exact hne he
      · exact lt_irrefl' _ (lt_of_lt_of_le he h)
  · exact h3 h

/-- **The residual `hCopy` of `translation_order_res30`** from the weaker `T2VRACopyEsc3`, the residuals `hQNd`,
`hSC`, `hVD`, `hAGP`, and three facts that the chain of the top theorem derives from the other residuals
(`T2BelowAtV3U`, the bundle `SeedPFResV3`, the C2 residual `T2C2Kids`; these are the inputs of `hN_of5`). -/
theorem hCopy_of_esc3 (hBXU : T2AtV3 T2BelowAtV3U) (hPF : T2AtV3 (fun M ρ => SeedPFResV3 M ρ))
    (hK : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      T2C2Kids M ρ r L q))
    (hQN : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))
    (hE3 : T2AtV3 (fun M _ => T2VRACopyEsc3 M)) :
    T2AtV3 (fun M _ => T2VRACopyEsc2 M) := by
  intro M ρ rk C hz h2
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hl : 2 ≤ M.length := len2_of_t2 C hz h2
  have D := C.drop hl
  have I1 := C.pre (M.length - 1) (by omega) (by omega)
  have hag : ∀ τ, Cons (M.take (M.length - 1)) τ →
      Agree (M.take (M.length - 1)) (drop1 M (M.length - 1) rk) τ :=
    fun τ hτ => agree_of_cons I1.cons hτ I1.rank
  have hPre : T2VRAPre M ρ := hPre_of hBXU hPF hK M ρ rk C hz h2
  have hSeed : T2VRASeed M :=
    t2VRASeed_ofV3 (hBXU M ρ rk C hz h2) C.std C.ne I C hz h2 C.I.vra (hPF M ρ rk C hz h2)
      hPre (hQN M ρ rk C hz h2) (hC M ρ rk C hz h2)
      (fun r L q k hlen hr hq hqr hcl hu =>
        t2C2QKids_of_kids C.std C.ne I hz h2 hlen hr hq hqr (hK M ρ rk C hz h2 r L q k hlen hr hq hqr hcl hu))
  have hVRA := vsmallRAll_expand_t2V3U3 qVRAshK_KVRA3 (hBXU M ρ rk C hz h2) C.std C.ne I D hz h2 C.I.vra
    (fun τ hτ => vsmallRAll_congr (hag τ hτ) I1.vra) hSeed hPre (hE3 M ρ rk C hz h2)
    (t2VRAK_KVRA3_of (hVD M ρ rk C hz h2) (t2VRAK_KAG2_of_P (hAGP M ρ rk C hz h2)))
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  apply t2VRACopyEsc2_of_vra
  intro r L hlen hr n hn σ hCN
  have hx : M.length - 1 = r + L := by omega
  have hexp : ∀ m, expand M m = G2 M r L m := by
    intro m
    have h := expand_eq_gexp M m hl hzT (by rw [h2, hx]; exact hr)
    rw [h2, hx] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  rw [← hexp n] at hCN ⊢
  exact hVRA n (by omega) σ hCN

#print axioms vsmallRAll_expand_t2V3U3
#print axioms t2VRACopyEsc2_of_vra
#print axioms hCopy_of_esc3

end Ytosk.ACpF
