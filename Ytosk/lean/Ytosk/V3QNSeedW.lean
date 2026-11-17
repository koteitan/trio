import Ytosk.V3TopQNN
import Ytosk.V3QNTakeL

namespace Ytosk
open T Classical

/-- Components of a prefix survive at every point in its concatenation interval. -/
theorem comps_prefix_interval {s X t u g : T} (hst : s ≤ t) (ht : t ≤ app s X)
    (hg : g ∈ comps u s) : g ∈ comps u t := by
  rcases (le_iff _ _).mp hst with hst | rfl
  · obtain ⟨Y, rfl, _, _⟩ := InvW.app_between s (x := z) (by simpa using hst) ht
    rw [comps_app]
    exact List.mem_append_left _ hg
  · exact hg

/-- A seed whose last subscript extends `s` satisfies the repaired frame condition.
No standard-form assumptions are needed. -/
theorem frameDomW_seed_prefix {a B s X : T} (has : a ≤ s) :
    FrameDomW a B s (app B (psi (app s X) z z)) := by
  intro u hu C _ _ hlow hhigh g hg
  have hsplit : ∃ γ, C = app B γ ∧ psi s z z ≤ γ ∧ γ ≤ psi (app s X) z z := by
    rcases (le_iff _ _).mp hlow with hlt | heq
    · obtain ⟨γ, hC, hγ, hγ'⟩ := InvW.app_between B hlt hhigh
      exact ⟨γ, hC, le_of_lt hγ, hγ'⟩
    · exact ⟨psi s z z, heq.symm, le_refl _,
        psi_le_psi_anyG (le_app_self s X)⟩
  obtain ⟨γ, rfl, hlo, hhi⟩ := hsplit
  refine ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ ?_), le_refl _⟩
  rw [comps_app]
  rcases hg with hg | hg
  · exact List.mem_append_left _ hg
  · apply List.mem_append_right
    cases γ with
    | z => exact False.elim ((not_le.mpr (T.z_lt_psi s z z)) hlo)
    | psi t b c =>
      have hst : s ≤ t := lev_le_of_le hlo
      have htx : t ≤ app s X := lev_le_of_le hhi
      have htu : ¬ t < u := fun h => hu (lt_of_le_of_lt (le_trans has hst) h)
      exact comps_psi_mem_of htu (Or.inr (Or.inr (Or.inl (comps_prefix_interval hst htx hg))))

end Ytosk

#print axioms Ytosk.frameDomW_seed_prefix

namespace Ytosk
open T Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Every qn seed iterate extends its new subscript, for any preceding siblings. -/
def T2SeedQNFCAll (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ t1,
    spArg (τ.v r) z (sumN ((CL (M.take (r + L)) r).map τ.o)) = app (t2B (ρ.v r) ρ Lc) (psi t1 z z) →
    ∀ k, ∃ X, X ≠ z ∧ tqN (ρ.v r) (qnS M ρ r L q) t1 (k + 1) = app (qnS M ρ r L q) X

namespace G
open WfExQ1 WfExQ2 G

theorem t2SeedQNFCAll_holds {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (R : Res3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) :
    T2SeedQNFCAll M ρ r L q Lc := by
  intro τ hτ t1 ht1 k
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨ωT, hbase, _, hωTot, ⟨a1, b1, hωTf⟩, hωT, _⟩ :=
    qn_take_t1L hM hS I R hlen hr hq hqr hCLM hτ
  have ht1e : t1 = add (ρ.v r) ωT := by
    have he := app_left_cancel (ht1.symm.trans hbase)
    simp only [psi.injEq] at he
    exact he.1
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨Txb, _, _, _, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at Txb
  set V := ρ.v r with hVdef
  have hWot : isOT (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map
      (bumpTerm M ρ q))) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm I.good q j
  set ω := omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map
      (bumpTerm M ρ q))) with hωdef
  have hωot : isOT ω = true := isOT_omega hWot
  obtain ⟨a, b, hωf⟩ := omega_psi_form (sumN (one :: ((children M q).filter
    (fun d => decide (d < r + L))).map (bumpTerm M ρ q)))
  rw [← hωdef] at hωf
  have hV : isOT V = true := I.good.ot_v r hrM
  have hs'ot : isOT (add V ω) = true := isOT_add hV hωot
  have hVs : V < add V ω := qnS_gt M ρ r L q
  have hlast : last (add V ω) = ω := by
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix V ω
    rw [hP, last_app P (by rw [hωf]; simp), hωf]; rfl
  have hωlast : last ω = ω := by rw [hωf]; rfl
  have hωlev : ¬ V < lev ω := qn_omega_lev hX hJ I.cons I.good I.rank (by omega) hr hq hpq Txb
  have hωTlev : ¬ V < lev ωT := fun h => hωlev (lt_of_lt_of_le h (lev_le_of_le hωT))
  have hshω : sh V (add V ω) ω = ω := sh_fix hωot hωlev
  have hshωT : sh V (add V ω) ωT = ωT := sh_fix hωTot hωTlev
  have hsubV : ∀ Y, sub (add V Y) V = Y := fun Y => by
    rw [sub_add_dist Y hV hV (le_refl _), sub_self_T]; rfl
  have hheadT : head ωT ≤ ω := by rw [hωTf]; show psi a1 b1 z ≤ ω; rw [← hωTf]; exact hωT
  have key : ∀ k, ∃ X, X ≠ z ∧ isOT X = true ∧ head X ≤ ω ∧
      tqN V (add V ω) t1 (k + 1) = app (add V ω) X := by
    intro k
    induction k with
    | zero =>
      refine ⟨ωT, by rw [hωTf]; simp, hωTot, hheadT, ?_⟩
      show add (add V ω) (sh V (add V ω) (sub t1 V)) = _
      rw [ht1e, hsubV, hshωT]
      exact add_eq_app_of_last hs'ot (by rw [hlast]; exact hheadT)
    | succ k ih =>
      obtain ⟨X, _, hXot, hXh, hXe⟩ := ih
      have hXsh := isOT_sh hV hs'ot hVs hXot
      have hX' : head (sh V (add V ω) X) ≤ ω := by
        rw [head_sh]
        exact le_of_le_of_eq (sh_le_sh hV hs'ot (le_of_lt hVs) (isOT_headT hXot) hωot hXh) hshω
      have happ : add ω (sh V (add V ω) X) = app ω (sh V (add V ω) X) :=
        add_eq_app_of_last hωot (by rw [hωlast]; exact hX')
      have hhd : head (app ω (sh V (add V ω) X)) = ω := by rw [hωf]; rfl
      refine ⟨app ω (sh V (add V ω) X), by rw [hωf]; simp [app], by rw [← happ]; exact isOT_add hωot hXsh,
        by rw [hhd], ?_⟩
      show add (add V ω) (sh V (add V ω) (sub (tqN V (add V ω) t1 (k + 1)) V)) = _
      rw [hXe, ← add_eq_app_of_last hs'ot (by rw [hlast]; exact hXh),
        sub_add_dist X hV hs'ot (le_of_lt hVs), hsubV, add_eq_app_of_last hωot (by rw [hωlast]; exact hXh),
        sh_app, hshω]
      exact add_eq_app_of_last hs'ot (by rw [hlast, hhd])
  obtain ⟨X, hX0, _, _, hXe⟩ := key k
  exact ⟨X, hX0, hXe⟩

end G

namespace V3Main.SeedPF
open WfExQ1 WfExQ2 G

theorem t2SeedQNFCAll_holdsV3 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) :
    T2SeedQNFCAll M ρ r L q Lc := by
  intro τ hτ t1 ht1 k
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  obtain ⟨ωT, hbase, _, hωTot, ⟨a1, b1, hωTf⟩, hωT, _⟩ :=
    qn_take_t1LV3 hM hS I Ctx hlen hr hq hqr hCLM hτ
  have ht1e : t1 = add (ρ.v r) ωT := by
    have he := app_left_cancel (ht1.symm.trans hbase)
    simp only [psi.injEq] at he
    exact he.1
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨Txb, _, _, _, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at Txb
  set V := ρ.v r with hVdef
  have hWot : isOT (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map
      (bumpTerm M ρ q))) = true := by
    apply isOT_sumN
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact isOT_one
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm I.good q j
  set ω := omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map
      (bumpTerm M ρ q))) with hωdef
  have hωot : isOT ω = true := isOT_omega hWot
  obtain ⟨a, b, hωf⟩ := omega_psi_form (sumN (one :: ((children M q).filter
    (fun d => decide (d < r + L))).map (bumpTerm M ρ q)))
  rw [← hωdef] at hωf
  have hV : isOT V = true := I.good.ot_v r hrM
  have hs'ot : isOT (add V ω) = true := isOT_add hV hωot
  have hVs : V < add V ω := qnS_gt M ρ r L q
  have hlast : last (add V ω) = ω := by
    obtain ⟨P, hP, _⟩ := add_eq_app_prefix V ω
    rw [hP, last_app P (by rw [hωf]; simp), hωf]; rfl
  have hωlast : last ω = ω := by rw [hωf]; rfl
  have hωlev : ¬ V < lev ω := qn_omega_lev hX hJ I.cons I.good I.rank (by omega) hr hq hpq Txb
  have hωTlev : ¬ V < lev ωT := fun h => hωlev (lt_of_lt_of_le h (lev_le_of_le hωT))
  have hshω : sh V (add V ω) ω = ω := sh_fix hωot hωlev
  have hshωT : sh V (add V ω) ωT = ωT := sh_fix hωTot hωTlev
  have hsubV : ∀ Y, sub (add V Y) V = Y := fun Y => by
    rw [sub_add_dist Y hV hV (le_refl _), sub_self_T]; rfl
  have hheadT : head ωT ≤ ω := by rw [hωTf]; show psi a1 b1 z ≤ ω; rw [← hωTf]; exact hωT
  have key : ∀ k, ∃ X, X ≠ z ∧ isOT X = true ∧ head X ≤ ω ∧
      tqN V (add V ω) t1 (k + 1) = app (add V ω) X := by
    intro k
    induction k with
    | zero =>
      refine ⟨ωT, by rw [hωTf]; simp, hωTot, hheadT, ?_⟩
      show add (add V ω) (sh V (add V ω) (sub t1 V)) = _
      rw [ht1e, hsubV, hshωT]
      exact add_eq_app_of_last hs'ot (by rw [hlast]; exact hheadT)
    | succ k ih =>
      obtain ⟨X, _, hXot, hXh, hXe⟩ := ih
      have hXsh := isOT_sh hV hs'ot hVs hXot
      have hX' : head (sh V (add V ω) X) ≤ ω := by
        rw [head_sh]
        exact le_of_le_of_eq (sh_le_sh hV hs'ot (le_of_lt hVs) (isOT_headT hXot) hωot hXh) hshω
      have happ : add ω (sh V (add V ω) X) = app ω (sh V (add V ω) X) :=
        add_eq_app_of_last hωot (by rw [hωlast]; exact hX')
      have hhd : head (app ω (sh V (add V ω) X)) = ω := by rw [hωf]; rfl
      refine ⟨app ω (sh V (add V ω) X), by rw [hωf]; simp [app], by rw [← happ]; exact isOT_add hωot hXsh,
        by rw [hhd], ?_⟩
      show add (add V ω) (sh V (add V ω) (sub (tqN V (add V ω) t1 (k + 1)) V)) = _
      rw [hXe, ← add_eq_app_of_last hs'ot (by rw [hlast]; exact hXh),
        sub_add_dist X hV hs'ot (le_of_lt hVs), hsubV, add_eq_app_of_last hωot (by rw [hωlast]; exact hXh),
        sh_app, hshω]
      exact add_eq_app_of_last hs'ot (by rw [hlast, hhd])
  obtain ⟨X, hX0, _, _, hXe⟩ := key k
  exact ⟨X, hX0, hXe⟩

end V3Main.SeedPF

end Ytosk

#print axioms Ytosk.G.t2SeedQNFCAll_holds
#print axioms Ytosk.V3Main.SeedPF.t2SeedQNFCAll_holdsV3

namespace Ytosk
open T Classical WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem seed_last_qnAll {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (R : Res3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) (hRes : T2SeedQNRes M ρ r L q Lc)
    {τ0 : Valn} (hC0 : Cons (M.take (r + L)) τ0) (hR0 : ∃ rk0, Rk (M.take (r + L)) rk0)
    (n : Nat) (hn : 2 ≤ n)
    (hGlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ)
    (σ : Valn) (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ) :
    ∃ ft, CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) r = Lc ++ [q] ∧
      CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) q = [r + L] ∧
      σ.v r = ρ.v r ∧ (∀ d ∈ Lc, σ.o d = ρ.o d) ∧ σ.v (r + L) = qnS M ρ r L q ∧
      σ.v q = qnS M ρ r L q ∧
      σ.o q = psi (qnS M ρ r L q) (app (t2B (ρ.v r) ρ Lc) (psi ft z z)) z ∧
      (∀ g ∈ summands (app (t2B (ρ.v r) ρ Lc) (psi ft z z)), ¬ g < psi (succ (qnS M ρ r L q)) z z) ∧
      (∃ X, X ≠ z ∧ ft = app (qnS M ρ r L q) X) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  set V := ρ.v r with hVdef
  set B := t2B V ρ Lc with hBdef
  set s' := qnS M ρ r L q with hs'def
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = TRIO.gexp M r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hRk : ∀ m, 1 ≤ m → ∃ rk', Rk (TRIO.gexp M r L d0 d1 m) rk' := fun m hm => by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank m hm
    rw [hexp m] at h'; exact ⟨rk', h'⟩
  have hs'ot : isOT s' = true := qnS_ot I hrM L q
  have hP1 : TRIO.gexp M r L d0 d1 1 = M.take (r + L) := gexp_one_gen hlen
  have hv0 := v_take_of_untopped I hlen (par_lt M 2 _ _ hr) (topP_C hM hS I hlen hr hq hqr) hC0
  obtain ⟨t1, ht1, hch⟩ := hRes.base τ0 hC0
  obtain ⟨rkN, hRN⟩ := hRk n (by omega)
  have hvq : σ.v q = s' := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  obtain ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩ : CL (TRIO.gexp M r L d0 d1 n) r = Lc ++ [q] ∧
      CL (TRIO.gexp M r L d0 d1 n) q = [r + L] ∧ σ.v r = V ∧ (∀ d ∈ Lc, σ.o d = ρ.o d) ∧
      σ.v (r + L) = s' ∧
      σ.o q = psi s' (step s' z s' (sh V s' (app B (psi (tqN V s' t1 (n - 2)) z z))) z) z := by
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · have hn2 : n = 2 := by omega
      subst hn2
      have hCP : Cons (TRIO.gexp M r L d0 d1 (2 - 1)) τ0 := by rw [show (2 - 1 : Nat) = 1 from rfl, hP1]; exact hC0
      have hGP : Good3 (TRIO.gexp M r L d0 d1 (2 - 1)) τ0 := hGlow 1 (le_refl 1) (by omega) τ0 hCP
      obtain ⟨rk0, hRk0⟩ := hR0
      have hRP : Rk (TRIO.gexp M r L d0 d1 (2 - 1)) rk0 := by rw [show (2 - 1 : Nat) = 1 from rfl, hP1]; exact hRk0
      obtain ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩ :=
        G.seed_frame_data_qn hM hS I R hz h2 hlen hr hq hqr hCLM (le_refl 2) hCN hRN hCP hGP hRP
      rw [← hd0def, ← hd1def] at hCLN hCLNq hoq
      rw [show (2 - 1 : Nat) = 1 from rfl, hP1, ht1, hv0] at hoq
      rw [hvq, qnS_vxs] at hvx
      rw [hvq, hvx, G.spArg_nil] at hoq
      exact ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩
    · obtain ⟨rkP, hRP⟩ := hRk (n - 1) (by omega)
      have hCP : Cons (TRIO.gexp M r L d0 d1 (n - 1)) (rhsIt _ (rkBound _ rkP)) := cons_of_rk hRP
      have hGP := hGlow (n - 1) (by omega) (by omega) _ hCP
      obtain ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩ :=
        G.seed_frame_data_qn hM hS I R hz h2 hlen hr hq hqr hCLM hn hCN hRN hCP hGP hRP
      rw [← hd0def, ← hd1def] at hCLN hCLNq hoq
      have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
      have hrP : r < (TRIO.gexp M r L d0 d1 (n - 1)).length := by
        have : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hqP : q < (TRIO.gexp M r L d0 d1 (n - 1)).length := by
        have : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hval := seed_r_value_qn hM hS I R hz h2 hlen hr hq hqr hCLM hRes hC0 hR0 hv0 ht1
        (fun k => ⟨(hch k).1, (hch k).2.1⟩) (n - 1) (by omega)
        (fun m h1 h2' τ hτ => hGlow m h1 (by omega) τ hτ) _ hCP (hGP.ot_o q hqP) (cl_vals hCP hGP hrP).2
      have hform := o_cl_eq hCP hGP hrP
      rw [hval] at hform
      simp only [psi.injEq] at hform
      have h21 := hform.2.1
      rw [← hform.1] at h21
      rw [← hform.1, ← h21, show n - 1 - 1 = n - 2 by omega] at hoq
      rw [hvq, qnS_vxs] at hvx
      rw [hvq, hvx, G.spArg_nil] at hoq
      exact ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩
  set t := tqN V s' t1 (n - 2) with htdef
  have hat : V < t := (hch (n - 2)).1
  have hts : ¬ shf V s' t < succ s' := (hch (n - 2)).2.1
  have hσB := hRes.σB
  have hBc := hRes.Bc
  have hhigh : ∀ g ∈ summands (app B (psi (shf V s' t) z z)), ¬ g < psi (succ s') z z := by
    intro g hg
    rw [summands_app] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hBc g hg
    · simp [summands] at hg; rw [hg]
      intro hlt
      rw [psi_lt_psi_z_iff] at hlt
      rcases hlt with h | ⟨_, h⟩
      · exact hts h
      · exact T.not_lt_z _ h
  have hinner : step s' z s' (sh V s' (app B (psi t z z))) z = app B (psi (shf V s' t) z z) := by
    rw [sh_app, hσB, sh_psi_gt hat, sh_z]
    have hne : app B (psi (shf V s' t) z z) ≠ z := by
      intro h; cases hB : B with
      | z => rw [hB] at h; simp at h
      | psi _ _ _ => rw [hB] at h; simp at h
    have hzlt : z < app B (psi (shf V s' t) z z) := by
      cases h : app B (psi (shf V s' t) z z) with
      | z => exact absurd h hne
      | psi _ _ _ => exact T.z_lt_psi _ _ _
    unfold step
    rw [if_pos ⟨hzlt, psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, hzlt⟩)⟩]
    exact H_of_high hs'ot hhigh
  rw [hinner] at hoq
  refine ⟨shf V s' t, hCLN, hCLNq, hvr, hLc, hvx, hvq, hoq, hhigh, ?_⟩
  obtain ⟨X, hX0, hXe⟩ := G.t2SeedQNFCAll_holds hM hS I R hlen hr hq hqr hCLM τ0 hC0 t1 ht1 (n - 2)
  exact ⟨X, hX0, hXe⟩
end Ytosk

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem seed_last_qnV3All {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
    {Lc : List Nat} (hCLM : CL M r = Lc ++ [q]) (hRes : QNRel M ρ r L q Lc)
    {τ0 : Valn} (hC0 : Cons (M.take (r + L)) τ0) (hR0 : ∃ rk0, Rk (M.take (r + L)) rk0)
    (n : Nat) (hn : 2 ≤ n)
    (hGlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ)
    (σ : Valn) (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ) :
    ∃ ft, CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) r = Lc ++ [q] ∧
      CL (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) q = [r + L] ∧
      σ.v r = ρ.v r ∧ (∀ d ∈ Lc, σ.o d = ρ.o d) ∧ σ.v (r + L) = qnS M ρ r L q ∧
      σ.v q = qnS M ρ r L q ∧
      σ.o q = psi (qnS M ρ r L q) (app (t2B (ρ.v r) ρ Lc) (psi ft z z)) z ∧
      (∀ g ∈ summands (app (t2B (ρ.v r) ρ Lc) (psi ft z z)), ¬ g < psi (succ (qnS M ρ r L q)) z z) ∧
      (∃ X, X ≠ z ∧ ft = app (qnS M ρ r L q) X) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  set V := ρ.v r with hVdef
  set B := t2B V ρ Lc with hBdef
  set s' := qnS M ρ r L q with hs'def
  have hqcl : q ∈ CL M r := by rw [hCLM]; simp
  have hpq : par M 0 q = some r := (mem_children_iff.mp (cl_mem_children hqcl)).2
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hlen2 : 2 ≤ M.length := by omega
  have hzT : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := fun h => hz ((col_zero_iff M _).mpr h)
  have hexp : ∀ m, expand M m = TRIO.gexp M r L d0 d1 m := by
    intro m
    have h := expand_eq_gexp M m hlen2 hzT (by rw [h2, show M.length - 1 = r + L by omega]; exact hr)
    rw [h2, show M.length - 1 = r + L by omega] at h
    simp only [show (0 < 2) from by omega, show (1 < 2) from by omega, if_true,
      Nat.add_sub_cancel_left] at h
    exact h
  have hRk : ∀ m, 1 ≤ m → ∃ rk', Rk (TRIO.gexp M r L d0 d1 m) rk' := fun m hm => by
    obtain ⟨rk', h'⟩ := rk_expand_t2 hX hJ hz h2 I.rank m hm
    rw [hexp m] at h'; exact ⟨rk', h'⟩
  have hs'ot : isOT s' = true := qnS_ot I hrM L q
  have hP1 : TRIO.gexp M r L d0 d1 1 = M.take (r + L) := gexp_one_gen hlen
  have hv0 := v_take_of_untopped I hlen (par_lt M 2 _ _ hr) (topP_C hM hS I hlen hr hq hqr) hC0
  obtain ⟨t1, ht1, hch⟩ := hRes.base τ0 hC0
  obtain ⟨rkN, hRN⟩ := hRk n (by omega)
  have hvq : σ.v q = s' := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  obtain ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩ : CL (TRIO.gexp M r L d0 d1 n) r = Lc ++ [q] ∧
      CL (TRIO.gexp M r L d0 d1 n) q = [r + L] ∧ σ.v r = V ∧ (∀ d ∈ Lc, σ.o d = ρ.o d) ∧
      σ.v (r + L) = s' ∧
      σ.o q = psi s' (step s' z s' (sh V s' (app B (psi (tqN V s' t1 (n - 2)) z z))) z) z := by
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · have hn2 : n = 2 := by omega
      subst hn2
      have hCP : Cons (TRIO.gexp M r L d0 d1 (2 - 1)) τ0 := by rw [show (2 - 1 : Nat) = 1 from rfl, hP1]; exact hC0
      have hGP : Good3 (TRIO.gexp M r L d0 d1 (2 - 1)) τ0 := hGlow 1 (le_refl 1) (by omega) τ0 hCP
      obtain ⟨rk0, hRk0⟩ := hR0
      have hRP : Rk (TRIO.gexp M r L d0 d1 (2 - 1)) rk0 := by rw [show (2 - 1 : Nat) = 1 from rfl, hP1]; exact hRk0
      obtain ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩ :=
        seed_frame_data_qnV3 hM hS I Ctx hz h2 hlen hr hq hqr hCLM (le_refl 2) hCN hRN hCP hGP hRP
      rw [← hd0def, ← hd1def] at hCLN hCLNq hoq
      rw [show (2 - 1 : Nat) = 1 from rfl, hP1, ht1, hv0] at hoq
      rw [hvq, qnS_vxs] at hvx
      rw [hvq, hvx, G.spArg_nil] at hoq
      exact ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩
    · obtain ⟨rkP, hRP⟩ := hRk (n - 1) (by omega)
      have hCP : Cons (TRIO.gexp M r L d0 d1 (n - 1)) (rhsIt _ (rkBound _ rkP)) := cons_of_rk hRP
      have hGP := hGlow (n - 1) (by omega) (by omega) _ hCP
      obtain ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩ :=
        seed_frame_data_qnV3 hM hS I Ctx hz h2 hlen hr hq hqr hCLM hn hCN hRN hCP hGP hRP
      rw [← hd0def, ← hd1def] at hCLN hCLNq hoq
      have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
      have hrP : r < (TRIO.gexp M r L d0 d1 (n - 1)).length := by
        have : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hqP : q < (TRIO.gexp M r L d0 d1 (n - 1)).length := by
        have : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hval := seed_r_value_qnV3 hM hS I Ctx hz h2 hlen hr hq hqr hCLM hRes hC0 hR0 hv0 ht1
        (fun k => ⟨(hch k).1, (hch k).2⟩) (n - 1) (by omega)
        (fun m h1 h2' τ hτ => hGlow m h1 (by omega) τ hτ) _ hCP (hGP.ot_o q hqP) (cl_vals hCP hGP hrP).2
      have hform := o_cl_eq hCP hGP hrP
      rw [hval] at hform
      simp only [psi.injEq] at hform
      have h21 := hform.2.1
      rw [← hform.1] at h21
      rw [← hform.1, ← h21, show n - 1 - 1 = n - 2 by omega] at hoq
      rw [hvq, qnS_vxs] at hvx
      rw [hvq, hvx, G.spArg_nil] at hoq
      exact ⟨hCLN, hCLNq, hvr, hLc, hvx, hoq⟩
  set t := tqN V s' t1 (n - 2) with htdef
  have hat : V < t := (hch (n - 2)).1
  have hts : ¬ shf V s' t < succ s' := (hch (n - 2)).2
  have hσB := hRes.σB
  have hBc := hRes.Bc
  have hhigh : ∀ g ∈ summands (app B (psi (shf V s' t) z z)), ¬ g < psi (succ s') z z := by
    intro g hg
    rw [summands_app] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hBc g hg
    · simp [summands] at hg; rw [hg]
      intro hlt
      rw [psi_lt_psi_z_iff] at hlt
      rcases hlt with h | ⟨_, h⟩
      · exact hts h
      · exact T.not_lt_z _ h
  have hinner : step s' z s' (sh V s' (app B (psi t z z))) z = app B (psi (shf V s' t) z z) := by
    rw [sh_app, hσB, sh_psi_gt hat, sh_z]
    have hne : app B (psi (shf V s' t) z z) ≠ z := by
      intro h; cases hB : B with
      | z => rw [hB] at h; simp at h
      | psi _ _ _ => rw [hB] at h; simp at h
    have hzlt : z < app B (psi (shf V s' t) z z) := by
      cases h : app B (psi (shf V s' t) z z) with
      | z => exact absurd h hne
      | psi _ _ _ => exact T.z_lt_psi _ _ _
    unfold step
    rw [if_pos ⟨hzlt, psi_lt_psi_z_iff.mpr (Or.inr ⟨rfl, hzlt⟩)⟩]
    exact H_of_high hs'ot hhigh
  rw [hinner] at hoq
  refine ⟨shf V s' t, hCLN, hCLNq, hvr, hLc, hvx, hvq, hoq, hhigh, ?_⟩
  obtain ⟨X, hX0, hXe⟩ := t2SeedQNFCAll_holdsV3 hM hS I Ctx hlen hr hq hqr hCLM τ0 hC0 t1 ht1 (n - 2)
  exact ⟨X, hX0, hXe⟩
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.seed_last_qnAll
#print axioms Ytosk.V3Main.SeedPF.seed_last_qnV3All
