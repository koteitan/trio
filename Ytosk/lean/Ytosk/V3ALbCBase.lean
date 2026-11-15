/-
**t = 2, class cnt: the base call `(o, r)` (2026-11-15, agent LbC).**

Class cnt (`x` is not the bump child of `q = P_0(x)`, no column upgrades to `x`) has `q = r`. Then
- `seed_r_value_cnt` : `o_{M[n]}(r) = ψ_V(Z_{n−2})`, `Z = seqS V B W_1` (from `o_r_level_qrV3`, by induction on `n`;
  as `seed_r_value_qrV3` but without `QRRel.w1`, so without the open `QRNoSwitchD`),
- `base_cnt` : `fsD(o_M(r), k) < o_{M[k+2]}(r)` (strict, so it serves `k = 0`), and `o_M(r) = ψ_V(X)` with `X ≠ 0`
  not a successor.
The upper bound `o_N(r) ≤ o_M(r)` is not proved here: it is the seed field of `T2BelowAtV3U2` (V3ALbCMain).
-/
import Ytosk.V3ALbCTerm

namespace Ytosk.ALbC
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF WfExQ1 WfExQ2 G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem app_om_ne_z (B s : T) : app B (psi s z z) ≠ z := by
  intro h0
  have := WfQrL12.last_app_single (s := s) (y := z) B
  rw [h0] at this; simp [last] at this

theorem isSucc_app_om (B : T) {s : T} (hsz : s ≠ z) : isSucc (app B (psi s z z)) = false := by
  unfold isSucc
  rw [WfQrL12.last_app_single]
  have : (psi s z z == one) = false := by
    rw [beq_eq_false_iff_ne]
    intro h1; unfold one at h1
    exact hsz (T.psi.inj h1).1
  exact this

/-- **The value of the seed `r` in every `M[n]`** (`n ≥ 2`, `q = r`, no upgrade into `x`):
`ψ_V(seqS V B W₁ (n − 2))`. No assumption on the trigger at level 0. -/
theorem seed_r_value_cnt {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    {Lc : List Nat} (hCLM : CL M r = Lc ++ [r + L])
    {τ0 : Valn} (hC0 : Cons (M.take (r + L)) τ0) (hR0 : ∃ rk0, Rk (M.take (r + L)) rk0) :
    ∀ n, 2 ≤ n →
      (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ) →
      ∀ σ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ →
        σ.o r = psi (ρ.v r) (seqS (ρ.v r) (t2B (ρ.v r) ρ Lc) (t2W1 (M.take (r + L)) (ρ.v r) τ0 r) (n - 2)) z := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  set V := ρ.v r with hVdef
  set B := t2B V ρ Lc with hBdef
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hxM : r + L < M.length := by omega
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
  have hks1 : succ V < ρ.v (r + L) := by
    rw [v_x_qr I hlen hr]; exact app_natT_lt_add_w _ 1
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ihs =>
  intro hGlow σ hCN
  obtain ⟨rkN, hRN⟩ := hRk n (by omega)
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · -- `n = 2`: the base `P = M.take x`
    have hn2 : n = 2 := by omega
    subst hn2
    have hP1 : TRIO.gexp M r L d0 d1 1 = M.take (r + L) := gexp_one_gen hlen
    have hCP : Cons (TRIO.gexp M r L d0 d1 1) τ0 := by rw [hP1]; exact hC0
    have hGP : Good3 (TRIO.gexp M r L d0 d1 1) τ0 := hGlow 1 (le_refl 1) (by omega) τ0 hCP
    obtain ⟨rk0, hRk0⟩ := hR0
    have hRP : Rk (TRIO.gexp M r L d0 d1 1) rk0 := by rw [hP1]; exact hRk0
    have h := o_r_level_qrV3 hM hS I Ctx hz h2 hlen hr hq hXu hCLM (le_refl 2) hCN hRN hCP hGP hRP hks1
    rw [← hd0def, ← hd1def] at h
    rw [show (2 - 1 : Nat) = 1 from rfl, hP1] at h
    rw [h]
    rfl
  · -- `n ≥ 3`: from `M[n − 1]`
    obtain ⟨rkP, hRP⟩ := hRk (n - 1) (by omega)
    have hCP : Cons (TRIO.gexp M r L d0 d1 (n - 1)) (rhsIt _ (rkBound _ rkP)) := cons_of_rk hRP
    have hGP := hGlow (n - 1) (by omega) (by omega) _ hCP
    have hP := ihs (n - 1) (by omega) (by omega) (fun m h1 h2' τ hτ => hGlow m h1 (by omega) τ hτ) _ hCP
    have h := o_r_level_qrV3 hM hS I Ctx hz h2 hlen hr hq hXu hCLM hn hCN hRN hCP hGP hRP hks1
    have hlP : (TRIO.gexp M r L d0 d1 (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
    have hrP : r < (TRIO.gexp M r L d0 d1 (n - 1)).length := by
      have : L ≤ (n - 1) * L := Nat.le_mul_of_pos_left L (by omega)
      omega
    have hform := o_cl_eq hCP hGP hrP
    rw [hP] at hform
    simp only [psi.injEq] at hform
    have h21 := hform.2.1
    rw [← hform.1] at h21
    rw [← hd0def, ← hd1def] at h
    rw [h, ← hform.1, ← h21]
    show psi V (step V B (succ V) (sh V (succ V) (seqS V B _ (n - 1 - 2))) z) z = psi V (seqS V B _ (n - 2)) z
    rw [show n - 2 = (n - 1 - 2) + 1 by omega]
    rfl

/-- **The base of class cnt** (`q = r`, no upgrade into `x`): `fsD(o_M(r), k) < o_{M[k+2]}(r)`, and the
form of `o_M(r)`. `hGood`: the expansions `M[m]`, `m ≥ 1`, have `Good3`. -/
theorem base_cnt {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk) (Ctx : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some r) (hXu : ∀ i, upg M i ≠ some (r + L))
    (hGood : ∀ m, 1 ≤ m → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
        (entry M 1 (r + L) - entry M 1 r) m) τ)
    {k : Nat} {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) (k + 2)) σ) :
    fsD (ρ.o r) (natT k) < σ.o r ∧ ∃ X, ρ.o r = psi (ρ.v r) X z ∧ X ≠ z ∧ isSucc X = false := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  set d0 := entry M 0 (r + L) - entry M 0 r with hd0def
  set d1 := entry M 1 (r + L) - entry M 1 r with hd1def
  have hrx : r < r + L := par_lt M 0 _ _ hq
  have hL0 : 0 < L := by omega
  have hrM : r < M.length := by omega
  have hxM : r + L < M.length := by omega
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
  -- `CL M r = Lc ++ [x]`
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hxbr : col M (r + L) ≠ bump M r := fun h => by
    have := e1_of_col (show col M (r + L) = (entry M 0 r + 1, entry M 1 r, 1) from h); omega
  have hxc : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hq⟩
  have hxcnt : Counted M r (r + L) := counted_r_x hlen hL0 hq hXu hxbr
  have hsplit := children_split_x hlen hxc
  obtain ⟨Lc, hCLM⟩ : ∃ Lc, CL M r = Lc ++ [r + L] := by
    refine ⟨((children M r).filter (fun d => decide (d < r + L))).filter
      (fun c => decide (Counted M r c)), ?_⟩
    unfold CL; conv_lhs => rw [hsplit, List.filter_append]
    simp [hxcnt]
  obtain ⟨hBc, hBot, hoM⟩ := qr_M_side I hlen hrx hCLM
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have hσB : sh (ρ.v r) (succ (ρ.v r)) (t2B (ρ.v r) ρ Lc) = t2B (ρ.v r) ρ Lc :=
    tame_sigmaB_std hM hS I hlen hr hq hXu hCLM
  have hvx := v_x_qr I hlen hr
  have hks : ∀ j, addN (ρ.v r) j < ρ.v (r + L) := fun j => by
    rw [hvx]; exact app_natT_lt_add_w _ j
  -- the drop valuation of `M.take x`
  obtain ⟨hC0, hR0, hG0, -⟩ := t2_drop_ctxV3 I (Ctx.drop (by omega)) hlen
  have hval := seed_r_value_cnt hM hS I Ctx hz h2 hlen hr hq hXu hCLM hC0 ⟨rk, hR0⟩
  rw [← hd0def, ← hd1def] at hval
  have hlenN : ∀ m, 1 ≤ m → r + L ≤ r + m * L := fun m hm => by
    have : L ≤ m * L := Nat.le_mul_of_pos_left L (by omega)
    omega
  -- standard form at every level
  have hOT : ∀ j, isOT (psi (ρ.v r) (seqS (ρ.v r) (t2B (ρ.v r) ρ Lc)
      (t2W1 (M.take (r + L)) (ρ.v r) (drop1 M (r + L) rk) r) j) z) = true := by
    intro j
    obtain ⟨rkj, hRj⟩ := hRk (j + 2) (by omega)
    have hCj := cons_of_rk hRj
    have hGj := hGood (j + 2) (by omega) _ hCj
    have h := hval (j + 2) (by omega) (fun m h1 _ τ hτ => hGood m h1 τ hτ) _ hCj
    rw [show j + 2 - 2 = j by omega] at h
    rw [← h]
    exact hGj.ot_o r (by rw [TRIO.gexp_length hlen]; have := hlenN (j + 2) (by omega); omega)
  -- `ψ_{V+1}(W₁)` is the value of `x` in `M[2]`
  have hW1 : isOT (psi (succ (ρ.v r)) (t2W1 (M.take (r + L)) (ρ.v r) (drop1 M (r + L) rk) r) z) = true := by
    obtain ⟨rk2, hR2⟩ := hRk 2 (by omega)
    have hC2 := cons_of_rk hR2
    have hG2 := hGood 2 (by omega) _ hC2
    have hP1 : TRIO.gexp M r L d0 d1 1 = M.take (r + L) := gexp_one_gen hlen
    have hCP : Cons (TRIO.gexp M r L d0 d1 1) (drop1 M (r + L) rk) := by rw [hP1]; exact hC0
    have hGP : Good3 (TRIO.gexp M r L d0 d1 1) (drop1 M (r + L) rk) := by rw [hP1]; exact hG0
    have hRP : Rk (TRIO.gexp M r L d0 d1 1) rk := by rw [hP1]; exact hR0
    have h := (seed_frame_data_qrV3 hM hS I Ctx hz h2 hlen hr hq hXu hCLM (le_refl 2) hC2 hR2 hCP hGP
      hRP).2.2.2
    rw [← hd0def, ← hd1def] at h
    rw [show (2 - 1 : Nat) = 1 from rfl, hP1] at h
    have hot := hG2.ot_o (r + L) (by
      rw [TRIO.gexp_length hlen]; have : 2 * L = L + L := by omega
      omega)
    rw [h] at hot
    exact hot
  have hJ' := seqS_lb hVot hBot hσB hBc hks hW1 hOT k
  have hσ := hval (k + 2) (by omega) (fun m h1 _ τ hτ => hGood m h1 τ hτ) σ hCN
  rw [show k + 2 - 2 = k by omega] at hσ
  have hsz : ρ.v (r + L) ≠ z := by
    intro h0
    have := hks 0
    rw [h0] at this
    exact T.not_lt_z _ this
  refine ⟨?_, _, hoM, app_om_ne_z _ _, isSucc_app_om _ hsz⟩
  rw [hoM, hσ]
  exact fsD_base_lt hvx hJ'

end Ytosk.ALbC

#print axioms Ytosk.ALbC.seed_r_value_cnt
#print axioms Ytosk.ALbC.base_cnt
