/-
**The levels of a copy column, along the path (agent CpF).**

`N = M[n]`, `P = M[n − 1]`, `V = v_P(r)`, `V′ = v_N(r + L)`, `f = shf V V′`.  A rewriting frame `(k + L, c + L)` of `N`
at a copy column (`k ≥ r`) is the image of the frame `(k, c)` of `P`, and the frame of `P` rewrites too
(`trig_sh_back` for the guarded columns, equal values at the unguarded ones; `copyFrame_trig_back`).  Hence a path
level `u` of a copy column `i + L` of `N` is (`pathLv_copy`)
- the value `v_N(k + L)` of a copy column above it, where `v_P(k)` is a path level of `i` in `P`, and `k` is guarded
  if `i` is; or
- a path level of the copy root `r + L` in `N`, and then every level of `r` in `P` is a level of `i` in `P`.
With `v_N(k + L) = f(v_P(k))` at the guarded and `= v_P(k)` at the unguarded columns, `T2VRACopyLev3` holds at the own
level and at the levels of the first kind, except when `i` is unguarded and `k` is guarded.  The rest are two special
cases of `T2VRACopyLev3` itself: `T2VRACopyLevRt` (path levels of the copy root) and `T2VRACopyLevU` (an unguarded
column below a guarded one) (`t2VRACopyLev3_of_rt`).  In `T2VRACopyLevRt` the levels `V` and (guarded) `V′` are
immediate; the rest is `T2VRACopyLevRt2` (`t2VRACopyLevRt_of_2`, `inv3V3_resCpF8`).
-/
import Ytosk.V3ACpFVpKG

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The trigger of a shifted frame gives the trigger of the frame** (the first part of the proof of
`qVRAt_sh_ge`). -/
theorem trig_sh_back {V V' a : T} {Lv : List T} {cv : T} (hV : isOT V = true) (hV' : isOT V' = true)
    (hVV : V < V') (ha : isOT a = true) (hVa : V ≤ a) (hs : ∀ t ∈ Lv ++ [cv], Single t)
    (hp : (Lv ++ [cv]).Pairwise (fun a b => b ≤ a)) (hlev : V < a ∨ ∀ t ∈ Lv ++ [cv], V < lev t)
    {s' y' : T} (hcv' : sh V V' cv = psi s' y' z)
    (ht' : lt (spArg (shf V V' a) z (sumN (Lv.map (sh V V')))) y' = true ∧
      lt (psi (shf V V' a) z z) (psi s' y' z) = true) :
    ∃ s y, cv = psi s y z ∧ lt (spArg a z (sumN Lv)) y = true ∧ lt (psi a z z) (psi s y z) = true := by
  have hVV' : V ≤ V' := le_of_lt hVV
  have hLs : ∀ t ∈ Lv, Single t := fun t ht => hs t (List.mem_append_left _ ht)
  have hLp : Lv.Pairwise (fun a b => b ≤ a) := (List.pairwise_append.mp hp).1
  obtain ⟨hSot, hSsum⟩ := sumN_dec Lv hLs hLp
  have hlev' : V < a ∨ ∀ q ∈ summands (sumN Lv), lev q ≠ V := by
    rcases hlev with h | h
    · exact Or.inl h
    · right; rw [hSsum]; intro q hq; exact ne_of_gt (h q (List.mem_append_left _ hq))
  have hBot : isOT (spArg a z (sumN Lv)) = true := isOT_spArg a (sumN Lv) z rfl hSot
  have hB : spArg (shf V V' a) z (sumN (Lv.map (sh V V'))) = sh V V' (spArg a z (sumN Lv)) := by
    rw [← sh_sumN hV hV' hVV (fun t ht => (hLs t ht).1)]
    have hsp := sh_spArg hV hV' hVV ha hVa (b := z) rfl hSot hlev'
    rw [sh_z] at hsp
    exact hsp
  obtain ⟨hcvot, s, y, hcv⟩ := hs cv (by simp)
  subst hcv
  have hsot : isOT s = true := isOT_sub hcvot
  have hyot : isOT y = true := isOT_arg hcvot
  rw [hB] at ht'
  by_cases hVs : V < s
  · rw [sh_psi_gt hVs, sh_z] at hcv'
    simp only [psi.injEq] at hcv'
    obtain ⟨rfl, rfl, -⟩ := hcv'
    have hsy : isOT (psi s y z) = true := hcvot
    have ht1 : lt (spArg a z (sumN Lv)) y = true :=
      (sh_lt_iff hV hV' hVV' hBot hyot).mp ht'.1
    have ht2 : lt (psi a z z) (psi s y z) = true := by
      by_cases hVa' : V < a
      · have e1 : sh V V' (psi a z z) = psi (shf V V' a) z z := by rw [sh_psi_gt hVa', sh_z]
        have e2 : sh V V' (psi s y z) = psi (shf V V' s) (sh V V' y) z := by rw [sh_psi_gt hVs, sh_z]
        have h2 : sh V V' (psi a z z) < sh V V' (psi s y z) := by rw [e1, e2]; exact ht'.2
        exact (sh_lt_iff hV hV' hVV' (isOT_psi_zz ha) hsy).mp h2
      · have hVa2 : a = V := by
          rcases (le_iff _ _).mp hVa with h | h
          · exact absurd h hVa'
          · exact h.symm
        show psi a z z < psi s y z
        rw [T.psi_lt_psi]; left; rw [hVa2]; exact hVs
    exact ⟨s, y, rfl, ht1, ht2⟩
  · exfalso
    rw [sh_psi_le hVs, sh_z] at hcv'
    simp only [psi.injEq] at hcv'
    obtain ⟨rfl, rfl, -⟩ := hcv'
    have h2 : psi (shf V V' a) z z < psi s y z := ht'.2
    rw [T.psi_lt_psi] at h2
    have hfs : shf V V' a ≤ s := by
      rcases h2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact le_of_lt h
      · rw [h]
      · rw [h]
    have : V' ≤ V := le_trans (le_shf hV hV' hVV' ha hVa) (le_trans hfs (le_of_not_gt hVs))
    exact absurd hVV (not_lt.mpr this)

/-- **A rewriting frame of a copy column of `N` is the image of a rewriting frame of `P`.** -/
theorem copyFrame_trig_back {N P : Mat} {σ ρ : Valn} {r L : Nat} {V' : T} {g : Nat → Prop}
    (hF : CopyFacts N P σ ρ r L V' g) (hCP : Cons P ρ) (hGP : Good3 P ρ) (hrP : r < P.length)
    (hV' : isOT V' = true) (hVV : ρ.v r < V')
    {i : Nat} (hri : r ≤ i) (hi : i < P.length)
    {Lc : List Nat} {c : Nat} {R : List Nat} (hcl : CL N (i + L) = Lc ++ c :: R) {s y : T}
    (hsy : σ.o c = psi s y z)
    (ht : lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧
      lt (psi (σ.v (i + L)) z z) (psi s y z) = true) :
    ∃ (c0 : Nat) (Lc0 R0 : List Nat) (s0 y0 : T), c = c0 + L ∧ CL P i = Lc0 ++ c0 :: R0 ∧
      ρ.o c0 = psi s0 y0 z ∧
      (lt (spArg (ρ.v i) z (sumN (Lc0.map ρ.o))) y0 = true ∧ lt (psi (ρ.v i) z z) (psi s0 y0 z) = true) := by
  set V := ρ.v r with hVdef
  have hVo : isOT V = true := hGP.ot_v r hrP
  obtain ⟨hcl0, hgc, hngc⟩ := hF i hri hi
  have h := hcl
  rw [hcl0] at h
  obtain ⟨Lc0, rest, hsplit, hLc, hrest⟩ := List.map_eq_append_iff.mp h
  obtain ⟨c0, R0, hrest0, hc, _⟩ := List.map_eq_cons_iff.mp hrest
  rw [hrest0] at hsplit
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
  rw [List.map_map] at ht
  by_cases hgi : g i
  · obtain ⟨hv, hVi, hlt, hd⟩ := hgc hgi
    have hmap : Lc0.map (σ.o ∘ (· + L)) = (Lc0.map ρ.o).map (sh V V') := by
      rw [List.map_map]; apply List.map_congr_left; intro d hd'
      exact (hd d (hmem d (List.mem_append_left _ hd'))).1
    rw [hv, hmap] at ht
    rw [(hd c0 (hmem c0 (by simp))).1] at hsy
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
    obtain ⟨s0, y0, ho, ht1, ht2⟩ :=
      trig_sh_back hVo hV' hVV (hGP.ot_v i hi) hVi hS' hP' hlevel hsy ht
    exact ⟨c0, Lc0, R0, s0, y0, rfl, hsplit, ho, ht1, ht2⟩
  · obtain ⟨hv, hd⟩ := hngc hgi
    have hmap : Lc0.map (σ.o ∘ (· + L)) = Lc0.map ρ.o := by
      apply List.map_congr_left; intro d hd'
      exact hd d (hmem d (List.mem_append_left _ hd'))
    rw [hv, hmap] at ht
    rw [hd c0 (hmem c0 (by simp))] at hsy
    exact ⟨c0, Lc0, R0, s, y, rfl, hsplit, hsy, ht⟩

/-- **The path levels of a copy column of `N`**: the value of a copy column above it, or a path level of the copy
root. -/
theorem pathLv_copy {N P : Mat} {σ ρ : Valn} {r L : Nat} {V' : T} {g : Nat → Prop}
    (hF : CopyFacts N P σ ρ r L V' g) (hCP : Cons P ρ) (hGP : Good3 P ρ) (hrP : r < P.length)
    (hV' : isOT V' = true) (hVV : ρ.v r < V')
    (hpar : ∀ i, r < i → i < P.length → ∃ p, r ≤ p ∧ p < i ∧ par N 0 (i + L) = some (p + L) ∧ (g i → g p))
    {c : Nat} {u : T} (h : PathLvAll N σ c u) :
    ∀ i, r ≤ i → i < P.length → c = i + L →
      (∃ k, r ≤ k ∧ k < P.length ∧ u = σ.v (k + L) ∧ PathLvAll P ρ i (ρ.v k) ∧ (g i → g k)) ∨
      (PathLvAll N σ (r + L) u ∧ ∀ w, LevAt P ρ r w → LevAt P ρ i w) := by
  have hparent : ∀ {k' c' : Nat} {Lc R : List Nat}, CL N k' = Lc ++ c' :: R → par N 0 c' = some k' := by
    intro k' c' Lc R hcl
    have hmem : c' ∈ CL N k' := by rw [hcl]; simp
    have h1 := cl_mem_children hmem
    unfold children at h1
    simpa using (List.mem_filter.mp h1).2
  induction h with
  | @top k' c Lc R s y hcl hsy ht =>
    intro i hri hi hc
    rcases Nat.eq_or_lt_of_le hri with heq | hlt
    · right
      subst heq; subst hc
      exact ⟨PathLvAll.top hcl hsy ht, fun w hw => hw⟩
    · left
      obtain ⟨p, hrp, hpi, hpN, hgp⟩ := hpar i hlt hi
      have hk' : k' = p + L := by
        have h1 := hparent hcl
        rw [hc, hpN] at h1
        exact (Option.some.inj h1).symm
      subst hk'
      obtain ⟨c0, Lc0, R0, s0, y0, hcc, hsplit, ho, htP⟩ :=
        copyFrame_trig_back hF hCP hGP hrP hV' hVV hrp (by omega) hcl hsy ht
      have hc0 : c0 = i := by omega
      subst hc0
      exact ⟨p, hrp, by omega, rfl, PathLvAll.top hsplit ho htP, hgp⟩
  | @step k' c Lc R s y u hcl hsy ht hprev ih =>
    intro i hri hi hc
    rcases Nat.eq_or_lt_of_le hri with heq | hlt
    · right
      subst heq; subst hc
      exact ⟨PathLvAll.step hcl hsy ht hprev, fun w hw => hw⟩
    · obtain ⟨p, hrp, hpi, hpN, hgp⟩ := hpar i hlt hi
      have hk' : k' = p + L := by
        have h1 := hparent hcl
        rw [hc, hpN] at h1
        exact (Option.some.inj h1).symm
      subst hk'
      obtain ⟨c0, Lc0, R0, s0, y0, hcc, hsplit, ho, htP⟩ :=
        copyFrame_trig_back hF hCP hGP hrP hV' hVV hrp (by omega) hcl hsy ht
      have hc0 : c0 = i := by omega
      subst hc0
      rcases ih p hrp (by omega) rfl with ⟨k, hrk, hk, hu, hpath, hgk⟩ | ⟨hroot, htr⟩
      · left
        exact ⟨k, hrk, hk, hu, PathLvAll.step hsplit ho htP hpath, fun hg => hgk (hgp hg)⟩
      · right
        refine ⟨hroot, fun w hw => Or.inr ?_⟩
        rcases htr w hw with h | h
        · rw [h]; exact PathLvAll.top hsplit ho htP
        · exact PathLvAll.step hsplit ho htP h

/-- **The row-0 parent of a copy column** at a step of type `t = 2`: a copy column `i + L` (`i > r`) of `M[n]` has
the parent `p + L`, where `p ≥ r` is the parent of `i` in `M[n − 1]`; the guard goes from `i` to `p`. -/
theorem copyPar_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r) {n : Nat} (hn : 2 ≤ n) :
    ∀ i, r < i → i < (G2 M r L (n - 1)).length → ∃ p, r ≤ p ∧ p < i ∧
      par (G2 M r L n) 0 (i + L) = some (p + L) ∧
      (TRIO.le1 (G2 M r L (n - 1)) r i → TRIO.le1 (G2 M r L (n - 1)) r p) := by
  have hM := C.std
  have hS := C.ne
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hL0 : 0 < L := by omega
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  have he0lt := anc0_e0_lt hA (by omega)
  obtain ⟨he2r, h1lt⟩ := par2_facts hX.z2 (by omega) hr
  have hgx : TRIO.le1 M r (r + L) := by
    obtain ⟨_, _, _, _, hle, _⟩ := (par2_iff M (show r + L < M.length by omega)).mp hr
    exact hle
  have hd0e : entry M 0 (r + L) = entry M 0 r + (entry M 0 (r + L) - entry M 0 r) := by omega
  have hd0 : 0 < entry M 0 (r + L) - entry M 0 r := by omega
  have hd1 : 0 < entry M 1 (r + L) - entry M 1 r := by omega
  intro i hri hi
  have hlenP : (G2 M r L (n - 1)).length = r + (n - 1) * L := TRIO.gexp_length hlen
  rw [hlenP] at hi
  obtain ⟨j, rfl⟩ : ∃ j, i = r + j := ⟨i - r, by omega⟩
  have hj0 : 0 < j := by omega
  have hj : j < (n - 1) * L := by omega
  obtain ⟨p, hp, hrp⟩ := parP_ge hlen hL0 hA hd0e hn hj0 hj
  have hpP : par (G2 M r L (n - 1)) 0 (r + j) = some p := by
    rw [par0_gexp_d1 hlen]; exact hp
  have hpN : par (G2 M r L n) 0 (r + j + L) = some (p + L) := by
    rw [par0_gexp_d1 hlen, show r + j + L = r + L + j by omega,
      par0_gexp_shift hlen hL0 hA hd0e hn hj0 hj, hp]
    rfl
  have hpj : p < r + j := par_lt _ 0 _ _ hpP
  refine ⟨p, hrp, hpj, hpN, fun hg => ?_⟩
  have hAp : Anc0 (G2 M r L (n - 1)) r p := by
    have h := ancP_r hlen hL0 hA hd0e hn hd0 hd1 hgx (a := p - r) (by omega)
    rwa [show r + (p - r) = p by omega] at h
  exact guard_par hAp hpP (by rw [hlenP]; omega) hg

/-- **Residual (t2, copy): the path levels of the copy root.** The statement of `T2VRACopyLev3` for the levels `u`
that are path levels of `r + L` in `M[n]`, at the columns `i` where every level of `r` in `M[n − 1]` is a level of
`i`. -/
def T2VRACopyLevRt (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    ∀ s y, σ.o c = psi s y z →
    (lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧ lt (psi (σ.v (i + L)) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ u, PathLvAll (G2 M r L n) σ (r + L) u → LevAt (G2 M r L n) σ (i + L) u →
      ¬ lt (σ.v (i + L)) u = true →
      (∀ w, LevAt (G2 M r L (n - 1)) ρP r w → LevAt (G2 M r L (n - 1)) ρP i w) →
      (LevAt (G2 M r L (n - 1)) ρP i u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)) ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ ∃ u', LevAt (G2 M r L (n - 1)) ρP i u' ∧ ρP.v r < u' ∧
        u = shf (ρP.v r) (σ.v (r + L)) u') ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ u = σ.v (r + L) ∧ LevAt (G2 M r L (n - 1)) ρP i (ρP.v r))

/-- **Residual (t2, copy): an unguarded column below a guarded one.** If `i` is unguarded, `k ≥ r` is guarded,
`v_P(k)` is a path level of `i` in `M[n − 1]`, and `u = f(v_P(k))` is a level of `i + L` in `M[n]` with
`u ≤ v_N(i + L)`, then `u` is a level of `i` in `M[n − 1]`. -/
def T2VRACopyLevU (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length → ¬ TRIO.le1 (G2 M r L (n - 1)) r i →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    ∀ s y, σ.o c = psi s y z →
    (lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧ lt (psi (σ.v (i + L)) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ k, r ≤ k → k < (G2 M r L (n - 1)).length → TRIO.le1 (G2 M r L (n - 1)) r k →
      PathLvAll (G2 M r L (n - 1)) ρP i (ρP.v k) →
      LevAt (G2 M r L n) σ (i + L) (shf (ρP.v r) (σ.v (r + L)) (ρP.v k)) →
      ¬ lt (σ.v (i + L)) (shf (ρP.v r) (σ.v (r + L)) (ρP.v k)) = true →
      LevAt (G2 M r L (n - 1)) ρP i (shf (ρP.v r) (σ.v (r + L)) (ρP.v k))

/-- **`T2VRACopyLev3`** at a step of type `t = 2` from its two special cases `T2VRACopyLevRt` and
`T2VRACopyLevU`. -/
theorem t2VRACopyLev3_of_rt {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hRt : T2VRACopyLevRt M) (hU : T2VRACopyLevU M) : T2VRACopyLev3 M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku
  obtain ⟨hF, hV', hVV⟩ := copyFacts_step C hz h2 hlen hr hn hCN hCP hGP
  have hrP : r < (G2 M r L (n - 1)).length := Nat.lt_of_le_of_lt hri hi
  have hVo : isOT (ρP.v r) = true := hGP.ot_v r hrP
  have key : ∀ k, r ≤ k → k < (G2 M r L (n - 1)).length → u = σ.v (k + L) →
      LevAt (G2 M r L (n - 1)) ρP i (ρP.v k) → (k = i ∨ PathLvAll (G2 M r L (n - 1)) ρP i (ρP.v k)) →
      (TRIO.le1 (G2 M r L (n - 1)) r i → TRIO.le1 (G2 M r L (n - 1)) r k) →
      (LevAt (G2 M r L (n - 1)) ρP i u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)) ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ ∃ u', LevAt (G2 M r L (n - 1)) ρP i u' ∧ ρP.v r < u' ∧
        u = shf (ρP.v r) (σ.v (r + L)) u') ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ u = σ.v (r + L) ∧ LevAt (G2 M r L (n - 1)) ρP i (ρP.v r)) := by
    intro k hrk hk huk hlev hkp hgik
    obtain ⟨_, hgc, hngc⟩ := hF k hrk hk
    by_cases hgk : TRIO.le1 (G2 M r L (n - 1)) r k
    · obtain ⟨hv, hVk, _, _⟩ := hgc hgk
      by_cases hgi : TRIO.le1 (G2 M r L (n - 1)) r i
      · rcases (le_iff _ _).mp hVk with hlt | heq
        · right; left
          exact ⟨hgi, ρP.v k, hlev, hlt, by rw [huk, hv]⟩
        · right; right
          refine ⟨hgi, ?_, ?_⟩
          · rw [huk, hv, ← heq, shf_self]
          · rw [heq]; exact hlev
      · left
        refine ⟨?_, fun h => absurd h hgi⟩
        rcases hkp with hki | hpath
        · exact absurd (hki ▸ hgk) hgi
        · rw [huk, hv]
          have hu' : LevAt (G2 M r L n) σ (i + L) (shf (ρP.v r) (σ.v (r + L)) (ρP.v k)) := by
            rw [← hv, ← huk]; exact hu
          have hku' : ¬ lt (σ.v (i + L)) (shf (ρP.v r) (σ.v (r + L)) (ρP.v k)) = true := by
            rw [← hv, ← huk]; exact hku
          exact hU r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi hgi Lc c R hCL s y hsy ht hhi
            k hrk hk hgk hpath hu' hku'
    · have hgi : ¬ TRIO.le1 (G2 M r L (n - 1)) r i := fun h => hgk (hgik h)
      left
      refine ⟨?_, fun h => absurd h hgi⟩
      rw [huk, (hngc hgk).1]; exact hlev
  rcases hu with hown | hpath
  · exact key i hri hi hown (Or.inl rfl) (Or.inl rfl) id
  · rcases pathLv_copy hF hCP hGP hrP hV' hVV (copyPar_step C hz h2 hlen hr hn) hpath i hri hi rfl with
      ⟨k, hrk, hk, huk, hp, hg⟩ | ⟨hroot, htr⟩
    · exact key k hrk hk huk (Or.inr hp) (Or.inr hp) hg
    · exact hRt r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hroot
        (Or.inr hpath) hku htr

/-- The residual `T2VRACopyLev3` of `inv3V3_resCpF7` from `T2VRACopyLevRt` and `T2VRACopyLevU`. -/
theorem hLev3_of_rt (hRt : T2AtV3 (fun M _ => T2VRACopyLevRt M)) (hU : T2AtV3 (fun M _ => T2VRACopyLevU M)) :
    T2AtV3 (fun M _ => T2VRACopyLev3 M) :=
  fun M ρ rk C hz h2 => t2VRACopyLev3_of_rt C hz h2 (hRt M ρ rk C hz h2) (hU M ρ rk C hz h2)

/-- **Residual (t2, copy): the path levels of the copy root other than `V` and `V′`.** In the setting of
`T2VRACopyLevRt`, a level `u ≠ V` (and `u ≠ V′` if `i` is guarded) is a path level of `r` in `M[n − 1]`, and
`u ≤ V` if `i` is guarded. -/
def T2VRACopyLevRt2 (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    ∀ s y, σ.o c = psi s y z →
    (lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧ lt (psi (σ.v (i + L)) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ u, PathLvAll (G2 M r L n) σ (r + L) u → LevAt (G2 M r L n) σ (i + L) u →
      ¬ lt (σ.v (i + L)) u = true →
      (∀ w, LevAt (G2 M r L (n - 1)) ρP r w → LevAt (G2 M r L (n - 1)) ρP i w) →
      u ≠ ρP.v r → (TRIO.le1 (G2 M r L (n - 1)) r i → u ≠ σ.v (r + L)) →
      PathLvAll (G2 M r L (n - 1)) ρP r u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)

/-- **`T2VRACopyLevRt` from `T2VRACopyLevRt2`**: at `u = V` the first case holds and at `u = V′` (guarded) the third,
because `V` is a level of `r` in `M[n − 1]` and so of `i`. -/
theorem t2VRACopyLevRt_of_2 {M : Mat} (h : T2VRACopyLevRt2 M) : T2VRACopyLevRt M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hroot hu hku htr
  by_cases huV : u = ρP.v r
  · left
    refine ⟨?_, fun _ => ?_⟩
    · rw [huV]; exact htr _ (Or.inl rfl)
    · rw [huV]
  · by_cases hg : TRIO.le1 (G2 M r L (n - 1)) r i ∧ u = σ.v (r + L)
    · right; right
      exact ⟨hg.1, hg.2, htr _ (Or.inl rfl)⟩
    · left
      obtain ⟨hp, hle⟩ := h r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi
        u hroot hu hku htr huV (fun hgi huV' => hg ⟨hgi, huV'⟩)
      exact ⟨htr u (Or.inr hp), hle⟩

/-- The residual `T2VRACopyLevRt` of `hLev3_of_rt` from `T2VRACopyLevRt2`. -/
theorem hRt_of_2 (h : T2AtV3 (fun M _ => T2VRACopyLevRt2 M)) : T2AtV3 (fun M _ => T2VRACopyLevRt M) :=
  fun M ρ rk C hz h2 => t2VRACopyLevRt_of_2 (h M ρ rk C hz h2)

/-- **Every standard matrix has `Inv3V3`** from the hypotheses `hDI`, `hF`, `hAbsU`, `hSeeds`, `hQR`, `hQN`, `hBXU2`,
`hSib3`, `hVF21`, `hK6`, `hC2R4`, `hQNd` of `translation_order_res30`, the second field of `hAGP` at the rewriting frames
(`KG2T`), and the leaves `FDInLow2`, `T2VRACDomT`, `T2VRASeedCLast2`, `T2VRACopyLevRt2`, `T2VRACopyLevU`. -/
theorem inv3V3_resCpF8 (hDI : HDropInputsV3) (hF : HFrameV3)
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
    (hRt2 : T2AtV3 (fun M _ => T2VRACopyLevRt2 M))
    (hU : T2AtV3 (fun M _ => T2VRACopyLevU M)) :
    ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk :=
  inv3V3_resCpF7 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hQNd hDom hLast2 hKG hLow
    (hLev3_of_rt (hRt_of_2 hRt2) hU)

#print axioms trig_sh_back
#print axioms copyFrame_trig_back
#print axioms pathLv_copy
#print axioms copyPar_step
#print axioms t2VRACopyLev3_of_rt
#print axioms hLev3_of_rt
#print axioms t2VRACopyLevRt_of_2
#print axioms hRt_of_2
#print axioms inv3V3_resCpF8

end Ytosk.ACpF
