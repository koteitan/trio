import Ytosk.V3C1Strong

/-!
# V3C1ArgZ4 — the level field of the C1 chain narrowed to `P_1(b)`

`ArgChZ4` is `ArgChZ2` (`V3C1Strong.lean`) with the level field of `nn` (`c = P_1(b)`, or row 2 of `b` is `0` and
`v(k) ≤ v(c)` if `b` upgrades to `k`) replaced by a statement about the shape of `M` alone: `c = P_1(b)`, or row 2 of
`b` is `0` and `P_1(b) = r`. All three chains allow `v_T(b) = v_M(b)` as a first alternative: the field is used only
to get `v(c) < v_T(b) ⟺ v(c) < v_M(b)` (`argY3_of_Z`).

The values come back (`argZ2_of_Z4`, `c1ArgChZ2_of_Z4`):
- along the chain `v` does not decrease: a frame that rewrites has `Ω_{v(c)} < o(b)`, so `v(c) ≤ v(b)` (`v_le_of_trig`);
  so `v(c₀) ≤ v(c)` at every frame below `c₀`, the last counted child of `r`;
- a column `b` below `c₀` with `P_1(b) = r` upgrades only to `c₀` or to a later child `k ≤ q` of `r`
  (`c1_upg_target`: the target has row 0 `e0 r + 1`);
- every child of `r` up to `q` has the column of `q` (`c1_child_col`: `q` is an upgrade target with `P_1(q) = r`, so
  its column `(e0 r + 1, e1 r + 1, 1)` is the largest a child of `r` can have, and siblings do not increase), so
  `v(k) ≤ v(c₀)` by the sibling fact `HSibColV3` (`sibColU_of_3`, `sibColW_of_U`, `sibColW_far`), a hypothesis the
  top theorems already take.

Top theorems `translation_order_res84`, `translation_surj_res94`.
-/

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- A frame that rewrites does not lower the subscript: `Ω_a < ψ_s(y)` gives `a ≤ s`. -/
theorem v_le_of_trig {a B s y : T} (h : ChTrig a B s y) : a ≤ s := by
  have h2 : psi a z z < psi s y z := h.2
  rcases psi_lt_psi_z_iff.mp h2 with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- **In case C1 every child of `r` up to `q` has the column of `q`.** `q` is not counted at `r` and is not a bump
child of `r` (`t2_qn_struct`), so some `n` upgrades to `q` (`Counted`); then `P_1(q) = r` (row 0 of `P_1(q)` is
that of `r`), so `col q = (e0 r + 1, e1 r + 1, 1)`, the largest column of a child of `r`, and siblings do not
increase (`t_child_col`). -/
theorem c1_child_col {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    ∀ d ∈ children M r, d ≤ q → col M d = col M q := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS0
  have hpq0 : par M 0 q = some r := par0_q_t2 hM hS0 I hlen hr hq hqr
  have hnq : ¬ Counted M r q := c1_q_uncounted hlen hq hqr hpq0 hncl
  have hrq0 : r < q := par_lt M 0 _ _ hpq0
  obtain ⟨qp, rfl⟩ : ∃ qp, q = r + qp := ⟨q - r, by omega⟩
  have hqp : 0 < qp := by omega
  obtain ⟨-, Tqb, -, -, -⟩ := t2_qn_struct hX hJ hlen hr hq hqp hpq0
  have hup : isUpg M (r + qp) = true := by
    by_contra hn
    exact hnq ⟨Tqb, fun h => hn h.1⟩
  obtain ⟨n, -, hn⟩ := List.any_eq_true.mp hup
  have hn' : upg M n = some (r + qp) := by simpa using hn
  obtain ⟨m, -, hm1, hcol, -⟩ := upg_spec hn'
  obtain ⟨hAm, hmq, he1m, -⟩ := par1_facts hm1
  have h0q := e0_of_col hcol
  have h2q := e2_of_col hcol
  have h0r := hX.r0p _ _ hpq0
  have hmr : m = r := by
    cases hAm with
    | refl => omega
    | step hp hA =>
      have hb := Option.some.inj (hpq0.symm.trans hp)
      subst hb
      by_contra hne
      have hlt : m < r := lt_of_le_of_ne hA.le hne
      have := anc0_interval hA r hlt (le_refl _)
      omega
  subst m
  have hz := hX.z2 (r + qp)
  have hqx : r + qp < r + L := par_lt M 0 _ _ hq
  intro d hd hdq
  exact t_child_col hX hpq0 (by omega) (by omega) he1m hd hdq

/-- Row 0 of a child: a row-0 descendant `k` of `r` whose row-0 parent lies below `r` and with `e0 k = e0 r + 1` is a
child of `r`. -/
theorem par0_eq_of_anc {M : Mat} (hX : SInvX M) {r k p : Nat} (hp : par M 0 k = some p) (hA : Anc0 M r p)
    (h0 : entry M 0 k = entry M 0 r + 1) : p = r := by
  have h0p := hX.r0p _ _ hp
  by_contra hne
  have hlt : r < p := lt_of_le_of_ne hA.le (Ne.symm hne)
  have := anc0_interval hA p hlt (le_refl _)
  omega

/-- **The upgrade targets below `c₀`.** In case C1, a column `b` at or below a child `c₀` of `r` with `P_1(b) = r`
upgrades only to `c₀` or to a later child of `r` up to `q`: the target has row 0 `e0 r + 1` (`upg_spec`), so it is a
child of `r`; an ancestor of `b` with that row 0 is `c₀`, and `b + 1` lies before the end of the subtree of `q`. -/
theorem c1_upg_target {M : Mat} (hX : SInvX M) {r L q c0 b k : Nat} (hlen : r + L + 1 = M.length)
    (hq : par M 0 (r + L) = some q) (hpq0 : par M 0 q = some r) (hc0 : c0 ∈ children M r)
    (hAb : Anc0 M c0 b) (hp1 : par M 1 b = some r) (hu : upg M b = some k) :
    k = c0 ∨ (k ∈ children M r ∧ c0 < k ∧ k ≤ q) := by
  obtain ⟨m, hm1b, hm1k, hcolk, hkk⟩ := upg_spec hu
  have hmr : m = r := Option.some.inj (hm1b.symm.trans hp1)
  subst m
  have h0k := e0_of_col hcolk
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0).2
  have h0c0 := hX.r0p _ _ hpc0
  rcases hkk with hk | ⟨hAkb, -⟩
  · obtain ⟨hArk, hrk, -, -⟩ := par1_facts hm1k
    have hkM : k < M.length := by have := upg_lt_len hu; omega
    have hpk : par M 0 k = some r := by
      cases hArk with
      | refl => omega
      | step hp hA =>
        have := par0_eq_of_anc hX hp hA h0k
        rw [this] at hp
        exact hp
    have hkch : k ∈ children M r := mem_children_iff.mpr ⟨hkM, hpk⟩
    have hc0b := hAb.le
    refine Or.inr ⟨hkch, by omega, ?_⟩
    by_contra hkq
    have hAqx : Anc0 M q (r + L) := Anc0.step hq (Anc0.refl q)
    have hi := anc0_interval hAqx k (by omega) (by omega)
    have h0q := hX.r0p _ _ hpq0
    omega
  · left
    rcases anc0_total hAb hAkb with hA | hA
    · rcases Nat.eq_or_lt_of_le hA.le with e | hlt
      · exact e.symm
      · have := anc0_interval hA k hlt (le_refl _); omega
    · rcases Nat.eq_or_lt_of_le hA.le with e | hlt
      · exact e
      · have := anc0_interval hA c0 hlt (le_refl _); omega

/-- **The chain of frames below `r`** with the level field of `nn` narrowed to `P_1(b)`: `v_T(b) = v_M(b)`, or
`c = P_1(b)`, or row 2 of `b` is `0` and `P_1(b) = r`. -/
inductive ArgChZ4 (N M : Mat) (τ ρ : Valn) (r : Nat) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ4 N M τ ρ r c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (τ.v b = ρ.v b ∨ par M 1 b = some c ∨ (entry M 2 b = 0 ∧ par M 1 b = some r)) → ArgChZ4 N M τ ρ r c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ4 N M τ ρ r b → ArgChZ4 N M τ ρ r c

/-- **`ArgChZ2` from `ArgChZ4`**, given that every upgrade target of a column at or below `c₀` with `P_1 = r` has
`v ≤ v(c₀)`; along the chain `c = r` or `c` lies at or below `c₀` with `v(c₀) ≤ v(c)` (`v_le_of_trig`). -/
theorem argZ2_of_Z4 {N M : Mat} {τ ρ : Valn} {r c0 : Nat} {Lc : List Nat} (hcl : CL M r = Lc ++ [c0])
    (H : ∀ b k, Anc0 M c0 b → par M 1 b = some r → upg M b = some k → ρ.v k ≤ ρ.v c0) :
    ∀ {c : Nat}, ArgChZ4 N M τ ρ r c → (c = r ∨ (Anc0 M c0 c ∧ ρ.v c0 ≤ ρ.v c)) → ArgChZ2 N M τ ρ c := by
  intro c h
  induction h with
  | nil h => intro _; exact ArgChZ2.nil h
  | @nn c b pre hM' hn hlev =>
    intro hI
    refine ArgChZ2.nn hM' hn ?_
    rcases hlev with h | h | ⟨he2, hp1⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    rcases hI with hcr | ⟨hAc, hvc⟩
    · exact Or.inr (Or.inl (hcr ▸ hp1))
    have hbc : par M 0 b = some c :=
      (mem_children_iff.mp (cl_mem_children (show b ∈ CL M c by rw [hM']; simp))).2
    exact Or.inr (Or.inr ⟨he2, fun k hu => le_trans (H b k (Anc0.step hbc hAc) hp1 hu) hvc⟩)
  | @tt c b pre hM' ht hF3 _ ih =>
    intro hI
    have hbc : par M 0 b = some c :=
      (mem_children_iff.mp (cl_mem_children (show b ∈ CL M c by rw [hM']; simp))).2
    refine ArgChZ2.tt hM' ht hF3 (ih ?_)
    rcases hI with hcr | ⟨hAc, hvc⟩
    · subst hcr
      have h := hM'.symm.trans hcl
      have hb : b = c0 := by
        have := congrArg List.getLast? h
        simpa using this
      subst hb
      exact Or.inr ⟨Anc0.refl _, le_refl _⟩
    · exact Or.inr ⟨Anc0.step hbc hAc, le_trans hvc (v_le_of_trig ht)⟩

/-- **Residual (t2, C1):** the chain `ArgChZ4` from `r`. -/
def C1ArgChZ4 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChZ4 (M.take (r + L)) M τ ρ r r

/-- **`C1ArgChZ2` from `C1ArgChZ4` and `HSibColV3`.** The upgrade targets are `c₀` or later children of `r` up to
`q` (`c1_upg_target`); they have the column of `c₀` (`c1_child_col`), so `v ≤ v(c₀)` (`sibColW_far`). -/
theorem c1ArgChZ2_of_Z4 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib : HSibColV3)
    (h : C1ArgChZ4 M ρ) : C1ArgChZ2 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  have hZ := h r L hlen hr q hq hqr hncl hun τ hτ
  by_cases hnil : CL M r = []
  · exact ArgChZ2.nil hnil
  obtain ⟨Lc, c0, hcl⟩ : ∃ Lc c0, CL M r = Lc ++ [c0] :=
    ⟨(CL M r).dropLast, (CL M r).getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
  have I := coreW C.S C.I
  have hX := (sInvXJ_std C.std C.ne).1
  have hpq0 : par M 0 q = some r := par0_q_t2 C.std C.ne I hlen hr hq hqr
  have hc0m : c0 ∈ CL M r := by rw [hcl]; simp
  have hc0ch : c0 ∈ children M r := cl_mem_children hc0m
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0ch).2
  have hqch : q ∈ children M r := mem_children_iff.mpr ⟨by have := par_lt M 0 _ _ hq; omega, hpq0⟩
  have hc0q' : c0 ≠ q := fun e => hncl ⟨Lc, by rw [hcl, e]⟩
  have hc0l : c0 < M.length := (mem_children hc0ch).2
  have hc0q : c0 < q := by
    rcases Nat.lt_or_ge c0 q with h' | h'
    · exact h'
    · exfalso
      have hlt : q < c0 := lt_of_le_of_ne h' (Ne.symm hc0q')
      have hAqx : Anc0 M q (r + L) := Anc0.step hq (Anc0.refl q)
      have hi := anc0_interval hAqx c0 hlt (by omega)
      have h1 := I.r0p c0 r hpc0
      have h2 := I.r0p q r hpq0
      omega
  have hU := sibColU_of_3 C.std C.ne I.cons I.rank I.good (hSib M ρ rk C.std C.ne I.cons I.rank I.good)
  have hW := sibColW_of_U hX I.cons I.good hU
  have hcc := c1_child_col C.std C.ne I hlen hr hq hqr hncl
  have H : ∀ b k, Anc0 M c0 b → par M 1 b = some r → upg M b = some k → ρ.v k ≤ ρ.v c0 := by
    intro b k hAb hp1 hu
    rcases c1_upg_target hX hlen hq hpq0 hc0ch hAb hp1 hu with rfl | ⟨hk, h1, h2⟩
    · exact le_refl _
    · exact AC2.sibColW_far hW I.sd (k - c0) c0 k (le_refl _) hc0ch hk h1
        ((hcc c0 hc0ch hc0q.le).trans (hcc k hk h2).symm)
  exact argZ2_of_Z4 hcl H hZ (Or.inl rfl)

/-- **In case C1 the column `q − 1` upgrades to `q`.** `q` is not counted and not a bump child of `r`, so some `n`
upgrades to `q`; `q` is topped (its last child `x` is a bump child), so `n = q − 1` (`UAT`). Then `P_1(q − 1) = r`
(as in `c1_child_col`) and row 2 of `q − 1` is `0` (an upgrade source has row 2 `≠ 1`). -/
theorem c1_qm1 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    upg M (q - 1) = some q ∧ par M 1 (q - 1) = some r ∧ entry M 2 (q - 1) = 0 := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS0
  have hpq0 : par M 0 q = some r := par0_q_t2 hM hS0 I hlen hr hq hqr
  have hnq : ¬ Counted M r q := c1_q_uncounted hlen hq hqr hpq0 hncl
  have hrq0 : r < q := par_lt M 0 _ _ hpq0
  obtain ⟨qp, rfl⟩ : ∃ qp, q = r + qp := ⟨q - r, by omega⟩
  have hqp : 0 < qp := by omega
  obtain ⟨Txb, Tqb, -, -, -⟩ := t2_qn_struct hX hJ hlen hr hq hqp hpq0
  have hUT : isUpg M (r + qp) = true ∧ topped M (r + qp) = true := by
    by_contra hn
    exact hnq ⟨Tqb, hn⟩
  obtain ⟨n, -, hn⟩ := List.any_eq_true.mp hUT.1
  have hn' : upg M n = some (r + qp) := by simpa using hn
  have hnq1 : r + qp = n + 1 := by
    by_contra hne
    have := I.uat n (r + qp) hn' hne
    rw [this] at hUT; exact absurd hUT.2 (by simp)
  have hn1 : n = r + qp - 1 := by omega
  subst hn1
  obtain ⟨m, hm1n, hm1q, hcol, -⟩ := upg_spec hn'
  obtain ⟨hAm, hmq, -, -⟩ := par1_facts hm1q
  have h0q := e0_of_col hcol
  have h0r := hX.r0p _ _ hpq0
  have hmr : m = r := by
    cases hAm with
    | refl => omega
    | step hp hA =>
      have hb := Option.some.inj (hpq0.symm.trans hp)
      subst hb
      by_contra hne
      have hlt : m < r := lt_of_le_of_ne hA.le hne
      have := anc0_interval hA r hlt (le_refl _)
      omega
  subst m
  refine ⟨hn', hm1n, ?_⟩
  have h1 : entry M 2 (r + qp - 1) ≠ 1 := by
    intro he
    have h := hn'
    unfold upg at h
    rw [if_pos (Or.inr (Or.inl he))] at h
    cases h
  have h2 := hX.z2 (r + qp - 1)
  omega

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
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ4 : T2AtV3 (fun M ρ => ACpF.C1ArgChZ4 M ρ))
    (hAbsC1 : T2AtV3 (fun M ρ => ACpF.C1AbsW M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ4 hAbsC1 hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ4`** (2026-12-11): `translation_order_res83` with the level field narrowed to
`P_1(b)` (`c1ArgChZ2_of_Z4`, which reads `HSibColV3`). -/
theorem translation_order_res84
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res83 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z4 C hSib3 (hChZ4 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res94
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res93 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChZ2_of_Z4 C hSib3 (hChZ4 M ρ rk C hz h2))
    hAbsC1 hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.translation_order_res84
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res94
