/-
**V3AC2QCutB (2026-11-16): case C2, the first field of `C2QCutA` from the sibling hypothesis.**

`C2QCutA` (`V3AC2QCutA.lean`) has two fields: the low part of the state `X_M` of `r` in `M` at `Ω_{s′+1}` is `0`
(`s′ = qnS = v_N(q)`), and the cut `CutAN s′ (v_M(q)) X_M X′`.

The first field follows from the hypothesis `hSib3 : HSibColV3` of `translation_order_res30` (same-column adjacent
siblings: the later one has the smaller `v`):
- `c₀`, the last counted child of `r` in `M`, and `q` have the same column: both are children of `r`, row 1 rises
  by at most one from the parent (`R1S`), row 1 of `q` is that of `x`, which is larger than row 1 of `r`, and
  siblings do not increase (`SibDec`);
- the children of `r` between `c₀` and `q` have this column too, so `v_M(q) ≤ v_M(c₀)` (`sibColW_far`, along the
  adjacent pairs);
- `s′ < v_M(q)` (`qn_vqlt`), so `s′ < v_M(c₀)`; every summand of `X_M` is at least `o_M(c₀) = ψ_{v_M(c₀)}(y)`
  (`spArg_summands_ge`), which is `≥ Ω_{s′+1}`.

So with `hSib3` the residual is the cut alone:
- `C2QCutB`: `CutAN s′ (v_M(q)) X_M X′`;
- `c2QCutA_of_B`: `C2QCutA` from `C2QCutB` and `HSibColV3`.

Entry points (the types of the hypotheses of `translation_order_res30`):
- `hC2R4_of_cutB`: `hC2R4` from `C2QCutB` alone (the first field is not needed for the root relation);
- `hC2r_QPF_of_below_cutB`, `hC2r_QVF_of_below_cutB`: the fields `C2r` from `hBXU2`, `hSib3` and `C2QCutB`;
- `hVF21_of_below_cutB`: `hVF21` from its two other fields, `hBXU2`, `hSib3` and `C2QCutB`.
-/
import Ytosk.V3AC2QCutA

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-! ## Same-column siblings -/

theorem colLe_antisymm {a b : Nat × Nat × Nat} (h1 : colLe a b) (h2 : colLe b a) : a = b := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  unfold colLe at h1 h2
  simp only at h1 h2
  have h : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- **Same-column siblings, not necessarily adjacent**: the later one has the smaller `v`.  The siblings between
them have the same column (`SibDec`), so the adjacent comparisons `SibColW` chain. -/
theorem sibColW_far {N : Mat} {τ : Valn} (hW : SibColW N τ) (hSD : SibDec N) {p : Nat} :
    ∀ d u w, w - u ≤ d → u ∈ children N p → w ∈ children N p → u < w → col N u = col N w →
      τ.v w ≤ τ.v u := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro u w hd hu hw huw hcol
    by_cases hadj : ∀ e ∈ children N p, u < e → w ≤ e
    · exact hW p u w hu hw huw hadj hcol
    · have hex : ∃ e ∈ children N p, u < e ∧ e < w := by
        by_contra hne
        exact hadj (fun e he hue => by
          by_contra hlt
          exact hne ⟨e, he, hue, by omega⟩)
      obtain ⟨e, he, hue, hew⟩ := hex
      have h1 := sib_le_lt hSD hu he hue
      have h2 := sib_le_lt hSD he hw hew
      have hce : col N e = col N u := colLe_antisymm h1 (by rw [hcol]; exact h2)
      have hA := ih (e - u) (by omega) u e (le_refl _) hu he hue hce.symm
      have hB := ih (w - e) (by omega) e w (le_refl _) he hw hew (by rw [hce, hcol])
      exact le_trans hB hA

#print axioms colLe_antisymm
#print axioms sibColW_far

/-! ## The low part of `X_M` -/

/-- **The low part of the state of `r` in `M` at `Ω_{s′+1}` is `0`** (case C: `q = P_0(x) ≠ r` is not the last
counted child of `r`), from the sibling hypothesis `HSibColV3`. -/
theorem c2_lo_zero {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) :
    (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).2 = z := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨Txb, -, -, -, hclne⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  have hxb : col M (r + L) = bump M q := by rwa [show r + (q - r) = q by omega] at Txb
  -- the last counted child `c₀`
  obtain ⟨Lc0, c0, hT⟩ : ∃ Lc0 c0, CL M r = Lc0 ++ [c0] :=
    ⟨(CL M r).dropLast, (CL M r).getLast hclne, (List.dropLast_append_getLast hclne).symm⟩
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hpc0 : par M 0 c0 = some r := (mem_children_iff.mp hc0c).2
  have hc0M : c0 < M.length := (mem_children hc0c).2
  have hc0q : c0 ≠ q := fun e => hncl ⟨Lc0, by rw [← e]; exact hT⟩
  have hxr : r + L ∉ children M r := by
    intro hc
    have hp := (mem_children_iff.mp hc).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdM := (mem_children hd).2
    have hdx : d ≠ r + L := fun heq => hxr (heq ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2' := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  have hc0ltq : c0 < q := lt_of_le_of_ne (hmax c0 hc0c) hc0q
  have hqc : q ∈ children M r := mem_children_iff.mpr ⟨by omega, hpq⟩
  -- `c₀` and `q` have the same column
  have hle := sib_le_lt I.sd hc0c hqc hc0ltq
  obtain ⟨he2r, h1lt⟩ := par2_facts I.z2 (show r + L < M.length by omega) hr
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have he2q : entry M 2 q = 1 := I.be q (r + L) hxq hxb
  have he1x : entry M 1 (r + L) = entry M 1 q :=
    e1_of_col (show col M (r + L) = (entry M 0 q + 1, entry M 1 q, 1) from hxb)
  have he0q := I.r0p q r hpq
  have he0c := I.r0p c0 r hpc0
  have h1c0 : entry M 1 c0 ≤ entry M 1 r + 1 := hX.r1s c0 r hpc0
  have h2c0 := I.z2 c0
  have hcol : col M c0 = col M q := by
    have a0 : entry M 0 q = (col M q).1 := rfl
    have a1 : entry M 1 q = (col M q).2.1 := rfl
    have a2 : entry M 2 q = (col M q).2.2 := rfl
    have b0 : entry M 0 c0 = (col M c0).1 := rfl
    have b1 : entry M 1 c0 = (col M c0).2.1 := rfl
    have b2 : entry M 2 c0 = (col M c0).2.2 := rfl
    unfold colLe at hle
    have h : (col M c0).1 = (col M q).1 ∧ (col M c0).2.1 = (col M q).2.1 ∧
        (col M c0).2.2 = (col M q).2.2 := by omega
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  -- `v_M(q) ≤ v_M(c₀)` and `s′ < v_M(c₀)`
  have hW : SibColW M ρ := sibColW_of_U hX I.cons I.good
    (sibColU_of_3 hM hS I.cons I.rank I.good (hSib3 M ρ rk hM hS I.cons I.rank I.good))
  have hvle : ρ.v q ≤ ρ.v c0 := sibColW_far hW I.sd (q - c0) c0 q (le_refl _) hc0c hqc hc0ltq hcol
  have hslt : qnS M ρ r L q < ρ.v c0 := lt_of_lt_of_le (qn_vqlt hM hS I hlen hr hq hqr) hvle
  -- every summand of `X_M` is at least `o_M(c₀)`
  obtain ⟨y, hy⟩ := o_form I.cons I.good hc0M
  obtain ⟨hsM, hpM⟩ := cl_vals I.cons I.good hrM
  have hLs := sumN_dec ((CL M r).map ρ.o) hsM hpM
  have hge : ∀ t ∈ (CL M r).map ρ.o, psi (ρ.v c0) y z ≤ t := by
    intro t ht
    rw [hT, List.map_append, List.map_singleton] at ht hpM
    rcases List.mem_append.mp ht with ht | ht
    · rw [← hy]; exact (List.pairwise_append.mp hpM).2.2 t ht _ (by simp)
    · simp at ht; rw [ht, hy]
  have hsum : ∀ t ∈ summands (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))), psi (ρ.v c0) y z ≤ t := by
    apply spArg_summands_ge ⟨_, _, rfl⟩ (sumN ((CL M r).map ρ.o)) z hLs.1
    · rw [hLs.2]; exact hge
    · simp [summands]
  apply split_snd_z_of_ge
  intro t ht hlt
  have h2' : psi (ρ.v c0) y z < psi (succ (qnS M ρ r L q)) z z := lt_of_le_of_lt (hsum t ht) hlt
  rcases psi_lt_psi_z_iff.mp h2' with h | ⟨-, h⟩
  · exact absurd (lt_succ_iff.mp h) (not_le.mpr hslt)
  · exact not_lt_z _ h

#print axioms c2_lo_zero

/-! ## The residual: the cut alone -/

/-- **Residual (C2): the state before `q` in `M[n]` is the state of `r` in `M` with the subterm at the subscript
`v_M(q)` replaced by `Ω_{s′}`**: `CutAN s′ (v_M(q)) X_M X′` (`X′` the state after the counted children `CL M r`
with their values in `M[n]`, `X_M` the state with their values in `M`, `s′ = qnS = v_N(q)`). -/
def C2QCutB (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    CutAN (qnS M ρ r L q) (ρ.v q) (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)))
      (spArg (ρ.v r) z (sumN ((CL M r).map σ.o)))

/-- **`C2QCutA` from `C2QCutB`** and the sibling hypothesis `HSibColV3`. -/
theorem c2QCutA_of_B {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (hSib3 : HSibColV3)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hCb : C2QCutB M ρ r L q) : C2QCutA M ρ r L q :=
  fun n hn σ hCN hGN => ⟨c2_lo_zero C hSib3 hlen hr hq hqr hncl, hCb n hn σ hCN hGN⟩

/-- **The root relation `T2C2RootRel4` from `C2QCutB`** (the first field of `C2QCutA` is not needed for it):
`v_N(q) ⊴ v_M(q)` (`qnS_lhdE`) and `lhd_of_cutLN`. -/
theorem t2C2RootRel4_of_cutB {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hCb : C2QCutB M ρ r L q) : T2C2RootRel4 M ρ r L q := by
  intro n hn σ hCN hGN
  have hc := cutLN_of_cutAN (qnS_lhdE C.std C.ne (coreW C.S C.I) hlen hr hq hqr) (hCb n hn σ hCN hGN)
  by_cases hne : spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) = spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))
  · exact Or.inl hne
  · exact Or.inr (lhd_of_cutLN hc hne)

#print axioms c2QCutA_of_B
#print axioms t2C2RootRel4_of_cutB

/-! ## Entry points -/

/-- **`C2QCutA` at every C2 configuration** from `hSib3` and the residual `C2QCutB`. -/
theorem hA_of_B (hSib3 : HSibColV3) (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) :
    T2AtV3 (fun M ρ => C2At C2QCutA M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QCutA_of_B C hSib3 hlen hr hq hqr hncl (hCb M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The hypothesis `hC2R4`** of `translation_order_res30` from the residual `C2QCutB` alone. -/
theorem hC2R4_of_cutB (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    t2C2RootRel4_of_cutB C hlen hr hq hqr (hCb M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from `hBXU2`, `hSib3` and the residual `C2QCutB`. -/
theorem hC2r_QPF_of_below_cutB (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_below_cutA hBXU2 (hA_of_B hSib3 hCb)

/-- **The field `C2r` of `SeedVFResV3R21`** from `hBXU2`, `hSib3` and the residual `C2QCutB`. -/
theorem hC2r_QVF_of_below_cutB (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_below_cutA hBXU2 (hA_of_B hSib3 hCb)

/-- **The hypothesis `hVF21`** from its two other fields, `hBXU2`, `hSib3` and the residual `C2QCutB`. -/
theorem hVF21_of_below_cutB (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ)) (hSib3 : HSibColV3)
    (hCb : T2AtV3 (fun M ρ => C2At C2QCutB M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below_cutA hBXU2 (hA_of_B hSib3 hCb) hqr hqn

#print axioms hA_of_B
#print axioms hC2R4_of_cutB
#print axioms hC2r_QPF_of_below_cutB
#print axioms hC2r_QVF_of_below_cutB
#print axioms hVF21_of_below_cutB

end Ytosk.AC2
