/-
**frame-holds (agents/std-has-inv/frame-holds/frame-qn): the case `W = Ω_{μ+1}` of `AbsDSX` and `AbsUS` at a step, from a domination of components.**

At a step of the induction (`StepCtx3 M ρ rk`), frame `t = 1`, `q ≠ r`, the seed is `ψ_μ(σ)` in standard form
(`seed_form_of_ctx`: `seed_arg_ge` and the drop relations). `HoleDomU`, `HoleDomB`: for a `v` call `i` of `D` whose
absorbing term (the last summand of the value it upgrades to, resp. its bump term) is the hole `Ω_{μ+1}`, and a
summand `ψ_μ(c)` of `v(P_1 i)`, the argument `c` is at most a component of `σ` at the level `μ`. Then every
summand of `v(P_1 i)` below `Ω_{μ+1}` is below the seed (`lt_seed_of_dom`), which is the conclusion of `AbsUS` and
of `AbsDSX` at these calls (`absUS_hole_of_dom`, `absDSX_hole_of_dom`).
The premise without the restriction to these calls is false on standard matrices (measured).
-/
import Ytosk.V3AFrTerm

namespace Ytosk.AFr
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfQnE2 Ytosk.V3Main

/-- **The seed at a step**: `ψ_μ(σ)` in standard form. -/
theorem seed_form_of_ctx {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r : Nat} {μ b : T}
    (h1 : par M 1 (M.length - 1) = some r) (h0 : par M 0 (M.length - 1) ≠ some r)
    (_h2 : entry M 2 (M.length - 1) = 0) (hro : ρ.o r = psi μ b z) :
    ∃ σ, (drop1 M (M.length - 1) rk).o r = psi μ σ z ∧ isOT (psi μ σ z) = true := by
  have S := C.S
  have I := C.I
  have hrx : r < M.length - 1 := par_lt M 1 _ r h1
  obtain ⟨L, hL⟩ : ∃ L, M.length - 1 = r + L := ⟨M.length - 1 - r, by omega⟩
  rw [hL] at h1 h0 ⊢
  have hlen : r + L + 1 = M.length := by omega
  have hrM : r < M.length := by omega
  have hrx' : r < r + L := by omega
  have hdrop : ∀ i, i < r + L → PO ρ (drop1 M (r + L) rk) i ∧ PV2 M ρ (drop1 M (r + L) rk) i := by
    have h := (C.drop (show 2 ≤ M.length from by omega)).1
    rwa [show M.length - 1 = r + L from by omega] at h
  have hA : Anc0 M r (r + L) := anc0_of_par M 1 r (r + L) h1
  have hcnt := hcnt_t1 hlen S.r0p S.z2 S.sibDec S.z1c S.uat
  have hRk1 : Rk (M.take (r + L)) rk := rk_take (by omega) I.rank hcnt
  have hC1 : Cons (M.take (r + L)) (drop1 M (r + L) rk) := cons_of_rk hRk1
  have hpath := hpath_of_par1 h1 hA (by omega)
  have hv1r : (drop1 M (r + L) rk).v r = ρ.v r :=
    base_v_r hlen S.r0p S.z2 S.sibDec S.z1c S.uat S.uab I.cons I.good hC1 hRk1 hA (by omega) h0 hpath
  have hvr : ρ.v r = μ := by
    obtain ⟨y0, hy0⟩ := o_psi_sub I.cons hrM
    rw [hro] at hy0; simp only [psi.injEq] at hy0
    rw [hy0.1, sf_ot (I.good.ot_v r hrM)]
  have hotv : ∀ i, i < r + L → isOT ((drop1 M (r + L) rk).v i) = true := fun i hi => (hdrop i hi).2.2
  have hoto : ∀ i, i < r + L → isOT ((drop1 M (r + L) rk).o i) = true := fun i hi => (hdrop i hi).1.2.1
  obtain ⟨σ, hs, _, _⟩ := seed_arg_ge hlen S.r0p S.z2 S.sibDec S.z1c S.uab h1 h0 hC1 hRk1 hotv hoto
    (by rw [hv1r, hvr])
  exact ⟨σ, hs, by rw [← hs]; exact hoto r hrx'⟩

/-- **The domination premise at an upgrade call whose absorbing term is the hole**: the argument of a summand
`ψ_μ(c)` of `v(P_1 i)` is at most a component of `σ` at the level `μ`, where the seed is `ψ_μ(σ)`. -/
def HoleDomU (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ σ, (drop1 M (M.length - 1) rk).o r = psi μ σ z →
    ∀ i k, i < M.length - 1 → DepX M (M.length - 1) false i → upg M i = some k →
      last (ρ.v k) = psi (succ μ) z z →
      ∀ c, psi μ c z ∈ summands (vOpt ρ (par M 1 i)) → ∃ g ∈ comps μ σ, c ≤ g

/-- **The domination premise at a bump call whose bump term is the hole.** -/
def HoleDomB (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ σ, (drop1 M (M.length - 1) rk).o r = psi μ σ z →
    ∀ i, i < M.length - 1 → DepX M (M.length - 1) false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      bumpW M ρ i = psi (succ μ) z z →
      ∀ c, psi μ c z ∈ summands (vOpt ρ (par M 1 i)) → ∃ g ∈ comps μ σ, c ≤ g

/-- **`AbsUS` when the absorbing term is the hole `Ω_{μ+1}`**, at a step, from `HoleDomU`. -/
theorem absUS_hole_of_dom {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hD : HoleDomU M ρ rk) :
    ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
      entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
      ∀ i k, i < M.length - 1 → DepX M (M.length - 1) false i → upg M i = some k →
      last (ρ.v k) = psi (succ μ) z z →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), q < last (ρ.v k) →
        q < fsD (last (ρ.v k)) ((drop1 M (M.length - 1) rk).o r) := by
  intro r μ b h1 h0 h2 hro i k hi hd hu hW q hq hlt
  obtain ⟨σ, hs, hot⟩ := seed_form_of_ctx C h1 h0 h2 hro
  obtain ⟨a, c, rfl⟩ := mem_summands hq
  have hW' := hW
  rw [hW] at hlt ⊢
  rw [hs]
  refine lt_fsD_hole_of_dom hot hlt (fun ha => ?_)
  subst ha
  exact hD r a b h1 h0 h2 hro σ hs i k hi hd hu hW' c hq

/-- **`AbsDSX` when the bump term is the hole `Ω_{μ+1}`**, at a step, from `HoleDomB` (the first disjunct). -/
theorem absDSX_hole_of_dom {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hD : HoleDomB M ρ rk) :
    ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
      entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
      ∀ i, i < M.length - 1 → DepX M (M.length - 1) false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      bumpW M ρ i = psi (succ μ) z z →
      ∀ q ∈ summands (vOpt ρ (par M 1 i)), q < bumpW M ρ i →
        q < fsD (bumpW M ρ i) ((drop1 M (M.length - 1) rk).o r) := by
  intro r μ b h1 h0 h2 hro i hi hd he1 he2 hW q hq hlt
  obtain ⟨σ, hs, hot⟩ := seed_form_of_ctx C h1 h0 h2 hro
  obtain ⟨a, c, rfl⟩ := mem_summands hq
  have hW' := hW
  rw [hW] at hlt ⊢
  rw [hs]
  refine lt_fsD_hole_of_dom hot hlt (fun ha => ?_)
  subst ha
  exact hD r a b h1 h0 h2 hro σ hs i hi hd he1 he2 hW' c hq

#print axioms seed_form_of_ctx
#print axioms absUS_hole_of_dom
#print axioms absDSX_hole_of_dom

end Ytosk.AFr
