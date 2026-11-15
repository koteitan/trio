/-
**frame-holds (agents/std-has-inv/frame-holds/frame-qn): the instances of `AbsUS` and `AbsDSX` that are facts about
terms.**

If the absorbing term is `W = ψ_a(b)` with `b ≠ 0` and the summand `q` is below `Ω_a`, then `q < fsD(W, η)` for
every `η`: `fsD` keeps the subscript `a` (`lt_fsD_of_lt_om`). `AbsUSH`, `AbsDSXH` ask the fields only at the other
instances (`W = Ω_a`, or `q` at least `Ω_a`); `absUS_of_H`, `absDSX_of_H` give the fields back.
`hFrameQN_of_H`, `hFrameV3_of_resH`: the residuals of `frame-qn` in this narrower form.
`lt_seed_of_dom`, `lt_fsD_hole_of_dom`: the last step of a comparison with the seed `ψ_μ(σ)` (in standard form): a
term whose argument is at most a component of `σ` at the level `μ` is below the seed.
-/
import Ytosk.V3AFrMain

namespace Ytosk.AFr
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfQnE2

/-- **Below `Ω_a` is below `fsD(ψ_a(b), η)`** when `b ≠ 0`: the fundamental sequence keeps the subscript. -/
theorem lt_fsD_of_lt_om {a b q η : T} (hb : b ≠ z) (hO : OHole (psi a b z)) (hq : q < psi a z z) :
    q < fsD (psi a b z) η := by
  unfold OHole at hO
  rw [if_neg hb] at hO
  by_cases hs : isSucc b = true
  · rw [if_pos hs] at hO; exact absurd hO id
  · unfold fsD
    rw [if_neg hb, if_neg hs]
    split <;> exact lt_of_lt_of_le hq (le_psi_arg (z_le _))

/-- **`AbsUS` at the instances that are not settled by `lt_fsD_of_lt_om`.** -/
def AbsUSH (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ i k, i < M.length - 1 → DepX M (M.length - 1) false i → upg M i = some k →
    OHole (last (ρ.v k)) → holeLev (last (ρ.v k)) = μ →
    ∀ q ∈ summands (vOpt ρ (par M 1 i)), q < last (ρ.v k) →
      (∀ a c, last (ρ.v k) = psi a c z → c ≠ z → ¬ q < psi a z z) →
      q < fsD (last (ρ.v k)) ((drop1 M (M.length - 1) rk).o r)

theorem absUS_of_H {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (h : AbsUSH M ρ rk) : AbsUS M ρ rk := by
  intro r μ b h1 h0 h2 hro i k hi hd hu hO hl q hq hlt
  by_cases hh : ∀ a c, last (ρ.v k) = psi a c z → c ≠ z → ¬ q < psi a z z
  · exact h r μ b h1 h0 h2 hro i k hi hd hu hO hl q hq hlt hh
  · push Not at hh
    obtain ⟨a, c, hW, hc, hqa⟩ := hh
    rw [hW] at hO ⊢
    exact lt_fsD_of_lt_om hc hO hqa

/-- **`AbsDSX` at the instances that are not settled by `lt_fsD_of_lt_om`.** -/
def AbsDSXH (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ i, i < M.length - 1 → DepX M (M.length - 1) false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
    OHole (bumpW M ρ i) → holeLev (bumpW M ρ i) = μ →
    ∀ q ∈ summands (vOpt ρ (par M 1 i)), q < bumpW M ρ i →
      (∀ a c, bumpW M ρ i = psi a c z → c ≠ z → ¬ q < psi a z z) →
      q < fsD (bumpW M ρ i) ((drop1 M (M.length - 1) rk).o r) ∨
      (BadShape1 M i ∧ bumpW M ρ i = ρ.o r)

theorem absDSX_of_H {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (h : AbsDSXH M ρ rk) : AbsDSX M ρ rk := by
  intro r μ b h1 h0 h2 hro i hi hd he1 he2 hO hl q hq hlt
  by_cases hh : ∀ a c, bumpW M ρ i = psi a c z → c ≠ z → ¬ q < psi a z z
  · exact h r μ b h1 h0 h2 hro i hi hd he1 he2 hO hl q hq hlt hh
  · push Not at hh
    obtain ⟨a, c, hW, hc, hqa⟩ := hh
    left
    rw [hW] at hO ⊢
    exact lt_fsD_of_lt_om hc hO hqa

/-- **The fields of the frame `t = 1`, `q ≠ r`, in the narrower form**, at every standard matrix. -/
def HFrameQNH : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ →
    AbsDSXH N σ rk ∧ AbsUSH N σ rk ∧ TPLoSX N σ rk

theorem hFrameQN_of_H (h : HFrameQNH) : HFrameQN := by
  intro N σ rk hN hS hE hC hR hG
  obtain ⟨h1, h2, h3⟩ := h N σ rk hN hS hE hC hR hG
  exact ⟨absDSX_of_H h1, absUS_of_H h2, h3⟩

/-- **`HFrameV3`** from the narrower residuals of the three children. -/
theorem hFrameV3_of_resH (hQ : HFrameQNH) (hL : HFrameLeafPfx) (hU : HFrameUnusedS) : HFrameV3 :=
  hFrameV3_of_res (hFrameQN_of_H hQ) hL hU

/-! ## The last step of the comparison with the seed -/

/-- **Below the seed by a component**: a single term `ψ_a(c)` below `Ω_{μ+1}` is below `ψ_μ(σ)` (in standard form)
when its subscript is below `μ`, or `a = μ` and its argument `c` is at most a component of `σ` at the level `μ`. -/
theorem lt_seed_of_dom {μ σ a c : T} (hot : isOT (psi μ σ z) = true) (hq : psi a c z < psi (succ μ) z z)
    (h : a = μ → ∃ g ∈ comps μ σ, c ≤ g) : psi a c z < psi μ σ z := by
  rw [psi_lt_psi_z_iff] at hq ⊢
  rcases hq with hq | ⟨_, hq⟩
  · rcases (le_iff _ _).mp (lt_succ_iff.mp hq) with h1 | h1
    · exact Or.inl h1
    · obtain ⟨g, hg, hcg⟩ := h h1
      exact Or.inr ⟨h1, lt_of_le_of_lt hcg (comps_lt hot g hg)⟩
  · exact absurd hq (T.not_lt_z _)

/-- The same as the conclusion of `AbsDSX`, `AbsUS` when the absorbing term is the hole `Ω_{μ+1}` itself. -/
theorem lt_fsD_hole_of_dom {μ σ a c : T} (hot : isOT (psi μ σ z) = true) (hq : psi a c z < psi (succ μ) z z)
    (h : a = μ → ∃ g ∈ comps μ σ, c ≤ g) : psi a c z < fsD (psi (succ μ) z z) (psi μ σ z) := by
  rw [fsD_leaf (isSucc_succ μ) (succ_ne_z μ)]
  exact lt_seed_of_dom hot hq h

#print axioms lt_fsD_of_lt_om
#print axioms lt_fsD_hole_of_dom
#print axioms hFrameQN_of_H
#print axioms hFrameV3_of_resH

end Ytosk.AFr
