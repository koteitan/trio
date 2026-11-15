/-
**frame-holds / frame-qn: the three fields of the frame `t = 1`, `q ≠ r` at an index that is a value of `N`.**

The seed `o_{N.take x}(r)` enters `AbsDSX`, `AbsUS`, `TPLoSX` only as the index of `fsD`. `A₀ = fsD (o(r)) 0` is
`o(r)` with its hole filled by `0`: a value of `N` alone. The forms `AbsDSXA`, `AbsUSA`, `TPLoSXA` ask the same
comparisons at the index `A₀`; `fsD_mono_eta` gives the original fields from them and `SeedGeA` (`A₀ ≤ seed`).
-/
import Ytosk.V3AFrTerm

namespace Ytosk.AFr
open T Ytosk Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfQnE2

/-- `AbsDSX` at the index `fsD (o(r)) 0` instead of the seed. -/
def AbsDSXA (M : Mat) (ρ : Valn) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ i, i < M.length - 1 → DepX M (M.length - 1) false i → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
    OHole (bumpW M ρ i) → holeLev (bumpW M ρ i) = μ →
    ∀ q ∈ summands (vOpt ρ (par M 1 i)), q < bumpW M ρ i →
      q < fsD (bumpW M ρ i) (fsD (ρ.o r) z) ∨ (BadShape1 M i ∧ bumpW M ρ i = ρ.o r)

/-- `AbsUS` at the index `fsD (o(r)) 0` instead of the seed. -/
def AbsUSA (M : Mat) (ρ : Valn) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ i k, i < M.length - 1 → DepX M (M.length - 1) false i → upg M i = some k →
    OHole (last (ρ.v k)) → holeLev (last (ρ.v k)) = μ →
    ∀ q ∈ summands (vOpt ρ (par M 1 i)), q < last (ρ.v k) → q < fsD (last (ρ.v k)) (fsD (ρ.o r) z)

/-- `TPLoSX` at the index `fsD (o(r)) 0` instead of the seed. -/
def TPLoSXA (M : Mat) (ρ : Valn) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z →
    ∀ c, c < M.length - 1 → DepX M (M.length - 1) true c →
    ∀ s y, ρ.o c = psi s y z → (split y (psi (succ s) z z)).2 = z →
    ∀ a, last y = psi a z z → isSucc a = false → OHole a → holeLev y = μ →
      ¬ psi (fsD a (fsD (ρ.o r) z)) z z < psi (succ s) z z ∨
      ∃ i m, i < M.length - 1 ∧ DepX M (M.length - 1) false i ∧ BadShape1 M i ∧ par M 0 i = some m ∧
        Anc0 M c m ∧ a = bumpW M ρ i ∧ bumpW M ρ i = ρ.o r ∧ ¬ vOpt ρ (par M 1 i) < s

/-- **The seed is at least `fsD (o(r)) 0`** (frame `t = 1`, `q ≠ r`). -/
def SeedGeA (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ r μ b, par M 1 (M.length - 1) = some r → par M 0 (M.length - 1) ≠ some r →
    entry M 2 (M.length - 1) = 0 → ρ.o r = psi μ b z → fsD (ρ.o r) z ≤ (drop1 M (M.length - 1) rk).o r

theorem absDSX_of_A {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (h : AbsDSXA M ρ) (hS : SeedGeA M ρ rk) :
    AbsDSX M ρ rk := by
  intro r μ b h1 h0 h2 hro i hi hd he1 he2 hO hl q hq hlt
  rcases h r μ b h1 h0 h2 hro i hi hd he1 he2 hO hl q hq hlt with h' | h'
  · exact Or.inl (lt_of_lt_of_le h' (fsD_mono_eta hO (hS r μ b h1 h0 h2 hro)))
  · exact Or.inr h'

theorem absUS_of_A {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (h : AbsUSA M ρ) (hS : SeedGeA M ρ rk) :
    AbsUS M ρ rk := by
  intro r μ b h1 h0 h2 hro i k hi hd hu hO hl q hq hlt
  exact lt_of_lt_of_le (h r μ b h1 h0 h2 hro i k hi hd hu hO hl q hq hlt)
    (fsD_mono_eta hO (hS r μ b h1 h0 h2 hro))

theorem tpLoSX_of_A {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (h : TPLoSXA M ρ) (hS : SeedGeA M ρ rk) :
    TPLoSX M ρ rk := by
  intro r μ b h1 h0 h2 hro c hc hd s y ho hy a hla hns hO hl
  rcases h r μ b h1 h0 h2 hro c hc hd s y ho hy a hla hns hO hl with h' | h'
  · left
    intro hlt
    exact h' (lt_of_le_of_lt (le_psi_sub (fsD_mono_eta hO (hS r μ b h1 h0 h2 hro))) hlt)
  · exact Or.inr h'

/-- **The forms at `fsD (o(r)) 0` at every standard matrix.** -/
def HFrameQNA : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ →
    AbsDSXA N σ ∧ AbsUSA N σ ∧ TPLoSXA N σ

/-- **The seed bound at every standard matrix.** -/
def HSeedGeA : Prop :=
  ∀ N σ rk, Std N → N ≠ SRO → N ≠ [] → Cons N σ → Rk N rk → Good3 N σ → SeedGeA N σ rk

theorem hFrameQN_of_A (hA : HFrameQNA) (hS : HSeedGeA) : HFrameQN := by
  intro N σ rk hN hNS hNE hC hR hG
  obtain ⟨h1, h2, h3⟩ := hA N σ rk hN hNS hNE hC hR hG
  have hs := hS N σ rk hN hNS hNE hC hR hG
  exact ⟨absDSX_of_A h1 hs, absUS_of_A h2 hs, tpLoSX_of_A h3 hs⟩

#print axioms hFrameQN_of_A

end Ytosk.AFr
