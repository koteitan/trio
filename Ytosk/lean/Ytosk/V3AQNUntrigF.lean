/-
**qn (t = 2): `T2SeedQNDomF` is the bound of the same shape for `v_M(q)` at the frame `(r, Lc, q)` of `M` (agent QN,
2026-11-15).**

`QNVqDomF` is the bound of `T2SeedQNDomF` with `v_M(q)` in place of `s′ = v_N(q)`: a statement about `M` alone, at the
frame `(r, Lc, q)`, which does not rewrite. By the term lemmas of `V3AQNTerm` it gives `T2SeedQNDomF`
(`t2SeedQNDomF_of_vqDomF`). `FDomU` is the same bound at every frame with a nonempty state before the child, with no
trigger premise. It is not a field of `Inv3V3`, and it is false in general: it fails at 17 frames of capped samples of
the sets (the smallest matrix has 27 columns) and at the standard matrices `Ytosk.AQN.CexV.M`, `Ytosk.AQN.CexF.M` of
`V3AQNCexQN.lean` (measured: `agents/…/qn-dom-f/qn7.py`, `qn7_small_sets_cap4000.log`, `cex_check.py`). The implications
below stay valid.
-/
import Ytosk.V3AQNUntrig

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The untriggered component bound at every cut**: at every counted child `c` of `k` with a nonempty list `Lc` of
earlier counted children, at every cut `u ≤ v(k)`, a component of `v(c)` is `0`, below the state before `c`, below
`Ω_{v(c)}`, below a component of that state, or below a component of `v(k)`. (Not part of `Inv3V3`; false at `Ytosk.AQN.CexV.M`.) -/
def FDomU (M : Mat) (ρ : Valn) : Prop :=
  ∀ k c (Lc R : List Nat), CL M k = Lc ++ c :: R → Lc ≠ [] →
    ∀ u, ¬ lt (ρ.v k) u = true → ∀ g ∈ comps u (ρ.v c),
      g = z ∨ g ≤ spArg (ρ.v k) z (sumN (Lc.map ρ.o)) ∨ g ≤ psi (ρ.v c) z z ∨
        (∃ d ∈ comps u (spArg (ρ.v k) z (sumN (Lc.map ρ.o))), g ≤ d) ∨ ∃ d ∈ comps u (ρ.v k), g ≤ d

/-- **The instance of `FDomU` at the frame `(r, Lc, q)`** (qn): the components of `v_M(q)` at every cut `u ≤ V`. -/
def QNVqDomF (M : Mat) (ρ : Valn) (r q : Nat) (Lc : List Nat) : Prop :=
  Lc ≠ [] → ∀ u, ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (ρ.v q),
    g = z ∨ g ≤ t2B (ρ.v r) ρ Lc ∨ g ≤ psi (ρ.v q) z z ∨
      (∃ d ∈ comps u (t2B (ρ.v r) ρ Lc), g ≤ d) ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d

theorem FDomU.toQN {M : Mat} {ρ : Valn} {r q : Nat} {Lc : List Nat} (h : FDomU M ρ)
    (hCL : CL M r = Lc ++ [q]) : QNVqDomF M ρ r q Lc :=
  fun hLc u huV g hg => h r q Lc [] hCL hLc u huV g hg

/-- **`T2SeedQNDomF` from `QNVqDomF`.** -/
theorem t2SeedQNDomF_of_vqDomF {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (h : QNVqDomF M ρ r q Lc) :
    T2SeedQNDomF M ρ r L q Lc := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  intro hLc u huV g hg
  unfold qnS at hg
  rcases comps_add u _ _ g hg with hc | hc
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g, hc, le_refl _⟩)))
  · have hsz := size_comps hc
    have key : ∀ g1, g ≤ g1 → g1 ∈ comps u (ρ.v q) →
        g = z ∨ g ≤ t2B (ρ.v r) ρ Lc ∨ g ≤ psi (qnS M ρ r L q) z z ∨
          (∃ d ∈ comps u (t2B (ρ.v r) ρ Lc), g ≤ d) ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d := by
      intro g1 hle hmem
      rcases h hLc u huV g1 hmem with h1 | h1 | h1 | ⟨d, hd, h1⟩ | ⟨d, hd, h1⟩
      · left
        rw [h1] at hle
        rcases (le_iff _ _).mp hle with h2 | h2
        · exact absurd h2 (T.not_lt_z _)
        · exact h2
      · exact Or.inr (Or.inl (le_trans hle h1))
      · exact Or.inr (Or.inr (Or.inl (le_Om_of_size hSot hsz (by rw [← hvq]; exact le_trans hle h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hd, le_trans hle h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, le_trans hle h1⟩)))
    rcases comps_omega_succ hSot hc with h' | h'
    · exact key g (le_refl _) (by rw [hvq]; exact comps_add_right u h' _)
    · exact key (succ g) (le_of_lt (lt_succ_self g)) (by rw [hvq]; exact comps_add_right u h' _)

/-- **The field `qnDomF` of `SeedVFResV3R21`** if every step matrix had `FDomU`. -/
theorem qnDomF_of_fdomU (hU : T2AtV3 (fun M ρ => FDomU M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc) :=
  fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
    t2SeedQNDomF_of_vqDomF C.std C.ne (coreW C.S C.I) hlen hr hq hqr ((hU M ρ rk C hz h2).toQN hCL)

#print axioms t2SeedQNDomF_of_vqDomF
#print axioms qnDomF_of_fdomU

end Ytosk.AQN
