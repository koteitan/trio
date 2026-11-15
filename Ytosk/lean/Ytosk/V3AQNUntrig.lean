/-
**qn (t = 2): `T2VRAQNDom` is the untriggered form of `VSmallRAll` of `M` at the frame `(r, Lc, q)` (agent QN,
2026-11-15).**

`VSmallRAll` bounds the components of the subscript of a counted child at the levels of its parent, but only at the
frames that rewrite (with a nonzero high part). In the case qn the frame `(r, Lc, q)` of `M` does not rewrite
(`o_M(q) = Ω_{v(q)}`). `VSmallRU` is the same bound at every frame, with no trigger premise; `QNVqDom` is its instance at
`(r, Lc, q)`. By the term lemmas of `V3AQNTerm` (the components of `s′ = V + ω^S` against those of
`v_M(q) = V + ω^(S+1)`), `QNVqDom` gives `T2VRAQNDom` (`t2VRAQNDom_of_vqDom`).

`VSmallRU` is not a field of `Inv3V3`, and it is false in general: it fails at 4 frames of capped samples of the sets
(the smallest matrix has 42 columns), and at the standard matrix `Ytosk.AQN.CexV.M` of `V3AQNCexQN.lean`, at the frame
`(4, 11)` at the level `0` (measured: `agents/…/qn-dom-f/qn7.py`, `qn7_small_sets_cap4000.log`, `cex_check.py`). The
implications below stay valid.
-/
import Ytosk.V3AQNLow

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The untriggered form of `VSmallRAll`**: at every counted child `c` of every column `k`, at every level `u ≤ v(k)`
of `k`, the components of `v(c)` are below `Ω_{v(c)}`, below the state before `c`, or below a component of `v(k)`.
(Not part of `Inv3V3`; false at `Ytosk.AQN.CexV.M`.) -/
def VSmallRU (M : Mat) (ρ : Valn) : Prop :=
  ∀ k c (Lc R : List Nat), CL M k = Lc ++ c :: R →
    ∀ u, LevAt M ρ k u → ¬ lt (ρ.v k) u = true → ∀ g ∈ comps u (ρ.v c),
      g ≤ psi (ρ.v c) z z ∨ g ≤ spArg (ρ.v k) z (sumN (Lc.map ρ.o)) ∨ ∃ d ∈ comps u (ρ.v k), g ≤ d

/-- **The instance of `VSmallRU` at the frame `(r, Lc, q)`** (qn): the components of `v_M(q)` at the levels of `r`. -/
def QNVqDom (M : Mat) (ρ : Valn) (r q : Nat) (Lc : List Nat) : Prop :=
  ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (ρ.v q),
    g ≤ psi (ρ.v q) z z ∨ g ≤ t2B (ρ.v r) ρ Lc ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d

theorem VSmallRU.toQN {M : Mat} {ρ : Valn} {r q : Nat} {Lc : List Nat} (h : VSmallRU M ρ)
    (hCL : CL M r = Lc ++ [q]) : QNVqDom M ρ r q Lc :=
  fun u hu huV g hg => h r q Lc [] hCL u hu huV g hg

/-- **`T2VRAQNDom` from `QNVqDom`** (the untriggered `VSmallRAll` of `M` at the frame `(r, Lc, q)`). -/
theorem t2VRAQNDom_of_vqDom {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (h : QNVqDom M ρ r q Lc) :
    T2VRAQNDom M ρ r L q Lc := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  intro u hu huV g hg
  unfold qnS at hg
  rcases comps_add u _ _ g hg with hc | hc
  · exact Or.inr (Or.inr ⟨g, hc, le_refl _⟩)
  · have hsz := size_comps hc
    have key : ∀ g1, g ≤ g1 → g1 ∈ comps u (ρ.v q) →
        g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ t2B (ρ.v r) ρ Lc ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d := by
      intro g1 hle hmem
      rcases h u hu huV g1 hmem with h1 | h1 | ⟨d, hd, h1⟩
      · exact Or.inl (le_Om_of_size hSot hsz (by rw [← hvq]; exact le_trans hle h1))
      · exact Or.inr (Or.inl (le_trans hle h1))
      · exact Or.inr (Or.inr ⟨d, hd, le_trans hle h1⟩)
    rcases comps_omega_succ hSot hc with h' | h'
    · exact key g (le_refl _) (by rw [hvq]; exact comps_add_right u h' _)
    · exact key (succ g) (le_of_lt (lt_succ_self g)) (by rw [hvq]; exact comps_add_right u h' _)

/-- **`hQNd` of `translation_order_res30`** if every step matrix had `VSmallRU`. -/
theorem hQNd_of_vsmallRU (hU : T2AtV3 (fun M ρ => VSmallRU M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc) :=
  fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
    t2VRAQNDom_of_vqDom C.std C.ne (coreW C.S C.I) hlen hr hq hqr ((hU M ρ rk C hz h2).toQN hCL)

#print axioms t2VRAQNDom_of_vqDom
#print axioms hQNd_of_vsmallRU

end Ytosk.AQN
