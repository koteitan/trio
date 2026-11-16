/-
**esc-with-vra: `T2VRACopyEsc4` from a statement about levels and the level `V′` (2026-11-16, agent CpF).**

`T2VRACopyEsc4` asks for the form of a level `u` of a copy column only when a component escapes the three bounds of
`QVRAt` there.  `T2VRACopyLev` is the statement about the levels alone (no component): every level `u ≤ v_N(i + L)` of the
copy column `i + L` in `N` at a rewriting frame is
  (1) a level of `i` in `P` (and `u ≤ V` if `i` is guarded), or
  (2) `f(u′)` for a level `u′ > V` of `i` in `P`, at a guarded column, or
  (3) `V′ = v_N(r + L)`, at a guarded column.
`T2VRACopyVp` is `QVRAt` of the frame of `N` at the level `V′` of a guarded copy column.  The two give `T2VRACopyEsc4`
(`t2VRACopyEsc4_of_lev`): in the case (3) the premise of `T2VRACopyEsc4` contradicts `T2VRACopyVp`.
-/
import Ytosk.V3ACpFEsc4

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **The levels of the copy columns** (no component is mentioned). -/
def T2VRACopyLev (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    ∀ s y, σ.o c = psi s y z →
    (lt (spArg (σ.v (i + L)) z (sumN (Lc.map σ.o))) y = true ∧ lt (psi (σ.v (i + L)) z z) (psi s y z) = true) →
    (split y (psi (succ s) z z)).1 ≠ z →
    ∀ u, LevAt (G2 M r L n) σ (i + L) u → ¬ lt (σ.v (i + L)) u = true →
      (LevAt (G2 M r L (n - 1)) ρP i u ∧ (TRIO.le1 (G2 M r L (n - 1)) r i → u ≤ ρP.v r)) ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ ∃ u', LevAt (G2 M r L (n - 1)) ρP i u' ∧ ρP.v r < u' ∧
        u = shf (ρP.v r) (σ.v (r + L)) u') ∨
      (TRIO.le1 (G2 M r L (n - 1)) r i ∧ u = σ.v (r + L))

/-- **`QVRAt` at the level `V′ = v_N(r + L)`** of a guarded copy column, when `V′` is a level of the column. -/
def T2VRACopyVp (M : Mat) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r → ∀ n, 2 ≤ n →
    ∀ σ ρP, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    Cons (G2 M r L (n - 1)) ρP → Good3 (G2 M r L (n - 1)) ρP → VSmallRAll (G2 M r L (n - 1)) ρP →
    ∀ i, r ≤ i → i < (G2 M r L (n - 1)).length → TRIO.le1 (G2 M r L (n - 1)) r i →
    ∀ (Lc : List Nat) (c : Nat) (R : List Nat), CL (G2 M r L n) (i + L) = Lc ++ c :: R →
    LevAt (G2 M r L n) σ (i + L) (σ.v (r + L)) →
      QVRAt (σ.v (i + L)) (Lc.map σ.o) (σ.o c) (σ.v (r + L))

/-- **`T2VRACopyEsc4`** from the levels and the level `V′`. -/
theorem t2VRACopyEsc4_of_lev {M : Mat} (hL : T2VRACopyLev M) (hVp : T2VRACopyVp M) : T2VRACopyEsc4 M := by
  intro r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku g hg h1 h2 hE h3
  rcases hL r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi Lc c R hCL s y hsy ht hhi u hu hku with
    h | h | ⟨hgd, hueq⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    subst hueq
    rcases hVp r L hlen hr n hn σ ρP hCN hGN hCP hGP hVP i hri hi hgd Lc c R hCL hu s y hsy ht hhi hku g hg with
      h | h | h
    · exact lt_irrefl' _ (lt_of_lt_of_le h1 h)
    · rcases h with h | ⟨hne, h⟩
      · exact lt_irrefl' _ (lt_of_lt_of_le h2 h)
      · rcases hE with he | he
        · exact hne he
        · exact lt_irrefl' _ (lt_of_lt_of_le he h)
    · exact h3 h

/-- The residual `T2VRACopyEsc4` of `hN_res6`, `inv3V3_resCpF4` from the two statements. -/
theorem hE4_of_lev (hL : T2AtV3 (fun M _ => T2VRACopyLev M)) (hVp : T2AtV3 (fun M _ => T2VRACopyVp M)) :
    T2AtV3 (fun M _ => T2VRACopyEsc4 M) :=
  fun M ρ rk C hz h2 => t2VRACopyEsc4_of_lev (hL M ρ rk C hz h2) (hVp M ρ rk C hz h2)

#print axioms t2VRACopyEsc4_of_lev
#print axioms hE4_of_lev

end Ytosk.ACpF
