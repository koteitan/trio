/-
**V3AC2QX (2026-11-16): case C2, the frame of `q` at `r` in `M[n]`: a residual that also holds on grafted matrices.**

`V3AC2Root.lean` proves the frame of `q` (`C2QFrame`: `QPHs`, `QVSF`, `QFC`) from the residuals `C2QFrameM` and
`C2QFrameD`.  Their second field (every component of `s′ = v_N(q)` at a level `u ≤ v(r)` is `≤ Ω_{s′}`, `≤ X′`, or
`≤` a component of `v(r)`) is false on grafted standard C2 matrices (measured: 1,660 of 18,942 pairs `(M, n)`, the
smallest matrix has 46 columns; `agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/c2-root-frames/c2-q-frame`).
At these matrices the component is `≤` a component of the state `X′` itself, and the frame of `q` still has `QPHs`,
`QVSF`, `QFC`.

`C2QFrameX` is the residual with the true form of the second field.  `X′` is the state after the counted children
`CL M r` with their values in `M[n]`, `X_M` the state with their values in `M`, `s′ = qnS = v_N(q)`:
1. `X′ = X_M`, or `X′` and `X_M`, split at `Ω_{s′+1}`, have a kind of `PH3cKindG` at the level `s′` (as in
   `C2QFrameM`; if `X′ = X_M` the frame of `q` cannot rewrite);
2. every component of `s′` at the level `v(r)` is `≤ Ω_{s′}` or `≤ X′` (this is `QVSF` of the frame);
3. at every level `u ≤ v(r)`, every component of `s′` is `≤ Ω_{s′}`, or `≤ X′`, or `≤` a component of `v(r)`, or
   `≤` a component of `X′`.

`c2QFrame_of_X` proves `C2QFrame` from `C2QFrameX`, the root relation `T2C2RootRel4` and the seed fact of
`T2BelowAtV3U2`.  In `FrameDom V X′ s′ (H s′ Y)` a component of `s′` below a component of `X′` is dominated because
the components of `X′` are (`X′` is equal to, or `◁`, `X_M`, and `H(s′, Y) < X_M`).

Entry points (the types of the hypotheses of `translation_order_res30`):
- `hC2r_QPF_of_qX`, `hC2r_QVF_of_qX`, `hVF21_of_qX` (`C2Kids6`, `T2BelowAtV3U2`, `hC2R4`, `C2QFrameX`);
- `hC2r_QPF_of_below_X`, `hC2r_QVF_of_below_X` (`T2BelowAtV3U2`, `hC2R4`, `C2QFrameX`);
- `hVF21_of_below_X` (the two other fields, `T2BelowAtV3U2`, `C2LastRwHi`, `C2QFrameX`).
`c2QFrameX_of_M`: `C2QFrameM` implies `C2QFrameX`.
-/
import Ytosk.V3AC2Kids

namespace Ytosk.AC2
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false

/-- **Residual (C2, the state before `q` in `M[n]` against the state of `r` in `M`)**, in the form that holds on the
grafted matrices.  `X′` is the state after the counted children `CL M r` with their values in `M[n]`, `X_M` the state
with their values in `M` (the argument of `o_M(r)`), `s′ = qnS = v_N(q)`.
1. `X′ = X_M`, or `X′` and `X_M`, split at `Ω_{s′+1}`, have one of the kinds `eq`, `pre`, `cut` of `PH3cKindG` at
   the level `s′`.
2. Every component of `s′` at the level `v(r)` is `≤ Ω_{s′}` or `≤ X′`.
3. At every level `u ≤ v(r)`, each component of `s′` is `≤ Ω_{s′}`, or `≤ X′`, or `≤` a component of `v(r)`, or `≤`
   a component of `X′`.
The value of `q` and the copies do not occur. -/
def C2QFrameX (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n →
    (∀ m, 1 ≤ m → m < n → ∀ τ, Cons (G2 M r L m) τ → Good3 (G2 M r L m) τ) →
    ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
      (spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) = spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) ∨
        PH3cKindG (spArg (ρ.v r) z (sumN ((CL M r).map σ.o)))
          (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).1
          (split (spArg (ρ.v r) z (sumN ((CL M r).map ρ.o))) (psi (succ (qnS M ρ r L q)) z z)).2
          (qnS M ρ r L q)) ∧
        (∀ g ∈ comps (ρ.v r) (qnS M ρ r L q),
          g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) ∧
        ∀ u, ¬ lt (ρ.v r) u = true → ∀ g ∈ comps u (qnS M ρ r L q),
          g ≤ psi (qnS M ρ r L q) z z ∨ g ≤ spArg (ρ.v r) z (sumN ((CL M r).map σ.o)) ∨
            (∃ d ∈ comps u (ρ.v r), g ≤ d) ∨
            ∃ d ∈ comps u (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))), g ≤ d

/-- `C2QFrameM` is stronger than `C2QFrameX` (its second field has only the first three alternatives; at the level
`v(r)` the third is empty). -/
theorem c2QFrameX_of_M {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hQM : C2QFrameM M ρ r L q) : C2QFrameX M ρ r L q := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  intro n hn hlow σ hCN hGN
  obtain ⟨hK, hDom⟩ := hQM n hn hlow σ hCN hGN
  refine ⟨Or.inr hK, ?_, ?_⟩
  · intro g hg
    rcases hDom (ρ.v r) (fun h => lt_irrefl' _ h) g hg with h | h | ⟨d, hd, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · rw [comps_self_nil hVot] at hd; simp at hd
  · intro u hu g hg
    rcases hDom u hu g hg with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- **`C2QFrame` from `C2QFrameX`**, the root relation `T2C2RootRel4` and the seed fact of `T2BelowAtV3U2`.
- `QPHs`: the kind is kept when the argument of the child goes down (`ph3cKindG_squeeze`), and the argument `Y` of
  `o_N(q)` is at most `X_M`: when the frame of `q` rewrites, `o_N(r) = ψ_V(H(s′, Y))` is `◁` `o_M(r) = ψ_V(X_M)`.
  If `X′ = X_M` the frame does not rewrite (`X′ < Y ≤ X_M`).
- `QVSF` is the second field.
- `FrameDom V X′ s′ (H s′ Y)`: the components of `X′` are dominated because `X′` is equal to, or `◁`, `X_M`
  (`T2C2RootRel4`) and `H(s′, Y) < X_M`; the components of `s′` by the third field, where a component below a
  component of `X′` is dominated with it. -/
theorem c2QFrame_of_X {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (hB : T2BelowAtV3U2 M ρ)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hR4 : T2C2RootRel4 M ρ r L q) (hX : C2QFrameX M ρ r L q) : C2QFrame M ρ r L q := by
  have hM := C.std
  have hS := C.ne
  have I : Inv3W M ρ rk := coreW C.S C.I
  intro n hn hlow σ hCN hGN
  obtain ⟨hK, hVS, hDom⟩ := hX n hn hlow σ hCN hGN
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hlN : (G2 M r L n).length = r + n * L := TRIO.gexp_length hlen
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn
  have hrN : r < (G2 M r L n).length := by rw [hlN]; omega
  have hqN : q < (G2 M r L n).length := by rw [hlN]; omega
  have hvq : σ.v q = qnS M ρ r L q := vq_eq_gexp hM hS I hz h2 hlen hr hn hCN hq hqr
  have hsub : ∀ s y, σ.o q = psi s y z → s = qnS M ρ r L q := by
    intro s y hsy
    obtain ⟨y0, hy0⟩ := o_form hCN hGN hqN
    rw [hsy] at hy0
    simp only [psi.injEq] at hy0
    rw [hy0.1, hvq]
  -- when the frame of `q` rewrites: `H(s, y) < X_M`
  have hHX : ∀ s y, σ.o q = psi s y z →
      (lt (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) y = true ∧ lt (psi (ρ.v r) z z) (psi s y z) = true) →
      H s y < spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) := by
    intro s y hsy ht
    obtain ⟨hvr, hclN'⟩ := C_root hM hS I hz h2 hlen hr hq hqr hn hCN
    have hclN := hclN' hncl
    obtain ⟨hsN, hpN⟩ := cl_vals hCN hGN hrN
    rw [hclN, List.map_append, List.map_singleton, hsy] at hsN hpN
    have hor := o_cl_eq hCN hGN hrN
    rw [hvr, hclN, List.map_append, List.map_singleton, hsy, spArg_snoc hsN hpN] at hor
    have hstep : step (ρ.v r) (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))) s y z = H s y := by
      unfold step; rw [if_pos ht]
    rw [hstep] at hor
    have hseed : T2Seed M r L r := Or.inr ⟨q, hq, hqr, hpq⟩
    have hL := ((hB r L hlen hr n hn hlow σ hCN (fun b j _ hjN => by
      cases b
      · exact hGN.ot_v j hjN
      · exact hGN.ot_o j hjN)).2.1 r hseed).1
    rw [hor, o_cl_eq I.cons I.good hrM] at hL
    rcases psi_lt_psi_z_iff.mp hL.1 with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl' _)
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · -- `QPHs`
    intro s y c hc ht hBz
    obtain ⟨y0, hy0⟩ := o_form hCN hGN hqN
    rw [hc] at hy0
    simp only [psi.injEq] at hy0
    have hs : s = qnS M ρ r L q := by rw [hy0.1, hvq]
    have hcz : c = z := hy0.2.2
    have hsy : σ.o q = psi s y z := by rw [hc, hcz]
    have hcOT : isOT (psi s y z) = true := by rw [← hsy]; exact hGN.ot_o q hqN
    have hYX : y ≤ spArg (ρ.v r) z (sumN ((CL M r).map ρ.o)) :=
      le_trans (le_H hcOT) (le_of_lt (hHX s y hsy ht))
    rcases hK with he | hK
    · -- `X′ = X_M`: the frame cannot rewrite
      exfalso
      rw [he] at ht
      exact lt_irrefl' _ (lt_of_lt_of_le (show _ < _ from ht.1) hYX)
    · rw [hs] at ht ⊢
      exact ph3cKindG_squeeze hK ht.1 hYX
  · -- `QVSF`
    intro s y hsy g hg
    rw [hsub s y hsy] at hg ⊢
    exact hVS g hg
  · -- `QFC`
    intro s y hsy ht u hu Cc hBC hOC hWC hCX g hg
    have hHXs := hHX s y hsy ht
    -- the components of the state `X′` are dominated in `Cc`
    have hXh : ∀ g ∈ comps u (spArg (ρ.v r) z (sumN ((CL M r).map σ.o))),
        ∃ d ∈ Cc :: (comps u Cc ++ comps u (ρ.v r)), g ≤ d := by
      intro g hg
      rcases hR4 n hn σ hCN hGN with he | hl
      · exfalso
        rw [he] at hBC
        exact lt_irrefl' _ (lt_trans hBC (lt_of_le_of_lt hCX hHXs))
      · obtain ⟨d, hd, hgd⟩ := hl.2 u Cc hBC (le_of_lt (lt_of_le_of_lt hCX hHXs)) g hg
        rcases List.mem_append.mp hd with hd | hd
        · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_left _ hd), hgd⟩
        · simp [Gc, comps] at hd
          rw [hd] at hgd
          exact ⟨Cc, List.mem_cons_self .., le_trans hgd (z_le _)⟩
    rcases hg with hg | hg
    · exact hXh g hg
    · -- the components of `s′`
      rw [hsub s y hsy] at hg hOC
      rcases hDom u hu g hg with h | h | ⟨d, hd, hgd⟩ | ⟨d, hd, hgd⟩
      · exact ⟨Cc, List.mem_cons_self .., le_trans h (le_of_lt hOC)⟩
      · exact ⟨Cc, List.mem_cons_self .., le_trans h (le_of_lt hBC)⟩
      · exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_right _ hd), hgd⟩
      · obtain ⟨d', hd', hdd'⟩ := hXh d hd
        exact ⟨d', hd', le_trans hgd hdd'⟩

#print axioms c2QFrameX_of_M
#print axioms c2QFrame_of_X

/-! ## Entry points -/

/-- **`C2QFrame` at every C2 configuration** from the open lemma `T2BelowAtV3U2`, the hypothesis `hC2R4` and the
residual `C2QFrameX`. -/
theorem hQf_of_X (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ)) : T2AtV3 (fun M ρ => C2At C2QFrame M ρ) :=
  fun M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu =>
    c2QFrame_of_X C hz h2 (hBXU2 M ρ rk C hz h2) hlen hr hq hqr hncl
      (hC2R4 M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)
      (hX M ρ rk C hz h2 r L q k hlen hr hq hqr hncl hu)

/-- **The field `C2r` of `SeedPFResV3R19`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameX`. -/
theorem hC2r_QPF_of_qX (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_q hK6 hBXU2 (hQf_of_X hBXU2 hC2R4 hX)

/-- **The field `C2r` of `SeedVFResV3R21`** from `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual `C2QFrameX`. -/
theorem hC2r_QVF_of_qX (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_q hK6 hBXU2 (hQf_of_X hBXU2 hC2R4 hX)

/-- **The hypothesis `hVF21`** from its two other fields, `C2Kids6`, `T2BelowAtV3U2`, `hC2R4` and the residual
`C2QFrameX`. -/
theorem hVF21_of_qX (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_q hK6 hBXU2 (hQf_of_X hBXU2 hC2R4 hX) hqr hqn

/-- **The field `C2r` of `SeedPFResV3R19`** from the open lemma `T2BelowAtV3U2`, `hC2R4` and the residual
`C2QFrameX`. -/
theorem hC2r_QPF_of_below_X (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QPF M r L r) :=
  hC2r_QPF_of_qX (hK6_of_below hBXU2) hBXU2 hC2R4 hX

/-- **The field `C2r` of `SeedVFResV3R21`** from the open lemma `T2BelowAtV3U2`, `hC2R4` and the residual
`C2QFrameX`. -/
theorem hC2r_QVF_of_below_X (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ)) :
    T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → SeedFr QVF M r L r) :=
  hC2r_QVF_of_qX (hK6_of_below hBXU2) hBXU2 hC2R4 hX

/-- **The hypothesis `hVF21`** from its two other fields, the open lemma `T2BelowAtV3U2` and the two residuals of
the case C2, `C2LastRwHi` and `C2QFrameX`. -/
theorem hVF21_of_below_X (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hHi : T2AtV3 (fun M ρ => C2At C2LastRwHi M ρ))
    (hX : T2AtV3 (fun M ρ => C2At C2QFrameX M ρ))
    (hqr : T2AtV3 (fun M ρ => ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some r → (∀ i, upg M i ≠ some (r + L)) → ∀ Lc, CL M r = Lc ++ [r + L] →
      QRNoSwitchD M ρ r L Lc))
    (hqn : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  hVF21_of_below hBXU2 (hQf_of_X hBXU2 (hC2R4_of_below_hi hBXU2 hHi) hX) hqr hqn

#print axioms hQf_of_X
#print axioms hC2r_QPF_of_qX
#print axioms hC2r_QVF_of_qX
#print axioms hVF21_of_qX
#print axioms hC2r_QPF_of_below_X
#print axioms hC2r_QVF_of_below_X
#print axioms hVF21_of_below_X

end Ytosk.AC2
