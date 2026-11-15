/-
**t2-below, the seed part, case C1: `SeedRelN` from the closed form, given `CRel` (2026-11-16).**

In the case C1 (`q ≠ r`, `q` not the last counted child of `r` in `M`, `upg M (x − 1) = none`) the value of the seed in
`N = M[n]` is `o_N(r) = ψ_V(σ^{n−1}(X₁))` with `σ = sh V (v_N(q))`, `v_N(q) = qnS` (`seed_r_value_CV3`).  Its inputs
are the bundle `CRel` (whose field `decP` comes from the open lemma `HSibColV3`; it is a hypothesis here), the standard
form of `o_N(q)` (`q_group`) and the decrease of the counted children of `r` in `N` (a hypothesis here).
`C1Fs2` is the analogue of `SVFs2`: base `X₁ = fs X m`, shift `σ(fs X j) = fs X (j+1)` for `j ≥ m`, and for `j > m` the
index is in range, `fs X j` is not `X` without its last summand, and its summands are at least `Ω_{V+1}`.
`seedRelN_C1` derives `SeedRelN ρ σ r` at every valuation of every `M[n]`.  It is not used by the entry theorem
`t2Below_of_seedI_absW`, because `CRel` is not one of its hypotheses.
-/
import Ytosk.V3ABlwFs2

namespace Ytosk.ABlw
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G
open Ytosk.V3Main Ytosk.V3Main.SeedPF
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- **Closed-form residual of the case C1**: the base and the shift of the fundamental sequence, with the shift
`sh V qnS`. -/
def C1Fs2 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ X, ρ.o r = psi (ρ.v r) X z → ∃ m,
    t2X1 M r L τ = fs X (natT m) ∧
    (∀ j, m ≤ j → sh (ρ.v r) (qnS M ρ r L q) (fs X (natT j)) = fs X (natT (j + 1))) ∧
    (∀ j, m < j → ValidLt X (natT j) ∧ fs X (natT j) ≠ init X ∧ HiAt (ρ.v r) (fs X (natT j)))

/-- **`SeedRelN` in the case C1** from `CRel`, the decrease of the counted children of `r` in `N`, and `C1Fs2`. -/
theorem seedRelN_C1 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    (hCR : CRel M ρ r L q) (hfs : C1Fs2 M ρ r L q)
    {n : Nat} (hn : 2 ≤ n)
    (hlow : ∀ m, 1 ≤ m → m < n → ∀ τ, Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ → Good3 (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) m) τ)
    {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ)
    (hOT : ∀ b j, r + L ≤ j → j < (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r)
      (entry M 1 (r + L) - entry M 1 r) n).length → isOT (valB σ b j) = true)
    (hdec : (cvals (TRIO.gexp M r L (entry M 0 (r + L) - entry M 0 r) (entry M 1 (r + L) - entry M 1 r) n) σ
      r).Pairwise (fun a b => b ≤ a)) :
    SeedRelN ρ σ r := by
  have I : Inv3W M ρ rk := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hrM : r < M.length := by omega
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r hrM
  have J := C.pre (r + L) (by omega) (by omega)
  have hqot := (q_group C hz h2 hlen hr hn hCN hOT q hq hqr).1
  rw [cvals_eq_mapC hCN] at hdec
  have hval := seed_r_value_CV3 C.std C.ne I C hz h2 hlen hr hq hqr hncl hCR J.cons J.rank n hn hlow σ hCN hqot hdec
  obtain ⟨X, hX⟩ := o_psi_sub I.cons hrM
  rw [sf_ot hVot] at hX
  obtain ⟨m, hb, hs, hside⟩ := hfs _ J.cons X hX
  have key : ∀ k, shIt (ρ.v r) (qnS M ρ r L q) (t2X1 M r L (drop1 M (r + L) rk)) k = fs X (natT (m + k)) := by
    intro k
    induction k with
    | zero => exact hb
    | succ k ih =>
      show sh (ρ.v r) (qnS M ρ r L q) (shIt (ρ.v r) (qnS M ρ r L q) (t2X1 M r L (drop1 M (r + L) rk)) k) =
        fs X (natT (m + k + 1))
      rw [ih]
      exact hs (m + k) (Nat.le_add_right m k)
  have hrT : r < (M.take (r + L)).length := by rw [List.length_take]; omega
  have hX1 : isOT (t2X1 M r L (drop1 M (r + L) rk)) = true := by
    have h1 := J.good.ot_o r hrT
    rw [o_cl_eq J.cons J.good hrT] at h1
    exact isOT_arg h1
  have hot := isOT_shIt hVot (qnS_ot I hrM L q) (qnS_gt M ρ r L q) hX1 (n - 1)
  obtain ⟨hV, hne, hhi⟩ := hside (m + (n - 1)) (by omega)
  rw [key (n - 1)] at hval hot
  exact seedRelN_of_fs (I.good.ot_o r hrM) hX hval hV rfl hne hot hhi

end Ytosk.ABlw

#print axioms Ytosk.ABlw.seedRelN_C1
