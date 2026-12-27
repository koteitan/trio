import Inverse.VaultSocketLimit

/-! # Solving the truncated equations with a free final value -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

open Incline.Projection (Diag)
variable (h : Diag P E d) (ha : Atomic P)

def Partial (N : Mat) (p : Nat) (ρ : Valn) :=
  ∀ i, i < p → ρ.o i = oRhs N ρ i ∧ ρ.v i = vRhs N ρ i

theorem determines (hl : N.length = p+1) (hz : entry N 2 p = 0) (hc : Partial N p ρ) {rk : Bool → Nat → Nat} (hr : Rk N rk)
    (hi : i < p) (n : Nat) :
    (rk true i < n → (run N p (ρ.o p) n).o i = ρ.o i) ∧
    (rk false i < n → (run N p (ρ.o p) n).v i = ρ.v i) := by
  let Q := N
  have hs : Q.length = p+1 := hl
  induction n generalizing i with
  | zero => constructor <;> intro h <;> omega
  | succ n ih =>
    have hi' : i < Q.length := by omega
    obtain ⟨hvo,hco,hr'⟩ := hr i hi'
    have hx (j : Nat) (hj : j < Q.length) (hl : rk true j < n) :
        (run Q p (ρ.o p) n).o j = ρ.o j := by
      rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
      · exact at_root ..
      exact (ih hh).1 hl
    constructor
    · intro hl
      change (if i = p then ρ.o p else oRhs Q (run Q p (ρ.o p) n) i) = ρ.o i
      rw [if_neg hi.ne,(hc _ hi).1]
      apply oRhs_congr
      · exact (ih hi).2 (by omega)
      intro j hj h₁ h₂
      have := hco j hj h₁ h₂
      exact hx j (mem_children hj).2 (by omega)
    intro hl
    change vRhs Q (run Q p (ρ.o p) n) i = ρ.v i
    rw [(hc _ hi).2]
    apply vRhs_congr
    · intro j h₁ he
      have := (hr' h₁).1 j he
      exact (ih ((par_lt _ _ _ _ he).trans hi)).2 (by omega)
    · intro j h₁ h₂ he
      have := (hr' h₁).2.1 h₂ j he
      have hj := upg_lt hi' he
      have hj' : j < p := by
        rcases (show j ≤ p by omega).eq_or_lt with heq|hh
        · subst j
          have ht : entry Q 2 p = 0 := hz
          obtain ⟨_,_,_,hc',_⟩ := upg_spec he
          rw [e2_of_col hc'] at ht;contradiction
        exact hh
      exact (ih hj').2 (by omega)
    intro j hj h₁ h₂ hb t ht
    have := (hr' h₁).2.2 h₂ j hj hb t ht
    exact hx t (mem_children ht).2 (by omega)


include h
theorem solve (hs : Partial E.1 P.length ρ) : applyAt P (d+1) (ρ.o P.length) = ρ.o 0 := by
  have he := h.eq
  let Q := P ++ [(d+1,0,0)]
  have hc : col E.1 P.length = (d+1,1,0) := by rw [he];exact Blocks.col_right _ [(d+1,1,0)] 0
  have hq : col Q P.length = (d+1,0,0) := Blocks.col_right _ [(d+1,0,0)] 0
  have hl : E.1.length = P.length+1 := by simp [he]
  have t : Twin E.1 Q P.length := ⟨hl,by simp [Q],by simp [he,Q],
    (e0_of_col hc).trans (e0_of_col hq).symm,e2_of_col hc,e2_of_col hq⟩
  have hp := par_lt _ _ _ _ h.par
  obtain ⟨r,hr⟩ := rk_std E.2.1 E.2.2
  obtain ⟨q,hq,hlt⟩ := compress_rank hr
  unfold applyAt
  rw [← (t.same_run _ _ hp).1]
  exact (determines hl t.a hs hq hp _).1 (by simpa [hl] using hlt 0 (by omega) true)

#print axioms solve
end Ytosk.Inverse.Socket

