import Inverse.VaultSocket

/-! # Evaluation with a prescribed value at the last column -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

def run (Q : Mat) (p : Nat) (x : T) : Nat → Valn
  | 0 => ⟨fun i => if i = p then x else z, fun _ => z⟩
  | n+1 =>
    let prev := run Q p x n
    ⟨fun i => if i = p then x else oRhs Q prev i, vRhs Q prev⟩

def applyAt (P : Mat) (d : Nat) (x : T) :=
  (run (P ++ [(d,0,0)]) P.length x (2*(P.length+1))).o 0

theorem at_root (Q : Mat) (p : Nat) (x : T) (n : Nat) : (run Q p x n).o p = x := by
  cases n <;> simp [run]

namespace Hole
variable (h : Hole N p)
include h
theorem converge (hc : Cons N ρ) {rk : Bool → Nat → Nat} (hr : Rk (N.take (p+1)) rk)
    (hi : i < p) (n : Nat) :
    (rk true i < n → (run (N.take (p+1)) p (ρ.o p) n).o i = ρ.o i) ∧
    (rk false i < n → (run (N.take (p+1)) p (ρ.o p) n).v i = ρ.v i) := by
  let Q := N.take (p+1)
  have hs : Q.length = p+1 := by simp [Q,h.size]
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
      rw [if_neg hi.ne,(hc _ (hi.trans h.size)).1,← h.same_o hi]
      apply oRhs_congr
      · exact (ih hi).2 (by omega)
      intro j hj h₁ h₂
      have := hco j hj h₁ h₂
      exact hx j (mem_children hj).2 (by omega)
    intro hl
    change vRhs Q (run Q p (ρ.o p) n) i = ρ.v i
    rw [(hc _ (hi.trans h.size)).2,← h.same_v hi]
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
          have ht : entry Q 2 p = 0 := by unfold Q;rw [entry_take _ _ (by omega),h.zero]
          obtain ⟨_,_,_,hc',_⟩ := upg_spec he
          rw [e2_of_col hc'] at ht;contradiction
        exact hh
      exact (ih hj').2 (by omega)
    intro j hj h₁ h₂ hb t ht
    have := (hr' h₁).2.2 h₂ j hj hb t ht
    exact hx t (mem_children ht).2 (by omega)

theorem result (hs : standard N) (hp : 0 < p) :
    (run (N.take (p+1)) p ((valuation N).o p) (2*(p+1))).o 0 = (valuation N).o 0 := by
  have ht := Sibling.take (i:=p+1) hs
  obtain ⟨r,hr⟩ := rk_std ht.1 ht.2
  obtain ⟨q,hq,hlt⟩ := compress_rank hr
  have hh : (N.take (p+1)).length = p+1 := by simp [h.size]
  exact (h.converge (consistent hs.1 hs.2) hq hp _).1
    (by simpa [hh] using hlt 0 (by omega) true)
end Hole

#print axioms Hole.result
end Ytosk.Inverse.Socket
