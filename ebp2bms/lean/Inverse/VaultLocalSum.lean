import Inverse.VaultLocalCounted

/-! # Upper bounds on the sums for both possible changes of subscript -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Local
open V3Main.SeedPF (rpSucc)

theorem sum_copies {F : List T} (hf : ∀ t ∈ F, isOT t = true) (ho : isOT (psi s y z) = true)
    (m : Nat) :
    sumN (F ++ List.replicate m (psi s y z)) = add (sumN F) (mulT (psi s y z) m) := by
  induction m with
  | zero => simp [mulT]
  | succ m ih =>
    have ht : isOT (sumN (F ++ List.replicate m (psi s y z))) = true := by
      refine isOT_sumN _ fun t h => ?_
      rcases List.mem_append.mp h with h|h
      · exact hf t h
      rw [(List.mem_replicate.mp h).2];exact ho
    rw [List.replicate_succ',← List.append_assoc,sumN_snoc,sf_ot (isOT_add ht ho),
      ih,add_assoc',LB.add_mulT]

theorem smaller_sum {F : List T} (hf : ∀ t ∈ F, isOT t = true) (ho : isOT (psi s y z) = true)
    (m : Nat) (he : x ≤ psi s y z) :
    add (sumN (F ++ List.replicate m (psi s y z))) x < add (sumN F) (psi s (app y one) z) := by
  rw [sum_copies hf ho]
  refine (add_le_add_left _ he).trans_lt ?_
  rw [add_assoc',LB.add_mulT]
  exact add_lt_add_left _ (mulT_lt (x:=psi s y z) (w:=psi s (app y one) z)
    (LB.psi_lt_succ_arg _ _) ⟨_,_,rfl⟩ (by simp) _)

theorem smaller_power {F : List T} (hf : ∀ t ∈ F, isOT t = true) (ho : isOT y = true)
    (m : Nat) (he : x ≤ omega y) :
    add (sumN (F ++ List.replicate m (omega y))) x < add (sumN F) (omega (app y one)) := by
  obtain ⟨s,b,h₁,h₂⟩ := omega_succ_form ho
  have ht := isOT_omega ho
  rw [h₁] at ht he
  rw [h₁,h₂]
  exact smaller_sum hf ht _ he

theorem last_le (h : Case M r L) (hn : 3 ≤ n)
    (hg : Good3 (copies M r L n) (valuation (copies M r L n)))
    (hp : par M 0 r = some g) (hc : Counted M g r) :
    (valuation (copies M r L n)).o (r+(n-1)*L) ≤ omid M r L (valuation M) := by
  have hn' : 2 ≤ n := by omega
  have hlt := decreasing (h.standard_step n) hg (h.inside (par_lt _ _ _ _ hp))
    (later h hn' hp hc le_rfl (by omega))
    (later h hn' hp hc (by omega : 1 ≤ n-1) (by omega))
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega : 1 < n-1) h.pos) _)
  rwa [h.root hn' (by omega : 1 < n),if_pos (by omega)] at hlt

#print axioms smaller_sum
#print axioms smaller_power

end Local
end Ytosk.Inverse.Horizontal
