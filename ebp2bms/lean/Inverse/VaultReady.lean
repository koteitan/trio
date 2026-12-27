import Inverse.VaultExtensionAll

/-! # Local tests at a previously existing column -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def Probe (M : Mat) (p i : Nat) :=
  (∀ A a j C, CL M i = A ++ a::j::C → Candidate M p i j C →
    (j ∈ CL (M.take p) i → (valuation (M.take p)).o j < (valuation M).o j) →
    (valuation M).o j ≤ (valuation M).o a) ∧
  (∀ A j C, CL M i = A ++ j::C → Candidate M p i j C →
    (valuation M).v i < (valuation M).v j → Edge (valuation M) i A j)

theorem probe_of_parent (hp : Parent M (valuation M) i) (p : Nat) : Probe M p i := by
  refine ⟨?_,fun A j C he _ _ => hp.1 A j C he⟩
  intro A a j C he _ _
  have hd := hp.2
  rw [List.pairwise_map,he] at hd
  exact (List.pairwise_cons.mp (List.pairwise_append.mp hd).2.1).1 j (by simp)

#print axioms probe_of_parent
end Ytosk.Inverse.Extension
