import Inverse.VaultCarrier

/-! # A finite test for a changing exponent read from the left -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Carrier
open Bumps (top limit prefixOf steady)
open Socket.Path (quiet spine safe)


def accepts (M : Mat) (r g j : Nat) (π : Nat → Bool) :=
  let ρ := valuation M
  let v := vOpt ρ (par M 1 j)
  decide (upg M j = some g) && decide (0 < j) && decide (j < g) && decide (entry M 1 j ≠ 0) &&
    decide (entry M 2 j = 0) && decide (children M j = []) && decide (par M 1 g = par M 1 j) &&
    decide (r+1+1 = M.length) && decide (par M 0 (r+1) = some r) &&
    decide (entry M 1 (r+1) = 0) && good M ρ &&
    decide (par M 0 r = some g) && decide (entry M 1 g ≠ 0) && decide (entry M 2 g ≠ 0) &&
    decide (col M r = bump M g) && decide (children M g = [r]) && decide (children M r = [r+1]) &&
    steady M π j && (List.range M.length).all (fun i => decide (j ≤ i → π i = true)) &&
    π 0 && decide (ρ.o j = top (prefixOf v)) && lt (head (split v limit).2) (psi z (natT 3) z) &&
    (List.range j).all (check M g j π ρ) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let r := M.length - 2
  match par M 0 r with
  | none => false
  | some g => (List.range g).any fun j => accepts M r g j (spine (M.take (j+1)))

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r g j π = true) :
    Remaining.At M ∧ ∀ n, 2 ≤ n → evaluate (expand M n) = fs (evaluate M) (natT (n+1)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hh⟩,hjl⟩,hu₁⟩,hu₂⟩,hk'⟩,hs'⟩,hl⟩,hp⟩,hz⟩,hg⟩,hr⟩,h₁⟩,h₂⟩,hb⟩,hk⟩,hj⟩,hf⟩,ht⟩,h₀⟩,ho⟩,hd⟩,hw⟩,hc⟩ := h
  have hm : Route M r g j π :=
    ⟨⟨⟨hs,hl,by decide,hp,hz,good_of hg⟩,hh,hjl.le,hr,h₁,h₂,hb,hk,hj,hf,
      fun i hi h' => of_decide_eq_true (List.all_eq_true.mp ht i (List.mem_range.mpr h')) hi⟩,hjl,hu,hu₁,hu₂,hk',hs',h₀,ho,hd,hw⟩
  exact ⟨hm.covers ha hc,fun _ hn => hm.exact_fs hn ha⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  exact (sound hs ha hj).1

#print axioms sound
#guard found [(0,0,0),(1,1,1),(2,1,1),(3,0,0),(2,1,0),(1,1,1),(2,1,1),(3,0,0)]

end Carrier
end Ytosk.Inverse.Horizontal
