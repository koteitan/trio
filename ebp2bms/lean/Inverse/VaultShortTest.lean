import Inverse.VaultShortRead

/-! # Checking a strict decrease at the last copy -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Short
open Socket.Path (spine)

def drop (M : Mat) (r L : Nat) :=
  let ρ := valuation M
  let K := (children M r).filter (fun c => decide (c < r+L))
  smaller ((valuation (M.take (r+L))).o r)
    (sf (psi (ρ.v r) (sumN (K.map (cnt M ρ r))) z))

def accepts (M : Mat) (r L : Nat) :=
  decide (r+L+1 = M.length) && decide (0 < L) &&
  decide (par M 0 (r+L) = some r) && decide (entry M 1 (r+L) = 0) &&
  good M (valuation M) && decide (0 < r) &&
  isOT ((valuation (M.take (r+L))).o r) && drop M r L && spine M 0 && spine M (r+L) && fixed M (spine M) &&
  (List.range r).all (check M r (spine M) (valuation M)) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let p := M.length-1
  match par M 0 p with
  | none => false
  | some r => accepts M r (p-r)

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r L = true) :
    Remaining.At M ∧ ∀ n, Band (evaluate M) (evaluate (expand M (n+2))) (index M r L (n+2)-1) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,hz⟩,hg⟩,hn⟩,hlast⟩,he⟩,h₀⟩,ht⟩,hf⟩,hc⟩,ho⟩ := h
  have hM : Case M r L := ⟨hs,hl,hp,hr,hz,good_of hg⟩
  have hP : Path M r L (spine M) := ⟨hlast,smaller_ok he,h₀,ht,hf,hc⟩
  exact ⟨covers hM hP ha hn ho,bounds hM hP ha hn⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  exact (sound hs ha h).1

#print axioms found_sound
end Short
end Ytosk.Inverse.Horizontal

