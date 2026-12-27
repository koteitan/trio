import Inverse.VaultLayersPath

/-! # Checking a strict decrease at the last copy -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Layers
open Short (Band)
def single : T → Bool
  | psi a b z => isOT (psi a b z)
  | _ => false

theorem single_of (h : single x = true) : Single x := by
  unfold single at h
  split at h
  · exact ⟨h,_,_,rfl⟩
  contradiction

open Socket.Path (spine)

def drop (M : Mat) (r L : Nat) :=
  let ρ := valuation M
  let K := (children M r).filter (fun c => decide (c < r+L))
  smaller ((valuation (M.take (r+L))).o r)
    (sf (psi (ρ.v r) (sumN (K.map (cnt M ρ r))) z))

def accepts (M : Mat) (r L d : Nat) :=
  decide (r+L+1 = M.length) && decide (0 < L) &&
  decide (par M 0 (r+L) = some r) && decide (entry M 1 (r+L) = 0) &&
  good M (valuation M) && decide (0 < r) &&
  decide (last ((valuation M).o r) = (valuation M).o r) && single (finalTerm M r L) && decide (cof ((valuation M).o r) = Cof.omega) && drop M r L && spine M 0 && spine M (r+L) && fixed M (spine M) &&
  (List.range r).all (test d (finalTerm M r L) M r (spine M) (valuation M)) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let p := M.length-1
  match par M 0 p with
  | none => false
  | some r => accepts M r (p-r) 1 || accepts M r (p-r) 0

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r L d = true) :
    Remaining.At M ∧ ∀ n, Band (evaluate M) (evaluate (expand M (n+4))) (index M r L (n+4)-2+d) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,hz⟩,hg⟩,hn⟩,hpr⟩,hlast⟩,hcf⟩,he⟩,h₀⟩,ht⟩,hf⟩,hc⟩,ho⟩ := h
  have hM : Case M r L := ⟨hs,hl,hp,hr,hz,good_of hg⟩
  have hP : Path M r L d (spine M) := ⟨hpr,single_of hlast,smaller_ok he,hcf,h₀,ht,hf,hc⟩
  exact ⟨covers hM hP ha hn ho,bounds hM hP ha hn⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  rcases Bool.or_eq_true_iff.mp h with h|h <;> exact (sound hs ha h).1

#print axioms found_sound
end Layers
end Ytosk.Inverse.Horizontal

