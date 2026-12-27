import Inverse.VaultFlatCover

/-! # Checking a horizontal expansion without expanding it -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Socket.Path (spine)

def same (M : Mat) (r L : Nat) :=
  let ρ := valuation M
  let K := (children M r).filter (fun c => decide (c < r+L))
  decide ((valuation (M.take (r+L))).o r =
    sf (psi (ρ.v r) (sumN (K.map (cnt M ρ r))) z))

def accepts (M : Mat) (r L : Nat) :=
  decide (r+L+1 = M.length) && decide (0 < L) &&
  decide (par M 0 (r+L) = some r) && decide (entry M 1 (r+L) = 0) &&
  good M (valuation M) && decide (0 < r) &&
  same M r L && spine M 0 && spine M (r+L) && fixed M (spine M) &&
  (List.range r).all (check M r (spine M) (valuation M)) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let p := M.length-1
  match par M 0 p with
  | none => false
  | some r => accepts M r (p-r)

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r L = true) :
    Remaining.At M ∧ ∀ n, 2 ≤ n → evaluate (expand M n) = fs (evaluate M) (natT (index M r L n)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,hz⟩,hg⟩,hn⟩,he⟩,h₀⟩,ht⟩,hf⟩,hc⟩,ho⟩ := h
  have hM : Case M r L := ⟨hs,hl,hp,hr,hz,good_of hg⟩
  have hP : Path M r L (spine M) := ⟨of_decide_eq_true he,h₀,ht,hf,hc⟩
  exact ⟨hM.covers hP ha hn ho,fun n h' => hM.exact h' hP ha hn⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  exact (sound hs ha h).1

#print axioms found_sound
end Ytosk.Inverse.Horizontal

