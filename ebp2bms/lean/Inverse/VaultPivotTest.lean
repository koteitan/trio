import Inverse.VaultPivotCover

/-! # Computable recognition of interior diagonals -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

open Socket.Path (spine)

def offset (M : Mat) (r : Nat) (π : Nat → Bool) (μ b : T) (i : Nat) :=
  ((List.range r).filter fun k => decide (i ≤ k) && π k &&
    decide (b = app (init b) (Om (succ μ))) &&
    decide ((valuation M).o k = psi ((valuation M).v k) b z) &&
    match (children M k).getLast? with
    | none => false
    | some j => decide ((valuation M).o j = psi μ b z)).length

def terms (M : Mat) (r L : Nat) (π : Nat → Bool) :=
  match (valuation M).o r, seed M r with
  | psi μ b z, psi a u z =>
    decide (a = μ) && ready μ b u &&
    π (r+L) && π 0 && π r &&
    decide ((valuation M).o (r+L) = Om (succ μ)) &&
    decide (offset M r π μ b (r+L) = 0) && decide (offset M r π μ b r = 0) &&
    (List.range (r+L)).all (check M π (offset M r π μ b) (valuation M) μ b (psi μ u z)) &&
    locate μ b (evaluate M) && isOT (evaluate M)
  | _, _ => false

def accepts (M : Mat) (r L d : Nat) :=
  decide (r+L+1 = M.length) && decide (0 < L) &&
  decide (entry M 0 (r+L) = entry M 0 r + d) && decide (par M 1 (r+L) = some r) &&
  decide (entry M 2 (r+L) = 0) && terms M r L (spine M)

def found (M : Mat) :=
  let p := M.length-1
  match par M 1 p with
  | none => false
  | some r => accepts M r (p-r) (entry M 0 p - entry M 0 r)

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r L d = true) :
    Remaining.At M := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hp⟩,hd⟩,hr⟩,hz⟩,ht⟩ := h
  have hM : Case M r L d := ⟨hs,hl,hp,hd,hr,hz⟩
  unfold terms at ht
  split at ht
  · rename_i μ b a u he hu
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,hg⟩,hlf⟩,h₀⟩,hm⟩,hv⟩,hL⟩,hR⟩,hpath⟩,hloc⟩,ho⟩ := ht
    exact Route.covers hM ⟨start hg,hlf,h₀,hm,hv,he,hu,hL,hR,hpath,hloc,ho⟩ ha
  contradiction

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  exact sound hs ha h

#print axioms found_sound
end Trace
end Ytosk.Inverse.Pivot

