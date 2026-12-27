import Inverse.VaultPowerOrbit

/-! # A finite certificate for a diagonal passing through a changing subscript -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Trace
variable {a b c s t u v w μ : T} {π : Nat → Bool}

namespace Raised
open Socket.Path (spine)
variable {g k : Nat}


def terms (M : Mat) (r L g j : Nat) (π : Nat → Bool) :=
  match (valuation M).o r, seed M r with
  | psi μ b z, psi a u z =>
    let s := psi μ u z
    decide (a = μ) && ready μ b u && decide (omega s = s) && decide (E0 ≤ s) &&
      decide ((split (fsD b s) (Om (succ μ))).2 = z) &&
      π 0 && π r && rows M π (offset M r π μ b) (valuation M) μ b s (r+L) g j &&
      locate μ b (evaluate M) && isOT (evaluate M)
  | _, _ => false

def accepts (M : Mat) (r L d g j : Nat) :=
  decide (r+L+1 = M.length) && decide (0 < L) &&
  decide (entry M 0 (r+L) = entry M 0 r + d) && decide (par M 1 (r+L) = some r) &&
  decide (entry M 2 (r+L) = 0) && terms M r L g j (spine M)

def found (M : Mat) :=
  let p := M.length-1
  match par M 1 p, par M 0 p with
  | some r, some j =>
    match par M 0 j with
    | none => false
    | some g => accepts M r (p-r) (entry M 0 p - entry M 0 r) g j
  | _, _ => false

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r L d g j = true) :
    Remaining.At M := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hp⟩,hd⟩,hr⟩,hz⟩,ht⟩ := h
  have hM : Case M r L d := ⟨hs,hl,hp,hd,hr,hz⟩
  unfold terms at ht
  split at ht
  · rename_i μ b a u he hu
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha',hg⟩,hf⟩,hs'⟩,hh⟩,h₀⟩,hm⟩,hpath⟩,hloc⟩,ho⟩ := ht
    subst a
    have ht : Power μ b (psi μ u z) := ⟨start hg,hf,hs',hh⟩
    let δ := offset M r (spine M) μ b
    suffices Orbit M r (δ r) (δ 0) μ b (psi μ u z) from this.covers hM ha
    refine ⟨ht.toStart,hu,?_,?_,hloc,ho⟩
    · intro n
      have hn : b ≠ z := by intro h';have := ht.big;rw [h'] at this;contradiction
      rw [action hM ht hpath (by omega : r < r+L) hm n,he,fsD_here hn ht.big,gamS]
    intro n
    rw [action hM ht hpath (by omega : 0 < r+L) h₀ n,Weak.atomic_root ha hs.1 hs.2]
  contradiction

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · split at h
    · contradiction
    exact sound hs ha h
  contradiction

#print axioms found_sound
end Raised
end Trace
end Ytosk.Inverse.Pivot
