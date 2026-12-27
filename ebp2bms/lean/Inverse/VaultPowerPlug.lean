import Inverse.VaultPower

/-! # A variable subscript two edges above the input -/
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

variable {δ : Nat → Nat}

def plug (π : Nat → Bool) (ρ : Valn) (δ : Nat → Nat) (μ w s : T) (n g : Nat) : Valn :=
  ⟨(edit π ρ δ μ w s n).o,fun i => if i = g then gamS μ w s n else ρ.v i⟩

def other (M : Mat) (π : Nat → Bool) (δ : Nat → Nat) (ρ : Valn) (μ w s : T) (g i : Nat) :=
  decide (par M 1 i ≠ some g) && decide (upg M i ≠ some g) &&
    check M π δ ρ μ w s i

def atParent (M : Mat) (π : Nat → Bool) (δ : Nat → Nat) (ρ : Valn) (μ s : T) (p g j : Nat) :=
  π g && decide (δ g = 0) && decide (ρ.o g = Om (Om (succ μ))) &&
    decide (children M g = [j]) && decide (col M j = bump M g) &&
    decide (children M j = [p]) && decide (entry M 1 g ≠ 0) && decide (entry M 2 g ≠ 0) &&
    lt (vOpt ρ (par M 1 g)) s

theorem same (h : Power μ w s) (hc : Cons M ρ) (hi : i < M.length) (hg : i ≠ g)
    (he : other M π δ ρ μ w s g i = true) (n : Nat) :
    let τ := plug π ρ δ μ w s n g
    τ.o i = oRhs M τ i ∧ τ.v i = vRhs M τ i := by
  simp only [other,check,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hp,hu⟩,hv,ho⟩ := he
  let τ := plug π ρ δ μ w s n g
  let σ := edit π ρ δ μ w s n
  have hh : τ.v i = ρ.v i := if_neg hg
  obtain ⟨hc₁,hc₂⟩ := hc i hi
  constructor
  · change σ.o i = oRhs M τ i
    have hx : oRhs M τ i = oRhs M σ i := by
      unfold oRhs
      rw [hh];rfl
    rw [hx]
    split at ho
    · exact moving h.toStart (by assumption) ho n
    · rename_i hn
      have hh' : σ.o i = ρ.o i := if_neg hn
      rw [hh',hc₁]
      unfold oRhs
      rw [same_cnt ho]
      rfl
  change τ.v i = vRhs M τ i
  rw [hh,hc₂,← same_v (δ:=δ) (μ:=μ) (w:=w) (s:=s) (n:=n) hv]
  apply vRhs_congr
  · intro j _ he
    exact (if_neg (show j ≠ g by rintro rfl;contradiction)).symm
  · intro j _ _ he
    exact (if_neg (show j ≠ g by rintro rfl;contradiction)).symm
  intros;rfl

theorem changed (h : Power μ w s) (he : atParent M π δ ρ μ s p g j = true)
    (hp : π p = true) (hz : δ p = 0) (hl : ρ.o p = Om (succ μ)) (n : Nat) :
    let τ := plug π ρ δ μ w s n g
    τ.o g = oRhs M τ g ∧ τ.v g = vRhs M τ g := by
  simp only [atParent,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg,hδ⟩,ho⟩,hk⟩,hb⟩,hj⟩,h₁⟩,h₂⟩,hs⟩ := he
  let τ := plug π ρ δ μ w s n g
  have hv : τ.v g = gamS μ w s n := if_pos rfl
  have hx : τ.o p = gamS μ w s n := by simp [τ,plug,edit,hp,hz,hl,leaf]
  have hu : vOpt τ (par M 1 g) = vOpt ρ (par M 1 g) := by
    cases hh : par M 1 g with
    | none => rfl
    | some i => exact if_neg (par_lt _ _ _ _ hh).ne
  constructor
  · change τ.o g = oRhs M τ g
    have ht : τ.o g = Om (gamS μ w s n) := by simp [τ,plug,edit,hg,hδ,ho,double]
    rw [ht,oRhs,hv,hk,List.map_singleton,cnt,if_pos hb]
    have hm := isOT_om.mpr (h.valid n)
    exact (sf_ot hm).symm
  change τ.v g = vRhs M τ g
  rw [hv,vRhs,if_neg h₁,if_neg h₂,hu,hk,List.map_singleton,bumpTerm,if_pos hb,hj,List.map_singleton,hx]
  exact (h.evaluate_bump hs n).symm

#print axioms changed
#print axioms same
end Raised
end Trace
end Ytosk.Inverse.Pivot
