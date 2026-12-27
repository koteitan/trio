import Inverse.VaultRegularPivot

/-! # Row zero only needs child order at the parent of the copied block -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

structure Bridge (M : Mat) (r : Nat) (N : Mat) (σ : Valn) : Prop where
  ot : GoodOT N σ
  localOrder : ∀ g, par M 0 r = some g → Counted M g r →
    ((CL N g).map σ.o).Pairwise (fun a b => b ≤ a)

theorem values (M : Mat) (r g : Nat) (hp : par M 0 r = some g) (hc : Counted M g r)
    (N : Mat) (σ : Valn) (C : Cons N σ) (H : Bridge M r N σ) (_ : g < N.length) :
    (∀ t ∈ (CL N g).map σ.o, Single t) ∧ ((CL N g).map σ.o).Pairwise (fun a b => b ≤ a) :=
  ⟨cl_valsT C H.ot,H.localOrder g hp hc⟩

theorem equation (M : Mat) (r g : Nat) (hp : par M 0 r = some g) (hc : Counted M g r)
    (N : Mat) (σ : Valn) (C : Cons N σ) (H : Bridge M r N σ) (hg : g < N.length) :
    σ.o g = psi (σ.v g) (spArg (σ.v g) z (sumN ((CL N g).map σ.o))) z :=
  o_cl_eqT C H.ot hg (H.localOrder g hp hc)

theorem orderAt (M : Mat) (r g : Nat) (hp : par M 0 r = some g) (hc : Counted M g r)
    (N : Mat) (i j : Nat) (_ : standard N) (H : Bridge M r N (valuation N))
    (_ : g < N.length) (hi : i ∈ CL N g) (hj : j ∈ CL N g) (he : i < j) :
    (valuation N).o j ≤ (valuation N).o i := by
  obtain ⟨a,rfl⟩ := List.get_of_mem hi
  obtain ⟨b,rfl⟩ := List.get_of_mem hj
  apply (List.pairwise_map.mp (H.localOrder g hp hc)).rel_get_of_lt
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact h'
  · exact (lt_irrefl _ he).elim
  exact (he.not_gt ((cl_sorted N g).rel_get_of_lt h')).elim


end Ytosk.Inverse.Regularity

