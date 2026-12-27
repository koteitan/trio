import Inverse.VaultThirdHigh

/-! # A direct child of the root can only change the root output -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Direct
variable {K : List Nat}

def mask (p i : Nat) := decide (i = 0 ∨ i = p)

def terms (P : Mat) (K : List Nat) := K.map (cnt P (valuation P) 0)

structure Prefix (P : Mat) (p : Nat) (K : List Nat) : Prop where
  std : standard P
  len : P.length = p+1
  zero : entry P 2 p = 0
  kids : children P 0 = K ++ [p]
  earlier : ∀ j ∈ K, j < p

namespace Prefix
variable (d : Prefix P p K)
include d

theorem last : p ∈ children P 0 := by simp [d.kids]

theorem internal (hi : 0 < i) (hj : j ∈ children P i) : 0 < j ∧ j < p := by
  obtain ⟨h₁,h₂⟩ := mem_children hj
  rw [d.len] at h₂
  have h : j ≠ p := by
    rintro rfl
    have hh := (mem_children_iff.mp d.last).2
    rw [(mem_children_iff.mp hj).2] at hh
    cases hh;omega
  omega

theorem fixed : Horizontal.fixed P (mask p) = true := by
  have hq (i) (hi : 0 < i) : Socket.Path.quiet (mask p) (children P i) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨ha,hb⟩ := d.internal hi hj
    simp [mask,ha.ne',hb.ne]
  apply List.all_eq_true.mpr
  intro i _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro j hj
    simp [hq j (Nat.zero_lt_of_lt (mem_children hj).1)]
  rcases Nat.eq_zero_or_pos i with rfl|h
  · simp [mask]
  simp [hq i h]

theorem data (hc : Socket.Partial P p σ) {j} (ha : 0 < j) (hb : j < p) :
    cnt P σ i j = cnt P (valuation P) i j := by
  have hh := Ladder.frozen d.std d.len d.zero d.fixed (by simp [mask]) hc hb
  simp [cnt,hh.2 (by simp [mask,ha.ne',hb.ne])]

theorem map (hc : Socket.Partial P p σ) :
    (children P 0).map (cnt P σ 0) = terms P K ++ [σ.o p] := by
  rw [d.kids,List.map_append,List.map_singleton,Lift.clean d.zero]
  have hh (j) (hj : j ∈ K) : cnt P σ 0 j = cnt P (valuation P) 0 j :=
    d.data hc (mem_children (show j ∈ children P 0 by simp [d.kids,hj])).1 (d.earlier _ hj)
  rw [List.map_congr_left hh];rfl

theorem value (hc : Socket.Partial P p σ) :
    σ.o 0 = sf (psi ((valuation P).v 0) (sf (add (sumN (terms P K)) (σ.o p))) z) := by
  have hp := (mem_children d.last).1
  rw [(hc _ hp).1,oRhs,(Ladder.frozen d.std d.len d.zero d.fixed (by simp [mask]) hc hp).1,
    d.map hc,sumN_snoc]

theorem valid (hc : Socket.Partial P p σ) (hi : 0 < i) (hi' : i < p) :
    ValidAt P σ i ↔ ValidAt P (valuation P) i := by
  have hh := Ladder.frozen d.std d.len d.zero d.fixed (by simp [mask]) hc hi'
  have he (j) (hj : j ∈ children P i) : cnt P σ i j = cnt P (valuation P) i j :=
    d.data hc (d.internal hi hj).1 (d.internal hi hj).2
  unfold ValidAt cvals
  rw [hh.1,hh.2 (by simp [mask,hi.ne',hi'.ne]),List.map_congr_left he]
end Prefix

theorem cut_valid (h : Cut N p) (hi : i < p) :
    ValidAt N (valuation N) i ↔ ValidAt (N.take (p+1)) (valuation N) i := by
  unfold ValidAt cvals
  rw [List.map_congr_left (fun _ hj => h.cnt_eq (ρ:=valuation N) hi hj),h.kids hi]

#print axioms Prefix.value
#print axioms Prefix.valid
end Direct
end Ytosk.Inverse.ThirdRow
