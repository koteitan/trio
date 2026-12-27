import Inverse.VaultReturn

/-! # Separation at an interior tag, including after a return to depth one -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

structure Zone (N P : Mat) (L : Segment) (M : Mat) (ρ : Valn) : Prop where
  ground : Woods.Ground N (P ++ tile L) M 1
  view : BandView N (P.length+1) 2 1 L ρ
  tag : col N P.length = (1,1,1)

theorem size (P : Mat) (L : Segment) : (P ++ tile L).length = P.length+1+(pieces L).length := by
  simp [Vault.Tags.tile_eq];omega

theorem len (P : Mat) (L : Segment) (M : Mat) :
    (P ++ block L M).length = (P ++ tile L).length+M.length := by
  rw [block,← List.append_assoc,List.length_append,lift_length]

theorem zone (he : N = P ++ block L M ++ row L M n) (h : Placed k L) (ht : Tree M x)
    (hc : Cons N ρ) : Zone N P L M ρ := by
  let Q := P ++ tile L
  have hr : Q.length = P.length+1+(pieces L).length := by simp [Q,Vault.Tags.tile_eq];omega
  have eq : N = Q ++ liftBy 2 M ++ row L M n := by rw [he,block,← List.append_assoc]
  have hh : Q.length+M.length = (Q ++ liftBy 2 M).length := by simp [lift_length]
  have hg : Woods.Ground N Q M 1 := by
    refine ⟨by rw [eq,hh];simp,?_,by omega,Tower.inv ht,?_⟩
    · rw [eq,hh,List.take_left,slice_shift,lift_shift]
    intro hh'
    rw [eq,hh,show entry (Q ++ liftBy 2 M ++ row L M n) 0 (Q ++ liftBy 2 M).length =
      entry (row L M n) 0 0 from Blocks.ent_right _ _ 0 0]
    cases n with
    | zero => rw [eq,hh,show row L M 0 = [] from rfl,List.append_nil] at hh';omega
    | succ n => rw [row_succ];exact le_rfl
  refine ⟨hg,?_,?_⟩
  · have hu : Q.length < N.length → entry N 0 Q.length ≤ 2 := by
      intro hl
      rcases Nat.eq_zero_or_pos M.length with hh'|hh'
      · simpa [hh'] using (hg.next (by omega)).trans (by decide : 1 ≤ 2)
      have hj := hg.at_row hh'
      rw [hg.inv.e00,Nat.add_zero] at hj
      exact hj.le
    let A := P ++ [(1,1,1)]
    have ha : A.length = P.length+1 := by simp [A]
    rw [← ha]
    have hq : Q = A ++ Groups.band 2 1 L := by simp [Q,A,Vault.Tags.tile_eq,Groups.original]
    have hb : A.length+(pieces L).length = Q.length := by rw [hr,ha]
    refine Vault.OpenBand.band_view ?_ (by have := hg.size;omega) (by rw [hb];exact hu) h.1 hc
    rw [hb,eq,List.append_assoc,List.take_left,hq]
  rw [he,List.append_assoc];exact Blocks.col_right P (block L M ++ row L M n) 0

theorem Zone.locality (h : Zone N P L M ρ) (hi : P.length ≤ i)
    (hl : i < (P++block L M).length) (hu : upg N i = some j) : P.length < j := by
  rw [len] at hl
  rcases hi.eq_or_lt with rfl|hi
  · exact ((upg_e12 hu).2 (e2_of_col h.tag)).elim
  rcases lt_or_ge i (P++tile L).length with he|he
  · rw [size] at he
    exact h.view.safe i j hi he hu
  exact (show P.length < (P++tile L).length by rw [size];omega).trans_le (h.ground.source he hl hu).1

include d ht

theorem forward (he : N = P ++ row L M n) (hc : Cons N ρ)
    (hi : P.length ≤ i) (hl : i < N.length) (hu : upg N i = some j) : P.length < j := by
  induction n generalizing P with
  | zero => rw [he,show row L M 0 = [] from rfl,List.append_nil] at hl;omega
  | succ n ih =>
    rw [row_succ,← List.append_assoc] at he
    rcases lt_or_ge i (P++block L M).length with hh|hh
    · exact (zone he d ht hc).locality hi hh hu
    exact lt_of_le_of_lt (by rw [List.length_append];omega) (ih he hh)

theorem floor_row (he : N = P ++ row L M n) (hc : Cons N ρ)
    (hi : P.length ≤ i) (hl : i < N.length) : 0 < entry N 0 i := by
  induction n generalizing P with
  | zero => rw [he,show row L M 0 = [] from rfl,List.append_nil] at hl;omega
  | succ n ih =>
    rw [row_succ,← List.append_assoc] at he
    rcases lt_or_ge i (P++block L M).length with hh|hh
    · have g := zone he d ht hc
      rw [len] at hh
      rcases hi.eq_or_lt with rfl|hi
      · rw [e0_of_col g.tag];decide
      rcases lt_or_ge i (P++tile L).length with hf|hf
      · rw [size] at hf;exact (by decide : 0 < 2).trans_le (g.view.past i hi hf)
      exact (by decide : 0 < 1).trans (g.ground.at_row_pos hf hh)
    exact ih he hh

#print axioms forward
end Free
end Projection
end Ytosk.Inverse.Incline
