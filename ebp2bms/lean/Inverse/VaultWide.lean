import Inverse.VaultHighExact

/-! # Every remaining first failure has at least two columns beyond its groups -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Rise
open Groups (pack label Placed)
open Peak (rest level witness)

theorem core (hc : Candidate k D) (hd : Peak.Inside k D.1) : Limit.Core D := by
  have he : TRIO.seqlex Series.summit D.1 := by
    cases k with
    | zero => exact TRIO.seqlex_trans (Search.lex_iff.mp (by decide : Search.lex Series.summit
        (Peak.bottom 0).1 = true)) hd.1
    | succ k =>
      have hm : rank (A 0) ≤ rank (A k) := by
        have hh : StrictMono (fun j => rank (A j)) :=
          strictMono_nat_of_lt_succ fun j => (Peak.left (j+1)).trans (Peak.right (j+1))
        exact hh.monotone (Nat.zero_le _)
      exact TRIO.seqlex_trans (Search.lex_iff.mp (by decide : Search.lex Series.summit
        (A 0).1 = true)) (Peel.lex.mp ((hm.trans_lt (Peak.left (k+1))).trans (Peel.lex.mpr hd.1)))
  exact ⟨hc.regular.atomic,he,hc.regular.free,hc.regular.final⟩

theorem final_column {c : Nat × Nat × Nat} {L : Tags.Segment} (h : Placed k L) (hs : standard (Groups.chain k L ++ [c]))
    (hc : c = (1,1,1) ∨ c = (2,0,0) ∨ c = (2,1,0)) : Remaining.At (Groups.chain k L ++ [c]) := by
  rcases hc with rfl|rfl|rfl
  · exact Incline.bounds h hs
  · cases k with
    | zero => exact Tags.bounds h hs
    | succ k => exact Incline.Horizontal.bounds h (by omega) hs
  cases k with
  | zero => exact Tags.Diagonal.bounds h hs
  | succ k => exact Incline.Diagonal.bounds h (by omega) hs

theorem long_rest (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : 2 ≤ (rest k D.1).length := by
  have hh := rest_gt hc hd ih hn
  rcases hc.place with ⟨_,_,Q,he,hq⟩|⟨W,h,c,Q,he,hc'⟩
  · rw [Peak.rest_low he,List.length_cons]
    exact Nat.succ_le_succ (List.length_pos_iff.mpr hq)
  have hs : Peak.skip (c::Q) = c::Q := by rcases hc' with rfl|rfl|rfl|rfl <;> rfl
  rw [Peak.rest_high he,hs] at hh ⊢
  cases Q with
  | cons => simp
  | nil =>
    exfalso
    rcases hc' with rfl|ht
    · exact (show Search.lex tailM [(1,1,0)] ≠ true by decide) (Search.lex_iff.mpr hh)
    have hp := (Gaps.base_high (core hc hd) ih h).2
    apply hn
    apply certify hc ih
    rw [he]
    exact final_column hp (he ▸ D.2) ht

def pending (M : Mat) :=
  filtered M && (List.range ((M.length-2)/3+1)).any
    (fun k => level k M && decide (2 ≤ (rest k M).length))

theorem pending_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : pending D.1 = true := by
  have hl := Peak.length_bound hc
  simp only [pending,Bool.and_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨filter_of hc hd ih hn,k,by omega,Peak.level_of hc hd,long_rest hc hd ih hn⟩

theorem complete_iff_pending :
    Complete ↔ ∀ M, pending M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_filtered.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (pending_of hc hd ih hn))))

#print axioms long_rest
#print axioms complete_iff_pending
end Rise
end Ytosk.Inverse.Vault.Replay

