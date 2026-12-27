import Inverse.VaultTagCopies

/-! # Removing the two terminal columns after arbitrary groups at height zero -/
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

theorem packed_zero (hc : Candidate 0 D) (hd : Peak.Inside 0 D.1) (ih : Earlier D) :
    ∃ L, Placed 0 L ∧ D.1 = Tags.stem L ++ rest 0 D.1 := by
  have hr : Limit.Core D :=
    ⟨hc.regular.atomic,TRIO.seqlex_trans (Search.lex_iff.mp (by decide :
      Search.lex Series.summit (Peak.bottom 0).1 = true)) hd.1,hc.regular.free,hc.regular.final⟩
  rcases hc.place with ⟨hk,_⟩|⟨W,h,c,Q,he,hc'⟩
  · contradiction
  have hs : Peak.skip (c::Q) = c::Q := by rcases hc' with rfl|rfl|rfl|rfl <;> rfl
  refine ⟨_,(Gaps.base_high hr ih h).2,?_⟩
  rw [Peak.rest_high he,hs,he]
  simp [Groups.pack,Groups.chain,Tags.stem,Tags.tile_eq,show Groups.stem 0 = [(0,0,0),(1,1,1)] from rfl]

theorem certify (hc : Candidate k D) (ih : Earlier D) (hm : Remaining.At D.1) : Correct D := by
  apply BMRank.of_tree
  apply Forest.certify ih hc.regular.atomic _ hm
  rw [← Weak.atomic_root hc.regular.atomic D.2.1 D.2.2]
  exact hm.1

theorem terminals (hc : Candidate 0 D) (hd : Peak.Inside 0 D.1) (ih : Earlier D)
    (hf : rest 0 D.1 = [(2,0,0)] ∨ rest 0 D.1 = [(2,1,0)]) : Correct D := by
  obtain ⟨L,h,he⟩ := packed_zero hc hd ih
  have hs : standard D.1 := D.2
  apply certify hc ih
  rcases hf with hf|hf <;> rw [hf] at he <;> rw [he] at hs ⊢
  · exact Tags.bounds h hs
  exact Tags.Diagonal.bounds h hs

def filtered (M : Mat) :=
  remaining M && (!level 0 M || decide (rest 0 M ≠ [(2,0,0)] ∧ rest 0 M ≠ [(2,1,0)]))

theorem filter_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : filtered D.1 = true := by
  rw [filtered,restrict hc hd ih hn,Bool.true_and]
  by_cases hh : level 0 D.1 = true
  · have he := hh
    simp only [level,Bool.and_eq_true,Search.lex_iff] at he
    obtain rfl := Peak.index_unique hd (show Peak.Inside 0 D.1 from he.1)
    rw [hh,Bool.not_true,Bool.false_or,decide_eq_true_eq]
    exact not_or.mp (fun hf => hn (terminals hc hd ih hf))
  simp [hh]

theorem complete_iff_filtered :
    Complete ↔ ∀ M, filtered M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_remaining.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (filter_of hc hd ih hn))))

#print axioms terminals
#print axioms complete_iff_filtered
end Rise
end Ytosk.Inverse.Vault.Replay

