import Inverse.VaultLocal

/-! # A computable witness test for the remaining global statement -/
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

namespace Peak

def level (k : Nat) (M : Mat) : Bool :=
  Search.lex (bottom k).1 M && Search.lex M (A k).1 &&
  decide (M.take (1+3*k) = (Snoc.first k).1)

theorem level_of (hc : Candidate k D) (hd : Inside k D.1) : level k D.1 = true := by
  have he : (Snoc.first k).1.length = 1+3*k := by
    change (expand SRO k).length = _
    rw [expand_SRO_eq,Mlen_length]
  obtain ⟨N,_,hn⟩ := has_prefix hc
  rw [level,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨Search.lex_iff.mpr hd.1,Search.lex_iff.mpr hd.2⟩,by rw [hn,← he,List.take_left]⟩

def columnOK (M : Mat) (i : Nat) : Bool :=
  decide (col M i ≠ (1,0,0)) &&
  (i == 0 || (decide (0 < entry M 0 i) && !Search.lex (M.drop i) Grove.Peak.band)) &&
  decide (col M i = (1,1,0) →
    col M (i+1) = (2,2,1) ∧ i+2 < M.length ∧
    (col M (i+2) = (3,2,1) ∨
      col M (i+2) = (3,2,0) ∧ i+3 < M.length ∧ 3 ≤ entry M 0 (i+3)))

theorem column_of (hc : Candidate k D) (hi : i < D.1.length) : columnOK D.1 i = true := by
  simp only [columnOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨hc.regular.free _ hi,?_⟩,hc.follows _ hi⟩
  rcases Nat.eq_zero_or_pos i with hz|hz
  · exact .inl hz
  refine .inr ⟨hc.regular.atomic.2 _ hz hi,?_⟩
  have hh := Weak.Blocks.drop hc.clean hi hz
  cases h : Search.lex (D.1.drop i) Grove.Peak.band with
  | false => rfl
  | true => exact (hh (Search.lex_iff.mp h)).elim

/-- A necessary condition for a least disagreement. The test may retain
additional matrices, which causes no loss in the equivalence below. -/
def eligible (M : Mat) : Bool :=
  Locate.accepts M && decide (col M (M.length-1) ≠ (1,1,0)) &&
    (List.range M.length).all (columnOK M) &&
    (List.range ((M.length-2)/3+1)).any (fun k => level k M)

theorem eligible_of (hc : Candidate k D) (hd : Inside k D.1) : eligible D.1 = true := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    List.mem_range]
  have hl := length_bound hc
  exact ⟨⟨⟨Locate.accepts_iff.mpr D.2,hc.regular.final⟩,fun _ h => column_of hc h⟩,
    k,by omega,level_of hc hd⟩

def witness (M : Mat) (n j : Nat) : Bool :=
  let t := evaluate M
  let u := evaluate (expand M j)
  isOT t && decide (n+2 ≤ j) && decide (fs t (natT n) ≤ u) && decide (u < t)

theorem witnessed : (∀ n, ∃ j, witness M n j = true) ↔ Remaining.At M := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨_,⟨⟨ho,_⟩,_⟩,_⟩ := h 0
    refine ⟨ho,fun n => ?_⟩
    obtain ⟨j,⟨⟨_,hl⟩,hd⟩,hu⟩ := h n
    exact ⟨j,hl,hd,hu⟩
  rintro ⟨ho,h⟩ n
  obtain ⟨j,hl,hd,hu⟩ := h n
  exact ⟨j,⟨⟨ho,hl⟩,hd⟩,hu⟩

theorem complete_iff_witness :
    Complete ↔ ∀ M, eligible M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · intro h M hm
    have hh : standard M := Locate.accepts_iff.mp (by
      simp only [eligible,Bool.and_eq_true] at hm
      exact hm.1.1.1)
    let B : trio.State := ⟨M,hh⟩
    obtain ⟨k,hk⟩ := unbounded B
    have ht := earlier h (edge.endpoint k) B (BMRank.rank_lt_iff.mp (hk.trans_lt (edge.lower_rank k)))
    apply witnessed.mpr
    have hn : M ≠ [] := by
      intro he
      rw [he] at hm
      exact (by decide : eligible [] ≠ true) hm
    exact Stack.bounds ht.cut (A:=B) .refl hn
  intro h
  exact complete_iff_local.mpr fun _ _ hd hc => witnessed.mp (h _ (eligible_of hc hd))

theorem example_kept : eligible [(0,0,0),(1,1,1),(2,1,0),(3,1,0)] = true := by decide
theorem example_step : witness [(0,0,0),(1,1,1),(2,1,0),(3,1,0)] 0 2 = true := by decide

#print axioms complete_iff_witness
end Peak
end Ytosk.Inverse.Vault.Replay
