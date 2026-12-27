import Inverse.VaultGuard
import Inverse.VaultRiseCut

/-! # The stronger, decidable restriction at every height -/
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
open Peak (rest level firstOK length_bound residual witness)

theorem prefix_std (ha : Atomic P) (hm : P.take 3 = Mlen 3)
    (hs : standard (P ++ [(1,1,1)])) : standard (P ++ tailM) :=
  end_path (at_middle ha hm (first_leg (at_head ha hm hs)))

theorem marker (k : Nat) : Guard.Ready columns arg (A k).1 := by
  refine ⟨standard_at k,?_,?_,?_,?_⟩ <;> rw [Gaps.first_arg k]
  · exact (larger k).le
  · exact large k z
  · exact Markers.top_ot k
  · exact edge.valid k

theorem packed {W : List Mat} (gate : Gaps.Gate (pack k W)) (h : Placed k (W.map label))
    (hn : 0 < k ∨ W ≠ []) : Guard.Ready columns arg (pack k W) := by
  have s := gate.base.seed
  have hp : standard (pack k W) := ⟨s.tree.data.1,s.tree.data.2.1⟩
  have hb := (Peak.pack_large hp h hn).le
  have hs := prefix_std s.atomic (Peak.pack_first k W hn) gate.ext
  exact ⟨hs,hb,s.rawLarge,s.tree.data.2.2.ot,transfer edge.ot hb s.tree.data.2.2.ot (gate.big _)⟩

theorem rest_gt (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hnc : ¬ Correct D) : TRIO.seqlex tailM (rest k D.1) := by
  have hr : Limit.Core D := by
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

  have ha := hc.regular.atomic
  rcases hc.place with ⟨hk,_,Q,he,_⟩|⟨W,h,c,Q,he,hc⟩
  · rw [Peak.rest_low he]
    obtain _|k := k
    · contradiction
    exact Guard.after edge.row ha ih hnc (Forest.base (k+1)).1 (by simp) he (marker k)
  have hs : Peak.skip (c::Q) = c::Q := by rcases hc with rfl|rfl|rfl|rfl <;> rfl
  rw [Peak.rest_high he,hs]
  by_cases hn : 0 < k ∨ W ≠ []
  · have gate := (Gaps.branch hr ih h).1
    exact Guard.after edge.row ha ih hnc gate.base.seed.atomic.1 (by simp) he
      (packed gate (Gaps.base_high hr ih h).2 hn)
  push Not at hn
  obtain ⟨hk,rfl⟩ := hn
  rw [Nat.eq_zero_of_le_zero hk] at hd he
  have hh := TRIO.seqlex_trans (Search.lex_iff.mp (by decide : Search.lex
    (pack 0 [] ++ tailM) (Peak.bottom 0).1 = true)) hd.1
  rwa [he,TRIO.seqlex_append_cancel] at hh

def remaining (M : Mat) :=
  residual M && Search.lex roof.1 M && Guard.clearFor columns arg M &&
  (List.range ((M.length-2)/3+1)).any (fun k => level k M && Search.lex tailM (rest k M))

theorem restrict (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hnc : ¬ Correct D) : remaining D.1 = true := by
  have hh := (Peak.unresolved hc hd ih).resolve_right hnc
  have he : Search.lex roof.1 D.1 = true := by
    by_contra hn
    exact hnc (rank_all D (fun h => hn (Search.lex_iff.mpr h)))
  have hl := length_bound hc
  simp only [remaining,Bool.and_eq_true,List.any_eq_true,List.mem_range]
  exact ⟨⟨⟨hh,he⟩,Guard.clear_of edge.row hc.regular.atomic ih hnc⟩,
    k,by omega,Peak.level_of hc hd,Search.lex_iff.mpr (rest_gt hc hd ih hnc)⟩

theorem complete_iff_remaining :
    Complete ↔ ∀ M, remaining M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · intro h M hm
    simp only [remaining,Bool.and_eq_true] at hm
    exact Peak.complete_iff_residual.mp h M hm.1.1.1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  have hm := Peak.witnessed.mp (h _ (restrict hc hd ih hn))
  apply hn
  apply BMRank.of_tree
  apply Forest.certify ih hc.regular.atomic _ hm
  rw [← Weak.atomic_root hc.regular.atomic D.2.1 D.2.2]
  exact hm.1

#print axioms rest_gt
#print axioms complete_iff_remaining
end Rise
end Ytosk.Inverse.Vault.Replay
