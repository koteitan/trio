import Inverse.OmegaBundleChecked

/-! # A single cofinal test at each positive successor of the original map -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next Domain zero omegaIndex)
open Googology.Goals
namespace Deeper
open Grove.Diagonal (roof ceiling segment)
open OmegaTower (source)
open OmegaTower.Bundle (origin)
variable {k m : Nat} {x : T} {α : Term} {M : Mat}
open Extension (raw)
open TrioStd TrioCofPsi
open SuccTower (base_gt)
variable {u : Nat → exbOT.State} {f : Nat → (bmsAllL 2).State}

noncomputable def srcRank (a : exbOT.State) := Rewrite.rank Term.exbOT_wf a
noncomputable def dstRank (C : (bmsAllL 2).State) := Rewrite.rank (bmsAllL_wf 2) C

structure Test (X : exbE0.State) (u : Nat → exbOT.State) (f : Nat → (bmsAllL 2).State) : Prop where
  admissible : ∀ n, Admits (u n)
  output : ∀ n, toBMS (u n) = f n
  lower : ∀ n, readTerm (member X n).1 < readTerm (u n).1
  upper : ∀ n, readTerm (u n).1 < readTerm (trioSource (next X)).1

theorem reach (ha : Admits a) (hb : Admits b) :
    TransGen (bmsAllL 2).Rel (toBMS a) (toBMS b) ↔ readTerm a.1 < readTerm b.1 := by
  obtain ⟨D,g⟩ := admits_iff.mp ha
  obtain ⟨E,h⟩ := admits_iff.mp hb
  rw [g.goal,h.goal,g.reach h,source_reach]

theorem member_old (X : exbE0.State) (n : Nat) : Admits (member X n) :=
  .inl (Graph.old (member_dom X n)).range

theorem original_old (X : exbE0.State) : Admits (trioSource X) :=
  .inl (Graph.old (Extension.source X)).range

namespace Test
variable (h : Test X u f)
include h
theorem term_eq : srcRank (trioSource (next X)) = ⨆ n, Order.succ (srcRank (u n)) := by
  simp only [srcRank,Rewrite.rank_def]
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨_,_,n,rfl⟩
    have hl := rank_lt_of_transGen ((source_reach _ _).mpr (h.lower n))
    exact (Order.succ_le_succ hl.le).trans (Ordinal.le_iSup _ n)
  exact Ordinal.iSup_le fun n => Order.succ_le_of_lt
    (rank_lt_of_transGen ((source_reach _ _).mpr (h.upper n)))

theorem covers (C : (bmsAllL 2).State)
    (hr : (bmsAllL 2).Rel C (exbToTrio (trioSource (next X)))) :
    ∃ n, TransGen (bmsAllL 2).Rel C (f n) := by
  rw [← Extension.raw_source _ (base_gt X)] at hr
  obtain ⟨n,hn⟩ := Extension.cofinal _ C hr
  have hl := (reach (member_old X n) (h.admissible n)).mpr (h.lower n)
  rw [Pair.goal (.inl (.old (member_dom X n))),h.output] at hl
  refine ⟨n,?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hn with he|he
  · rw [← he];exact hl
  exact he.trans hl

theorem matrix_eq : dstRank (exbToTrio (trioSource (next X))) = ⨆ n, Order.succ (dstRank (f n)) := by
  simp only [dstRank,Rewrite.rank_def]
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨C,hc⟩
    obtain ⟨n,hn⟩ := h.covers C hc
    exact (Order.succ_le_succ (rank_lt_of_transGen hn).le).trans (Ordinal.le_iSup _ n)
  apply Ordinal.iSup_le
  intro n
  have hl := (reach (h.admissible n) (original_old (next X))).mpr (h.upper n)
  rw [h.output,original_goal _ (base_gt X)] at hl
  exact Order.succ_le_of_lt (rank_lt_of_transGen hl)

theorem rank_iff : TrioRankAt (next X) ↔
    (∀ i, ∃ j, dstRank (f i) ≤ srcRank (u j)) ∧
    (∀ i, ∃ j, srcRank (u i) ≤ dstRank (f j)) := by
  change dstRank _ = srcRank _ ↔ _
  rw [h.matrix_eq,h.term_eq,le_antisymm_iff]
  simp only [Ordinal.iSup_le_iff,Order.succ_le_iff,Ordinal.lt_iSup_iff,Order.lt_succ_iff]

end Test

def sample (X : exbE0.State) (n : Nat) := exbOT.step (member X (n+1)) 0

theorem sample_test (hx : X.1 ≠ .nil) : Test X (sample X) (fun n => asGoal (sample X n)) := by
  have hb (n : Nat) : Range (sample X n) :=
    .inr (.inr ⟨_,member_dom X (n+1),LinkCell.Aligned.ne,0,rfl⟩)
  refine ⟨fun n => .inl (hb n),fun n => old_goal (hb n),?_,?_⟩
  · intro n
    rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hx with hd|hd
    · obtain ⟨Y,he,_⟩ := previous X hd
      obtain rfl : X = next Y := Subtype.ext he
      exact (Point.succ Y n 0).above.1
    exact mid hd _ _
  intro n
  apply (source_reach _ _).mp
  have hh : exbOT.Rel (sample X n) (member X (n+1)) := ⟨LinkCell.Aligned.ne,0,rfl⟩
  exact .tail (.single hh) ⟨(by intro h;cases h),n+1,rfl⟩

def probe (n : Nat) : Input := ⟨n,0,2⟩
theorem probe_test : Test omegaIndex (fun n => (probe n).term) (fun n => embed (probe n).out) := by
  refine ⟨fun n => (probe n).pair.admits,fun n => (probe n).pair.goal,?_,?_⟩
  · intro n
    have h := Joined.levels omegaIndex (Nat.lt_succ_self n)
    refine h.trans ?_
    change readTerm (member omegaIndex (n+1)).1 < _
    rw [← one_eq]
    exact inc n 0 (by decide : 1 < 2)
  intro n
  exact ((source_reach _ _).mp (.single (probe n).rel)).trans ((read_lt _ _).mpr (probe n).lt)

theorem probe_matrix (n : Nat) : (probe n).out.1 = OmegaTower.base n ++
    [(n+2,1,0),(n+2,1,0),(1,1,1)] := by
  change OmegaTower.Bundle.mat n 2 0 1 = _
  rw [OmegaTower.Bundle.mat,OmegaTower.Bundle.row,List.append_assoc];rfl

theorem probe_term (n : Nat) : readTerm (probe n).term.1 =
    psi z (tower wT (mulT Lift.W 2) (n+1)) z := OmegaTower.Bundle.actual n 2

#print axioms Test.rank_iff
#print axioms sample_test
#print axioms probe_test


def Interlaced (u : Nat → exbOT.State) (f : Nat → (bmsAllL 2).State) :=
    (∀ i, ∃ j, dstRank (f i) ≤ srcRank (u j)) ∧
    (∀ i, ∃ j, srcRank (u i) ≤ dstRank (f j))

theorem original_iff :
    (∀ X : exbE0.State, X.1 ≠ .nil → TrioRankAt X) ↔
    Interlaced (fun n => (probe n).term) (fun n => embed (probe n).out) ∧
    ∀ X : exbE0.State, Term.tw < X.1 → Interlaced (sample X) (fun n => asGoal (sample X n)) := by
  constructor
  · intro h
    refine ⟨probe_test.rank_iff.mp (h _ (base_gt _)),fun X hx => ?_⟩
    exact (sample_test (X:=X) (fun he => Term.not_lt_nil _ (he ▸ hx))).rank_iff.mp (h _ (base_gt _))
  rintro ⟨hw,hh⟩
  apply trioSource_rank_reduction.mpr
  intro Y hy hd
  obtain ⟨X,he,_⟩ := previous Y hd
  obtain rfl : Y = next X := Subtype.ext he
  rcases Term.lt_trichotomy X.1 Term.tw with hx|hx|hx
  · have ht : Term.tw = (next X).1 :=
      eq_addT_t1_of_between hx (Term.le_iff_lt_or_eq.mpr (.inl hy))
    exact (Term.lt_irrefl _ (ht ▸ hy)).elim
  · obtain rfl : X = omegaIndex := Subtype.ext hx
    exact probe_test.rank_iff.mpr hw
  exact (sample_test (X:=X) (fun he => Term.not_lt_nil _ (he ▸ hx))).rank_iff.mpr (hh X hx)

#print axioms original_iff
end Deeper
end Ytosk.Inverse.Index.NextLayer

