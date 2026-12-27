import Inverse.VaultMatch
import Inverse.VaultResidual

/-! # Excision at every certified interior prefix, uniformly in the suffix -/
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

namespace Guard
open Inlay.Sub (initial)
variable {S : Nat → Mat} {u : T}

def test (S : Nat → Mat) (u : T) (P : Mat) : Bool :=
  Locate.accepts (P ++ panel 1 (S 1)) && decide (Inlay.arg ≤ Snoc.arg P) &&
  (summands (Snoc.arg P)).all (fun q => decide (Om one ≤ q)) &&
  isOT (psi z (Snoc.arg P) z) && isOT (initial.val (Snoc.arg P) u)

structure Ready (S : Nat → Mat) (u : T) (P : Mat) : Prop where
  std : standard (P ++ panel 1 (S 1))
  large : Inlay.arg ≤ Snoc.arg P
  high : Limit.High (Snoc.arg P)
  base : isOT (psi z (Snoc.arg P) z) = true
  top : isOT (initial.val (Snoc.arg P) u) = true

theorem test_iff : test S u P = true ↔ Ready S u P := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Locate.accepts_iff]
  exact ⟨fun ⟨⟨⟨⟨hs,hb⟩,hl⟩,ho⟩,ht⟩ => ⟨hs,hb,hl,ho,ht⟩,
    fun h => ⟨⟨⟨⟨h.std,h.large⟩,h.high⟩,h.base⟩,h.top⟩⟩

theorem Ready.prefix_std (h : Ready S u P) : standard P := by
  simpa using Sibling.take (i:=P.length) h.std

theorem Ready.close (h : Ready S u P) (hr : Row S u) (ha : Atomic P) (ht : Certified P) :
    After.Closed P (P ++ panel 1 (S 1)) (initial.arg (Snoc.arg P) u) := by
  unfold Certified at ht
  rw [Weak.eval_atomic ha h.prefix_std.1 h.prefix_std.2,← sp_eq_spArg,
    sp_fold (Snoc.arg P) z h.base] at ht
  exact hr.outer ⟨⟨ha,ht,isOT_arg h.base,h.high⟩,rfl⟩ h.large h.std h.top

theorem interior (hr : Row S u) (ha : Atomic D.1) (ih : Earlier D) (hp : 0 < i) (hi : i < D.1.length)
    (h : Ready S u (D.1.take i)) (hl : ¬ TRIO.seqlex (panel 1 (S 1)) (D.1.drop i)) : Correct D := by
  let P := D.1.take i
  let B : trio.State := ⟨P,h.prefix_std⟩
  have hat : Atomic P := by
    refine ⟨List.length_pos_iff.mp (by simp [P,hp,hi.le]),fun j hj hj' => ?_⟩
    simp only [P,List.length_take,lt_min_iff] at hj'
    rw [show P = D.1.take i from rfl,entry_take _ _ hj'.1]
    exact ha.2 _ hj hj'.2
  have hn : D.1.drop i ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop];omega)
  have he : P ++ D.1.drop i = D.1 := List.take_append_drop _ _
  have hb : TRIO.seqlex B.1 D.1 := he ▸ TRIO.seqlex_prefix hn P
  have ht := (h.close hr hat (ih B (BMRank.rank_lt_iff.mp (Peel.lex.mpr hb)))).seed.tree
  let C : trio.State := ⟨P ++ (panel 1 (S 1)),h.std⟩
  have hu : rank D ≤ rank C := by
    apply Criterion.lex_le
    change ¬ TRIO.seqlex (P ++ (panel 1 (S 1))) D.1
    rwa [← show P ++ D.1.drop i = D.1 from he,TRIO.seqlex_append_cancel]
  apply BMRank.of_tree
  rcases hu.eq_or_lt with he|he
  · rw [Common.injective he];exact ht.path C rfl .refl
  exact ht.path C rfl (BMRank.rank_lt_iff.mp he).to_reflTransGen


def clearFor (S : Nat → Mat) (u : T) (M : Mat) :=
  (List.range M.length).all fun i =>
    i == 0 || !test S u (M.take i) || Search.lex (panel 1 (S 1)) (M.drop i)

theorem clear_of (hr : Row S u) (ha : Atomic D.1) (ih : Earlier D) (hc : ¬ Correct D) :
    clearFor S u D.1 = true := by
  simp only [clearFor,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Search.lex_iff]
  intro i hi
  by_cases hz : i = 0
  · exact .inl (.inl hz)
  cases hs : test S u (D.1.take i) with
  | false => exact .inl (.inr rfl)
  | true =>
    right
    by_contra hl
    exact hc (interior hr ha ih (Nat.pos_of_ne_zero hz) hi (test_iff.mp hs) hl)


theorem after (hr : Row S u) (ha : Atomic D.1) (ih : Earlier D) (hc : ¬ Correct D)
    (hp : P ≠ []) (hn : N ≠ []) (he : D.1 = P ++ N) (h : Ready S u P) :
    TRIO.seqlex (panel 1 (S 1)) N := by
  have hh := clear_of hr ha ih hc
  rw [he] at hh
  have hl : P.length < (P++N).length := by simp [List.length_pos_iff.mpr hn]
  have ht := List.all_eq_true.mp hh P.length (List.mem_range.mpr hl)
  simpa [List.length_pos_iff.mpr hp |>.ne',test_iff.mpr h,Search.lex_iff] using ht

def Exposed (M : Mat) := ∀ {S u}, Row S u → clearFor S u M = true

theorem complete_iff :
    Complete ↔ ∀ M, Peak.residual M = true → Exposed M → Remaining.At M := by
  refine ⟨fun h M hm _ => Peak.witnessed.mp (Peak.complete_iff_residual.mp h M hm),?_⟩
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  rcases Peak.unresolved hc hd ih with hu|hu
  · by_contra hn
    have hm := h _ hu (fun hr => clear_of hr hc.regular.atomic ih hn)
    apply hn
    apply BMRank.of_tree
    apply Forest.certify ih hc.regular.atomic _ hm
    rw [← Weak.atomic_root hc.regular.atomic D.2.1 D.2.2]
    exact hm.1
  exact hu

#print axioms complete_iff
#print axioms after
end Guard
end Ytosk.Inverse.Vault.Replay
