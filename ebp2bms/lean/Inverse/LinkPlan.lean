import Inverse.LinkPair

/-! # The lowered tip, with or without a marker from an earlier add unit -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace LinkFirst
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}
open Principal (standard)
open Sibling
variable {t q l : Nat} {ρ : Valn}

def suffix (d r n : Nat) (Q : Mat) := stop d (r-1) n ++ Q

inductive Plan : Mat → Nat → T → T → T → Nat → Nat → Mat → Prop
  | single {K : List (Mat × T)} (hk : Placed 0 K) (a : T) :
      Plan (block 0 K) 0 a (add a (unit K)) a 2 1 []
  | two {L K : List (Mat × T)} (hd : Placed 0 L) (hk : Placed 0 K) (j : Nat) (a : T) :
      Plan (block j L ++ block (j+1) K) j a (add (add a (unit L)) (unit K)) (add a (unit L))
        ((j+1)*2+2) (j+1+1) (tailBlock j L)
  | cons {N Q : Mat} {j d r : Nat} {L : List (Mat × T)} {a s x : T}
      (hd : Placed 0 L) (h : Plan N (j+1) (add a (unit L)) s x d r Q) :
      Plan (block j L ++ N) j a s x d r Q

theorem Plan.positive (h : Plan M j a s x d r Q) : 0 < r := by
  induction h with
  | single => decide
  | two => omega
  | cons _ _ ih => exact ih

theorem Plan.std (h : Plan M j a s x d r Q) (n : Nat)
    (hs : Principal.standard (P ++ M ++ rail d r (n+1))) :
    Principal.standard (P ++ M ++ suffix d r n Q) := by
  induction h generalizing P with
  | single =>
    rw [suffix,List.append_nil,stop,← List.append_assoc]
    rw [rail_append,← List.append_assoc] at hs
    exact Levels.lower_index_all (by omega) hs (by decide)
  | two hd hk j =>
    rw [← List.append_assoc] at hs
    simpa only [suffix,lastPart,Nat.add_sub_cancel,List.append_assoc] using replay_stop hk hs
  | cons hd _ ih =>
    rw [← List.append_assoc] at hs ⊢
    exact ih hs

theorem part_high (hk : Placed 0 K) (hi : 0 < i) (hl : i < (lastPart j n K).length) :
    j*2 < entry (lastPart j n K) 0 i := by
  by_cases he : i < (block j K).length
  · rw [lastPart,← entry_take _ _ he,List.take_left]
    exact (alone hk j z).later hi he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  rw [lastPart,Blocks.ent_right]
  simp only [lastPart,stop,List.length_append,List.length_singleton,rail_len] at hl
  rcases (show i ≤ n by omega).eq_or_lt with rfl|hh
  · rw [e0_of_col (end_col _ _ _)];omega
  rw [e0_of_col (stop_col hh)];omega

theorem one_read (hk : Placed 0 K) (a : T) (n : Nat) (ha : a = z) :
    Twin (lastPart 0 n K) 0 a (add a (unit K)) (tower (add a (unit K)) (Om a) n) := by
  refine ⟨by simp [lastPart,part_eq,tailBlock],by rw [lastPart,part_eq];rfl,
    ⟨1,by rw [lastPart,part_eq];rfl⟩,fun hi hl => part_high hk hi hl,unit_gt hk a,?_⟩
  intro P M ρ he hc hv ho hg
  rw [lastPart,← List.append_assoc] at he
  have h := make_row (Q := []) (by rw [List.append_nil];exact he) hk.1 hc (by simp)
  refine h.read hc hv ho hk rfl hg ?_
  rw [(hc _ h.len).2,vRhs,if_pos (e1_of_col h.tip),ha]

theorem two_read (hd : Placed 0 L) (hk : Placed 0 K) (a : T) (j n : Nat) :
    let x := add a (unit L)
    let s := add x (unit K)
    Twin (block j L ++ lastPart (j+1) n K ++ tailBlock j L) j a s (tower s (Om x) n) := by
  intro x s
  refine ⟨by simp [part_eq,tailBlock],by rw [part_eq];rfl,⟨1,by rw [part_eq];rfl⟩,
    ?_,(unit_gt hd a).trans (unit_gt hk x),?_⟩
  · intro i hi hi'
    by_cases hv : i < (block j L ++ lastPart (j+1) n K).length
    · rw [← entry_take _ _ hv,List.take_left]
      by_cases he : i < (block j L).length
      · rw [← entry_take _ _ he,List.take_left];exact (alone hd j a).later hi he
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      rw [List.length_append] at hv
      rw [Blocks.ent_right]
      exact lt_of_lt_of_le (by omega : j*2 < (j+1)*2) (deep hk (Nat.lt_of_add_lt_add_left hv))
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hv)
    rw [Blocks.ent_right]
    simp only [List.length_append,tailBlock,List.length_cons] at hi'
    cases i with
    | zero => exact Nat.lt_succ_self _
    | succ i => exact Nat.lt_of_succ_lt (band_min (by omega : i < (band (j*2+2) (j+1) L).length))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc,← List.append_assoc] at he
  obtain ⟨r,q,t,h⟩ := make_double he hd.1 hk hc
  exact h.value hc hv ha hd hk rfl rfl hg

theorem Plan.twin (h : Plan M j a s x d r Q) (ha : j = 0 → a = z) (n : Nat) :
    Twin (M ++ suffix d r n Q) j a s (tower s (Om x) n) := by
  induction h with
  | single hk a =>
    rw [suffix,List.append_nil]
    exact one_read hk a n (ha rfl)
  | two hd hk j a =>
    simpa only [suffix,lastPart,Nat.add_sub_cancel,List.append_assoc] using two_read hd hk a j n
  | cons hd _ ih =>
    rw [List.append_assoc]
    exact (ih (by omega)).cons hd

#print axioms Plan.std
#print axioms Plan.twin
end LinkFirst
end Ytosk.Inverse.Index

