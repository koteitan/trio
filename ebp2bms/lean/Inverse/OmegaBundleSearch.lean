import Inverse.OmegaBundleSteps

/-! # Finding every term following a zeroth step at the omega index -/
namespace Ytosk.Inverse.Index.OmegaTower.Bundle
open T Forest Levels
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
open Mountain (upper upper_ge)
open Term (exbOT)

variable {n k i j r p q t m l : Nat} {M : Mat} {ρ : Valn} {x y : T}

open Locate
open Extension (member_dom output)
variable {a : exbOT.State} {D : trio.State} {c : Cursor}

open BMRank (rank Correct)

theorem live (n k i r : Nat) : Locate.live (mat n k i r) := by
  rw [Locate.live,size,Nat.add_sub_cancel,last]
  cases i <;> simp [mark]

theorem down (hi : i ≤ n) (hc : c.Valid) (ht : c.top = mat n k (i+1) 0)
    (hl : c.size = (row n k).length) (hs : Principal.standard (mat n k (i+1) 0)) :
    c.pivot = mat n k i 1 := by
  have hh : Sibling.Copy (mat n k (i+1) 0) (row n k) (i+1) 0 0 := by
    apply Sibling.copy (i:=0) (Sibling.row _ _)
    · rw [length];exact last_par (by omega)
    · exact Nat.zero_lt_succ _
    · rfl
    · rfl
  rw [pivot_of_copy hc ht hl hs hh (start hi)]
  cases i <;> rfl

theorem descent (hi : i ≤ n) (hk : 0 < k)
    (hc : c.Valid) (ht : c.top = mat n k (i+1) 1)
    (hl : c.size = (row n k).length) (hs : Principal.standard (mat n k (i+1) 1)) :
    Visit (compareTerm (tagValue n k)) c (mat n k 0 1) := by
  induction i using Nat.strong_induction_on generalizing c with
  | h i ih =>
    have he : c.pivot = mat n k (i+1) 0 := pivot_row (Nat.succ_pos (i+1)) hc ht hl hs
    have hv := hc.pivot_std
    rw [he] at hv
    have h := he.symm ▸ live n k (i+1) 0
    have hh := hc.left h
    have he' := down hi hh he hl hv
    have hs' := hh.pivot_std
    rw [he'] at hs'
    refine .left (gt_test (by rw [he,cap_eval hv hi (by decide)];exact cap_gt hi _ _)) h ?_
    cases i with
    | zero =>
      rw [← he']
      exact .here (by rw [compareTerm,he',tag_eval hs' hk,if_pos rfl])
    | succ i =>
      have hh' := he'.symm ▸ live n k (i+1) 1
      have ht' : i ≤ n := by omega
      refine .left (gt_test ?_) hh' (ih i (by omega) ht' (hh.left hh') he' hl hs')
      rw [he',cap_eval hs' ht' le_rfl];exact cap_gt ht' _ _


theorem tag_found (n k : Nat) : Found (compareTerm (tagValue n (k+1))) (mat n (k+1) 0 1) := by
  have he := found n (k+1)
  have hs := standard_row n (k+1+1)
  have hu := above n (k+1)
  rw [row_succ] at he hs hu
  apply enter he _ hu (live _ _ _ _)
  · intro d hd ht hl
    rw [mat,List.length_append,List.length_singleton,Nat.add_sub_cancel] at hl
    exact descent le_rfl (Nat.succ_pos k) hd ht hl hs
  intro i hi
  rw [mat,List.length_append,List.length_singleton] at hi
  have hl : i ≤ (row n (k+1)).length := by omega
  rw [mat,List.take_append_of_le_length hl]
  apply lt_of_le_of_lt _ (row_lt n k)
  rw [← value]
  rcases hl.eq_or_lt with rfl|hl
  · rw [List.take_length]
  exact (row_peak n k _ hl).le

def image (n : Nat) : Nat → trio.State
  | 0 => output _ (member_dom omegaIndex n)
  | k+1 => ⟨mat n (k+1) 0 1,(tag_found n k).spec.1⟩

theorem search (n k : Nat) : Hit (exbOT.step (origin n) k) (image n k) := by
  cases k with
  | zero => rw [source_zero];exact Extension.member_hit _ _
  | succ k => rw [Hit,actual];exact tag_found n k

theorem closed (n : Nat) : Locate.Closed (origin n) (first (n+1)) := by
  constructor
  · rintro _ ⟨_,k,rfl⟩;exact ⟨_,search _ _⟩
  rintro _ ⟨_,k,rfl⟩;exact row_hit _ _

#print axioms search
#print axioms closed


theorem row_value (n k : Nat) : evaluate (trio.step (first (n+1)) k).1 = evaluate (row n k) := by
  change evaluate (expand (first (n+1)).1 k) = _
  rw [expansion]

theorem order (n k : Nat) :
    rank (image n k) < rank (trio.step (first (n+1)) (k+1)) ∧
    rank (trio.step (first (n+1)) (k+1)) < rank (image n (k+1)) := by
  obtain ⟨b,hb⟩ := row_hit n (k+1)
  have he := (hit_eval hb).symm.trans (row_value n _)
  constructor
  · apply Peel.lex.mpr
    apply (search _ _).mono hb
    rw [actual,he];exact above _ _
  apply Peel.lex.mpr
  apply hb.mono (search _ _)
  rw [he,actual,value];exact row_lt _ _

open Relation
open TrioCofinal
theorem raw_order (n k : Nat) :
    TransGen (bmsAllL 2).Rel (embed (image n k))
      ((bmsAllL 2).step (embed (first (n+1))) k) ∧
    TransGen (bmsAllL 2).Rel ((bmsAllL 2).step (embed (first (n+1))) k)
      (embed (image n (k+1))) := by
  have he : embed (trio.step (first (n+1)) (k+1)) = (bmsAllL 2).step (embed (first (n+1))) k :=
    expand_bridge (first (n+1)).2.1 k
  rw [← he,Extension.raw_reach,Extension.raw_reach]
  exact order _ _

theorem reduction (n : Nat) (h : ∀ i, ∃ k ≥ i, Correct (image n (k+1)) ∨
    Correct (trio.step (first (n+1)) (k+1))) : Correct (first (n+1)) := by
  apply rank_of_cofinal (origin_hit _) (closed n).input
  rintro _ ⟨hn,i,rfl⟩
  obtain ⟨k,hk,hc⟩ := h i
  have hl := BMRank.le (expansion_reach (first (n+1)) (by omega : i ≤ k+1))
  have hu (j : Nat) := BMRank.decrease (show trio.Rel (trio.step (first (n+1)) j) (first (n+1)) from ⟨hn,j,rfl⟩)
  rcases hc with hc|hc
  · exact ⟨_,hl.trans (order n k).2.le,(order n (k+1)).1.trans (hu _),hc,_,search _ _⟩
  exact ⟨_,hl,hu _,hc,row_hit _ _⟩

#print axioms raw_order
#print axioms reduction
end Ytosk.Inverse.Index.OmegaTower.Bundle

