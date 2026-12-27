import Inverse.SuccTip

/-! # Rank preservation from points between consecutive copy counts -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open Locate Relation
open BMRank (rank Correct value)
open Extension (member_dom EqualRank)
variable {D E : trio.State}

def copy (X : exbE0.State) (n j : Nat) := trio.step (output X (n+1)) (j+1)

theorem copy_eq (n j : Nat) : (copy X n j).1 = rawStep X n j := (raw_eq _ _ _).symm

theorem tip_hit (n j : Nat) : ∃ b, Hit b (tip X n j) := by
  apply roundTrip_iff.mp
  rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
  refine ⟨?_,tip_found _ _ _⟩
  obtain ⟨x,hx,_,he⟩ := tip_value X
  rw [he,← pass]
  exact isOT_diag_seed (value_ot X _) (big _ _) (by simp [lt_z_false]) (tip_seed X hx n) j

theorem copy_hit (n j : Nat) : ∃ b, Hit b (copy X n j) := step_hit X n (j+1)

theorem tip_middle (n j : Nat) :
    rank (copy X n j) < rank (tip X n j) ∧ rank (tip X n j) < rank (copy X n (j+1)) := by
  obtain ⟨a,ha⟩ := copy_hit X n j
  obtain ⟨b,hb⟩ := tip_hit X n j
  obtain ⟨c,hc⟩ := copy_hit X n (j+1)
  rw [Peel.lex,Peel.lex,ha.lex hb,hb.lex hc,← OmegaTower.hit_eval ha,← OmegaTower.hit_eval hb,
    ← OmegaTower.hit_eval hc,copy_eq,copy_eq]
  exact ⟨(tip_bounds _ _ _).1,(tip_bounds _ _ _).2.trans_lt (raw_between _ _ _).2⟩

theorem raw_middle (n j : Nat) :
    TransGen (bmsAllL 2).Rel ((bmsAllL 2).step (embed (output X (n+1))) j) (embed (tip X n j)) ∧
    TransGen (bmsAllL 2).Rel (embed (tip X n j)) ((bmsAllL 2).step (embed (output X (n+1))) (j+1)) := by
  have he (i : Nat) : embed (copy X n i) = (bmsAllL 2).step (embed (output X (n+1))) i :=
    expand_bridge (output _ _).2.1 _
  rw [← he,← he,Extension.raw_reach,Extension.raw_reach]
  exact tip_middle _ _ _

theorem val_le (hd : ∃ b, Hit b D) (he : ∃ b, Hit b E) (hl : rank D ≤ rank E) :
    value (evaluate D.1) ≤ value (evaluate E.1) := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  rw [OmegaTower.hit_eval ha,OmegaTower.hit_eval hb,value,value,write_read,write_read]
  exact le_of_not_gt fun h => hl.not_gt ((hb.ranks ha).mpr h)

def Intervals (X : exbE0.State) (n : Nat) :=
  ∀ i, ∃ j ≥ i, ∃ D : trio.State, rank (copy X n j) ≤ rank D ∧ rank D ≤ rank (copy X n (j+1)) ∧
    Correct D ∧ ∃ a, Hit a D

theorem copy_mono (n : Nat) : Monotone (fun j => rank (copy X n j)) :=
  fun _ _ h => BMRank.le (expansion_reach _ (Nat.succ_le_succ h))

theorem of_intervals (n : Nat) (h : Intervals X n) :
    EqualRank _ (member_dom (next X) (n+1)) := by
  apply (rank_iff X n).mpr
  constructor
  · intro i
    obtain ⟨j,hj,D,hl,hu,hd,hh⟩ := h i
    have he := val_le hh (copy_hit X n (j+1)) hu
    rw [← hd.2,copy_eq] at he
    exact ⟨j+1,((copy_mono X n hj).trans hl).trans he⟩
  intro i
  obtain ⟨j,hj,D,hl,hu,hd,hh⟩ := h i
  have he := val_le (copy_hit X n i) hh ((copy_mono X n hj).trans hl)
  rw [← hd.2,copy_eq] at he
  exact ⟨j+1,he.trans hu⟩

def CopiesCorrect (X : exbE0.State) (n : Nat) :=
  ∀ i, ∃ j ≥ i, Correct (copy X n j) ∨ Correct (tip X n j)

theorem intervals (n : Nat) (h : CopiesCorrect X n) : Intervals X n := by
  intro i
  obtain ⟨j,hj,hc⟩ := h i
  refine ⟨_,hj,?_⟩
  rcases hc with hc|hc
  · exact ⟨_,le_rfl,copy_mono X n (Nat.le_succ _),hc,copy_hit _ _ _⟩
  exact ⟨_,(tip_middle X n j).1.le,(tip_middle X n j).2.le,hc,tip_hit _ _ _⟩

theorem rank_two (h : ∀ i, ∃ n ≥ i, CopiesCorrect X n) :
    Googology.Goals.TrioRankAt (next (next X)) := by
  apply tower_rank _ (next X) rfl
  intro i
  obtain ⟨n,hn,hh⟩ := h i
  have he := of_intervals X n (intervals X n hh)
  rw [EqualRank,Extension.raw_member] at he
  exact ⟨n+1,by omega,he⟩

#print axioms raw_middle
#print axioms of_intervals
#print axioms rank_two
end Ytosk.Inverse.Index.SuccTower
