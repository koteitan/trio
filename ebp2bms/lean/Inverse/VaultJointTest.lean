import Inverse.VaultJointSeries

/-! # A local check for an incoming upgrade, at any prefix and with any band -/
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

namespace Joint
variable {σ : Valn}

open Free (strict len)
variable (ht : Tree M x) (ha : Atomic P) (hs : standard N)

open Free (scan before before_tree)

def test (N P : Mat) (W : List Mat) (M : Mat) : Bool :=
  let L := W.map label
  let u := unit L
  let b := initial P N
  decide (P ≠ []) && active P &&
    W.all (fun Q => before N Q && lt (evaluate Q) (top N.length)) &&
    ((decide (N = P ++ tile L ++ [(2,1,0)]) && isOT (Free.wrap b u (Om one))) ||
     (decide (N = P ++ block L M) && decide (M ≠ []) && before N M &&
       isOT (Free.wrap b u z) && isOT (Free.wrap b u (evaluate M))))

def matchesAt (N : Mat) (i : Nat) : Bool :=
  match N.drop i with
  | (1,1,1)::R =>
    let v := scan R.length R
    test N (N.take i) v.1 (Deep.shift 2 0 v.2)
  | _ => false

def found (N : Mat) : Bool := (List.range N.length).any (matchesAt N)

theorem of_block (ih : Earlier D) (ha : Atomic P)
    (d : Placed k L) (hu : active P = true)
    (he : D.1 = P ++ block L M) (hm : M ≠ []) (hb : before D.1 M = true)
    (hz : isOT (Free.wrap (initial P D.1) (unit L) z) = true)
    (ho : isOT (Free.wrap (initial P D.1) (unit L) (evaluate M)) = true) :
    Remaining.At D.1 := by
  have ht := before_tree ih hb
  have he' : D.1 = P ++ row L M (0+1) := by rw [he,row_succ,show row L M 0 = [] from rfl,List.append_nil]
  have hv := front d ht ha D.2 hm he' (isOT_app_right (isOT_arg ho))
  exact bounds d ht ha D.2 hm he hu ⟨_,side d ht ha D.2 he',D.2,hv,rfl⟩ hz ho

theorem test_sound {W : List Mat} (ih : Earlier D) (ha : Atomic D.1)
    (h : test D.1 P W M = true) : Remaining.At D.1 := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hp,hu⟩,hw⟩,h⟩ := h
  have hd : Placed D.1.length (W.map label) := by
    constructor <;> intro p h <;> obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
    · exact before_tree ih (hw _ hQ).1
    exact (hw _ hQ).2
  have ht (Q : Mat) (he : D.1 = P ++ Q) : Atomic P := by
    refine ⟨hp,fun i hi hl => ?_⟩
    rw [he] at ha
    have hh := ha.2 _ hi (by rw [List.length_append];omega)
    rw [← entry_take _ _ hl,List.take_left] at hh
    exact hh
  rcases h with ⟨he,ho⟩|⟨⟨⟨⟨he,hm⟩,hb⟩,hz⟩,ho⟩
  · exact Cap.bounds hd (ht _ (he.trans (List.append_assoc ..))) he ih hu ho
  exact of_block ih (ht _ he) hd hu he hm hb hz ho

theorem found_sound (ih : Earlier D) (ha : Atomic D.1) (h : found D.1 = true) :
    Remaining.At D.1 := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  unfold matchesAt at hi
  split at hi
  · exact test_sound ih ha hi
  contradiction

#print axioms found_sound
end Joint
end Projection
end Ytosk.Inverse.Incline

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

def openCases (M : Mat) := residual M && !(Incline.Projection.Joint.found M)

theorem openCases_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : openCases D.1 = true := by
  rw [openCases,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨residual_of hc hd ih hn,fun h => hn (certify hc ih
    (Incline.Projection.Joint.found_sound ih hc.regular.atomic h))⟩

theorem complete_iff_openCases :
    Complete ↔ ∀ M, openCases M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_residual.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (openCases_of hc hd ih hn))))

#print axioms complete_iff_openCases
end Rise
end Ytosk.Inverse.Vault.Replay
