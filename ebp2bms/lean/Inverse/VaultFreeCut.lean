import Inverse.VaultFreeSeries

/-! # Reducing the global criterion at every interior 111 -/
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

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

namespace Cap
def test (N P : Mat) (W : List Mat) : Bool :=
  let L := W.map label
  decide (P ≠ []) && decide (N = P ++ tile L ++ [(2,1,0)]) &&
    (upg (P ++ [(1,1,1)]) (P.length-1) == none) &&
    W.all (fun Q => before N Q && lt (evaluate Q) (top N.length)) &&
    isOT (wrap (Snoc.arg P) (unit L) (Om one))

def matchesAt (N : Mat) (i : Nat) : Bool :=
  match N.drop i with
  | (1,1,1)::R => test N (N.take i) (scan R.length R).1
  | _ => false

def found (N : Mat) : Bool := (List.range N.length).any (matchesAt N)

theorem test_sound {W : List Mat} (ih : Earlier D) (ha : Atomic D.1)
    (h : test D.1 P W = true) : Remaining.At D.1 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp,he⟩,hq⟩,hw⟩,ho⟩ := h
  have hd : Placed D.1.length (W.map label) := by
    constructor <;> intro p h <;> obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
    · exact before_tree ih (hw _ hQ).1
    exact (hw _ hQ).2
  have ht : Atomic P := by
    refine ⟨hp,fun i hi hl => ?_⟩
    rw [he,List.append_assoc] at ha
    have hh := ha.2 _ hi (by rw [List.length_append];omega)
    rw [← entry_take _ _ hl,List.take_left] at hh
    exact hh
  exact bounds hd hq ht ho he ih

theorem found_sound (ih : Earlier D) (ha : Atomic D.1) (h : found D.1 = true) :
    Remaining.At D.1 := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  unfold matchesAt at hi
  split at hi
  · exact test_sound ih ha hi
  contradiction
end Cap
end Free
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

open Incline.Projection.Free (found found_sound)
def residual (M : Mat) :=
  unresolved M && !(found M || Incline.Projection.Free.Cap.found M)

theorem residual_of (hc : Candidate k D) (hd : Peak.Inside k D.1) (ih : Earlier D)
    (hn : ¬ Correct D) : residual D.1 = true := by
  rw [residual,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  refine ⟨unresolved_of hc hd ih hn,fun h => hn (certify hc ih ?_)⟩
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · exact found_sound ih hc.regular.atomic hh
  exact Incline.Projection.Free.Cap.found_sound ih hc.regular.atomic hh

theorem complete_iff_residual :
    Complete ↔ ∀ M, residual M = true → ∀ n, ∃ j, witness M n j = true := by
  constructor
  · exact fun h M hm => complete_iff_unresolved.mp h M (Bool.and_eq_true_iff.mp hm).1
  intro h
  apply Peak.complete_by
  intro k D hd hc ih
  by_contra hn
  exact hn (certify hc ih (Peak.witnessed.mp (h _ (residual_of hc hd ih hn))))

#print axioms complete_iff_residual
end Rise
end Ytosk.Inverse.Vault.Replay
