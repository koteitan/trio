import Inverse.VaultFreeSteps

/-! # Recognizing an arbitrary number of 211 groups and a final countable forest -/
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

def scan : Nat → Mat → List Mat × Mat
  | n+1, (2,1,1)::R =>
    let high := fun c : Nat × Nat × Nat => decide (3 ≤ c.1)
    let tail := scan n (R.dropWhile high)
    (Deep.shift 3 0 (R.takeWhile high) :: tail.1, tail.2)
  | _, R => ([], R)

def before (N M : Mat) := Locate.accepts M && Search.lex M N

def test (N P : Mat) (W : List Mat) (M : Mat) : Bool :=
  let L := W.map label
  let u := unit L
  decide (P ≠ []) && decide (N = P ++ block L M) &&
    (upg (P ++ [(1,1,1)]) (P.length-1) == none) &&
    W.all (fun Q => before N Q && lt (evaluate Q) (top N.length)) &&
    decide (M ≠ []) && before N M &&
    isOT (wrap (Snoc.arg P) u z) && isOT (wrap (Snoc.arg P) u (evaluate M))

def matchesAt (N : Mat) (i : Nat) : Bool :=
  match N.drop i with
  | (1,1,1)::R =>
    let v := scan R.length R
    test N (N.take i) v.1 (Deep.shift 2 0 v.2)
  | _ => false

def found (N : Mat) : Bool := (List.range N.length).any (matchesAt N)

theorem before_tree (ih : Earlier D) (h : before D.1 M = true) : Certified M := by
  rw [before,Bool.and_eq_true,Locate.accepts_iff,Search.lex_iff] at h
  exact ih ⟨M,h.1⟩ (BMRank.rank_lt_iff.mp (Peel.lex.mpr h.2))

theorem test_sound {W : List Mat} (ih : Earlier D) (ha : Atomic D.1)
    (h : test D.1 P W M = true) : Remaining.At D.1 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,he⟩,hq⟩,hw⟩,hm⟩,hb⟩,hs⟩,ho⟩ := h
  have hd : Placed D.1.length (W.map label) := by
    constructor <;> intro p h <;> obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
    · exact before_tree ih (hw _ hQ).1
    exact (hw _ hQ).2
  have ht : Atomic P := by
    refine ⟨hp,fun i hi hl => ?_⟩
    rw [he] at ha
    have hh := ha.2 _ hi (by rw [List.length_append];omega)
    rw [← entry_take _ _ hl,List.take_left] at hh
    exact hh
  exact bounds hd (before_tree ih hb) hq ht hm he D.2 hs ho

theorem found_sound (ih : Earlier D) (ha : Atomic D.1) (h : found D.1 = true) :
    Remaining.At D.1 := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  unfold matchesAt at hi
  split at hi
  · exact test_sound ih ha hi
  contradiction

#print axioms found_sound
end Free
end Projection
end Ytosk.Inverse.Incline
