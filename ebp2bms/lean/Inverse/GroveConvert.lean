import Inverse.GroveAssembly

/-! # Computing the matrix from a decreasing list of arguments -/
namespace Ytosk.Inverse.Grove.Diagonal
open T Forest Graft
open Groups (liftBy Sound)
open Mountain (box upper Cargo weight row)
open Stack (Tree Roots)
open Principal (standard)
open Weak.Upper (threshold)
open AfterPeak (term matrix)
open BMRank (rank)
variable {M P : Mat} {n : Nat} {A B D E : trio.State} {S : Cargo} {x : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {L : List T}

def bits (x : T) : Mat := (segment.run? (writeTerm x)).getD []
def pairs (L : List T) : Cargo := L.map fun x => (bits x,x)
def input (L : List T) := term (pairs L)
def output (L : List T) := matrix (pairs L)
def Valid (L : List T) := (∀ x ∈ L, isOT x = true ∧ x < ceiling) ∧
  L.Pairwise (fun x y => y ≤ x)

def convert? (L : List T) : Option Mat :=
  if L.all (fun x => isOT x && decide (x < ceiling)) && decide (L.Pairwise (fun x y => y ≤ x))
    then some (output L) else none

theorem bits_tree (ho : isOT x = true) (hl : x < ceiling) : Tree (bits x) x := by
  have hh : x ≤ evaluate roof.1 := hl.le.trans_eq roof_tree.eval.symm
  obtain ⟨B,hb,hv⟩ := segment.descend x ho roof .refl hh
  have he : segment.run? (writeTerm x) = some B.1 := by
    refine segment.run_iff.mpr ⟨⟨_,rfl,hb⟩,?_⟩
    rw [read_write];exact hv
  rw [bits,he,Option.getD_some]
  have ht := roof_tree.path roof rfl hb
  unfold Certified at ht
  rw [val_unique (evaluate_val B.2.1 B.2.2) hv] at ht
  exact ht

theorem Valid.info (h : Valid L) : Sound (pairs L) ∧ Below (pairs L) ∧ Sorted (pairs L) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact bits_tree (h.1 x hx).1 (h.1 x hx).2
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (h.1 x hx).2
  rw [Sorted,pairs,List.pairwise_map];exact h.2

theorem Valid.tree (h : Valid L) : Tree (output L) (input L) :=
  assembled h.info.1 h.info.2.1 h.info.2.2

theorem Valid.lt (h : Valid L) : input L < ceiling :=
  assembled_lt h.info.1 h.info.2.1 h.info.2.2

theorem Valid.convert (h : Valid L) : segment.run? (writeTerm (input L)) = some (output L) := by
  have hs := h.tree.data
  refine run_iff.mpr ⟨hs.1,hs.2.1,?_,?_⟩
  · exact fun e => (rows_below _ h.info.1 ⟨hs.1,hs.2.1⟩).asymm (Peel.lex.mpr e)
  rw [read_write];exact Tower.val h.tree

theorem Valid.search (h : Valid L) :
    Locate.run (writeTerm (input L)) (Locate.budget (output L).length) = some (output L) :=
  assembled_run h.info.1 h.info.2.1 h.info.2.2

theorem Valid.ranks (h : Valid L) :
    Rewrite.rank (bmsAllL_wf 2) (embed (⟨output L,h.tree.data.1,h.tree.data.2.1⟩ : trio.State)) =
      Term.val (writeTerm (input L)) :=
  row_rank _ h.info.1 h.tree.data.2.2.ot _

theorem convert_iff : convert? L = some M ↔ Valid L ∧ output L = M := by
  simp [convert?,Valid,ite_eq_iff, and_assoc]

theorem upper_mem {p : Mat × T} (hp : p ∈ S) : upper p.2 ∈ summands (weight S) := by
  induction S with
  | nil => contradiction
  | cons q S ih =>
    rw [weight,summands_app]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact List.mem_append_left _ List.mem_cons_self
    exact List.mem_append_right _ (ih hp)

theorem sorted_of_ot (ho : isOT (weight S) = true) : Sorted S := by
  induction S with
  | nil => exact .nil
  | cons p S ih =>
    rw [weight] at ho
    refine .cons ?_ (ih (isOT_app_right ho))
    intro q hq
    have hh := summands_le_head (isOT_app_right ho) _ (upper_mem hq)
    have hl : head (weight S) ≤ upper p.2 := summand_ge_of_app ho List.mem_cons_self
    exact le_of_not_gt fun e => (hh.trans hl).not_gt (Nested.upper_mono e)

theorem arg_lt (h : ∀ p ∈ S, p.2 < Om one) : AfterPeak.arg S < arg := by
  apply (app_lt_app_left_iff threshold).mpr
  cases S with
  | nil => exact z_lt_psi _ _ _
  | cons p S =>
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h p List.mem_cons_self⟩)

theorem components {p : Mat × T} (hp : p ∈ S) {q : T} (hq : q ∈ comps z p.2) :
    q ∈ comps z (AfterPeak.arg S) := by
  rw [AfterPeak.arg,comps_app]
  apply List.mem_append_right
  induction S with
  | nil => contradiction
  | cons u S ih =>
    rw [weight,comps_app]
    rcases List.mem_cons.mp hp with rfl|hp
    · apply List.mem_append_left
      rw [upper,comps,if_neg (by decide)]
      simp [hq]
    exact List.mem_append_right _ (ih hp)

theorem valid_iff (hc : ∀ x ∈ L, x < Om one) : Valid L ↔ isOT (input L) = true := by
  refine ⟨fun h => h.tree.data.2.2.ot,fun ho => ?_⟩
  have hw := isOT_app_right (isOT_arg ho)
  constructor
  · intro x hx
    have hp : (bits x,x) ∈ pairs L := List.mem_map_of_mem hx
    have hot : isOT (upper x) = true := by
      have he := upper_mem hp
      clear ho
      generalize weight (pairs L) = w at hw he
      induction w with
      | z => contradiction
      | psi a b c _ _ ih =>
        rcases List.mem_cons.mp he with he|he
        · change upper x = psi a b z at he
          rw [he];exact BMRank.head_ot hw
        exact ih (isOT_psi_iff.mp hw).2.2.1 he
    refine ⟨isOT_arg hot,?_⟩
    have hl : AfterPeak.arg (pairs L) < arg := arg_lt (by
      intro p hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      exact hc u hu)
    have hq (q : T) (hh : q ∈ comps z x) : q < arg :=
      (comps_lt ho _ (components hp hh)).trans hl
    have he := hc x hx
    cases x with
    | z => exact z_lt_psi _ _ _
    | psi a b c =>
      have ha : a = z := by
        have hh : a < one := ((psi_lt_psi_z_iff.mp he).resolve_right (fun h => not_lt_z _ h.2))
        exact le_antisymm (lt_succ_iff.mp hh) (z_le _)
      subst a
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hq b (by simp [comps,lt])⟩)
  have hh := sorted_of_ot hw
  rw [Sorted,pairs,List.pairwise_map] at hh
  exact hh

theorem input_eq (L : List T) :
    input L = psi z (app threshold (L.foldr (fun x t => app (upper x) t) z)) z := by
  have he : weight (pairs L) = L.foldr (fun x t => app (upper x) t) z := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [pairs,List.map_cons,weight,List.foldr_cons]
      exact congrArg (app (upper x)) ih
  rw [input,term,AfterPeak.arg,he]

theorem convert_spec (hc : ∀ x ∈ L, x < Om one) :
    convert? L = some M ↔ isOT (input L) = true ∧
      segment.run? (writeTerm (input L)) = some M := by
  rw [convert_iff,← valid_iff hc]
  apply and_congr_right
  intro h
  rw [h.convert,Option.some.injEq]

theorem convert_rank (he : convert? L = some M) :
    ∃ B : trio.State, B.1 = M ∧
      Rewrite.rank (bmsAllL_wf 2) (embed B) = Term.val (writeTerm (input L)) := by
  obtain ⟨h,rfl⟩ := convert_iff.mp he
  exact ⟨_,rfl,h.ranks⟩

#guard convert? [] == some [(0,0,0),(1,1,1),(2,1,0),(2,0,0)]
#guard convert? [one,z] == some [(0,0,0),(1,1,1),(2,1,0),(2,0,0),(1,1,1),(2,0,0),(1,1,1)]
#guard convert? [z,one] == none
#guard convert? [ceiling] == none

#print axioms convert_spec
#print axioms convert_rank
#print axioms valid_iff
#print axioms Valid.ranks
#print axioms Valid.search
end Ytosk.Inverse.Grove.Diagonal

