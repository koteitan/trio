import Inverse.BandMove

/-! # Transporting cofinality to the towers with a final nonempty digit -/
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


theorem Frame.limit (h : Frame M j a s d r Q) : cof s = .omega := by
  induction h with
  | last j a hd =>
    have hc := hd.arg_small.1.limit hd.arg_small.2
    change cof (unit _) = .omega at hc
    obtain ⟨u,v,he⟩ := (single hd).2
    rw [he] at hc ⊢
    induction a with
    | z => simpa only [add_z_left]
    | psi t b c _ _ ih =>
      rw [add_psi_psi]
      split
      · exact hc
      have hh : add c (psi u v z) ≠ z := fun e => by rw [e] at ih;contradiction
      exact (cof_app (psi t b z) hh).trans ih
  | cons _ _ ih => exact ih

theorem f_small (ho : isOT x = true) (hl : x < E0) : isOT (F 0 x) = true := by
  let Y : exbE0.State := ⟨writeTerm x,(read_ot _).mp (by simpa using ho),
    (read_lt _ _).mp (by rw [read_write];exact hl)⟩
  have hh : isOT (F 0 (readTerm (writeTerm x))) = true := (read_ot _).mpr (trioSource Y).2.1
  rwa [read_write] at hh

theorem midway_lt (s : T) (n : Nat) : StrictMono (fun x => midway s x n) := by
  intro x y h
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr
    (.inr ⟨rfl,tower_rise (psi_lt_psi.mpr (.inl h)) n⟩)⟩)

theorem limit_term (hc : cof s = .omega) (n k : Nat) :
    cof (term s (n+1)) = .omega ∧
    fs (term s (n+1)) (natT k) = midway s (fs s (natT k)) n := by
  have h (i : Nat) : cof (tower s z (i+1)) = .omega ∧
      fs (tower s z (i+1)) (natT k) = tower s (Om (fs s (natT k))) i := by
    induction i with
    | zero =>
      have h := Third.continuity hc 1
      exact ⟨h.1,h.2 _⟩
    | succ i ih =>
      obtain ⟨hh,he⟩ := Normal.omega_psi s ih.1 k
      rw [ih.2] at he
      exact ⟨hh,he⟩
  obtain ⟨hh,he⟩ := h (n+1)
  obtain ⟨hh',he'⟩ := Normal.omega_psi z hh k
  rw [he] at he'
  exact ⟨hh',he'⟩

namespace Band
def state (X : exbE0.State) (n : Nat) := Extension.output _ (member_dom X (n+1))

structure Inside (X : exbE0.State) : Prop where
  nonzero : X.1 ≠ .nil
  limit : sZ X.1 = false
  digit : internal (replayTag X)

variable {X}
theorem Inside.eq (h : Inside X) (n : Nat) :
    (state X n).1 = matrix X ++ rail (sR X.1) (sI X.1-1) (n+1) ++ replayTag X := by
  have app (A B : List (List Nat)) : ofL (A ++ B) = ofL A ++ ofL B := List.map_append
  change Extension.translate _ = _
  rw [Extension.on_member,TrioSucc.towerMatrix_lim_succ h.nonzero h.limit,app,app,ladder_eq];rfl

theorem value (X : exbE0.State) (n : Nat) : evaluate (state X n).1 = term (readTerm X.1) (n+1) :=
  (OmegaTower.hit_eval (Extension.member_hit X _)).trans (step_value (next X) X rfl _)

theorem Inside.data (h : Inside X) (k : Nat) :
    ∃ x, isOT x = true ∧ z < x ∧ x < readTerm X.1 ∧
      evaluate (expand (matrix X) k) = F 0 x ∧
      ∀ n, Stack.Roots (expand (state X n).1 k) (midway (readTerm X.1) x n) := by
  obtain ⟨x,ho,hl,hr,ht⟩ := (frame X h.nonzero h.limit).change h.digit rfl k
  have hs := (trio.step (Index.state X) k).2
  have he := (hr.roots hs.1 (f_small ho (hl.trans ((read_lt _ _).mpr X.2.2)))).value hs.1 hs.2
  refine ⟨x,ho,hr.lt,hl,he,?_⟩
  intro n
  have hg := gap (s := readTerm X.1) ((read_ot _).mpr (trioSource X).2.1)
    ((read_lt _ _).mpr X.2.2) ho hr.lt hl
  specialize ht n
  rw [← h.eq] at ht
  exact ht.roots (.exp _ (state X n).2.1) (hg.iterate (psi_lt_psi.mpr (.inl hl)) n)


theorem Inside.bounds (h : Inside X) (n : Nat) : Remaining.At (state X n).1 := by
  have ho := (read_ot _).mpr (member X (n+1)).2.1
  rw [show readTerm (member X (n+1)).1 = _ from step_value (next X) X rfl _] at ho
  unfold Remaining.At
  rw [value]
  refine ⟨ho,fun i => ?_⟩
  obtain ⟨k,hk,hl,_⟩ := (local_data X h.nonzero).1.2 i
  obtain ⟨x,_,_,hx,he,ht⟩ := h.data k
  have hc := (frame X h.nonzero h.limit).limit
  rw [he,eval X h.nonzero] at hl
  change fs (F 0 (readTerm X.1)) _ ≤ _ at hl
  rw [Fixed.continuous hc] at hl
  have hv := (trio.step (state X n) k).2
  refine ⟨k,hk,?_⟩
  rw [(ht n).value hv.1 hv.2,(limit_term hc _ _).2]
  exact ⟨(midway_lt _ _).monotone (le_of_not_gt fun h => hl.not_gt (F_lt _ h)),(mid_lt hx n).2⟩

theorem Inside.drop (h : Inside X) (n k : Nat) :
    isOT (evaluate (expand (state X n).1 k)) = true ∧
    evaluate (expand (state X n).1 k) < evaluate (state X n).1 := by
  obtain ⟨x,_,_,hx,_,ht⟩ := h.data k
  have hv := (trio.step (state X n) k).2
  rw [(ht n).value hv.1 hv.2,value]
  exact ⟨(ht n).ot,(mid_lt hx n).2⟩

#print axioms Inside.data
#print axioms Inside.bounds
#print axioms Inside.drop
end Band
end Ytosk.Inverse.Index
