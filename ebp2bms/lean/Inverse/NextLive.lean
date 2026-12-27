import Inverse.NextGap

/-! # No new point is a successor, on either side of the map -/
namespace Ytosk.Inverse.Index.NextLayer
open T Forest Locate Relation
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open BMRank (rank value Correct)
variable {a b : exbOT.State} {D E : trio.State} {X : exbE0.State} {n i j : Nat}
open Extension (member member_dom next)
open Googology.Goals
variable {Y : exbE0.State} {m k : Nat}

open Extension (Domain zero omegaIndex)
open TrioStd TrioCofPsi
variable {α β : Term} {M : Mat}

theorem add_s (x y : T) : add x (succ y) = succ (add x y) := by
  induction x with
  | z => rfl
  | psi a b c _ _ ih =>
    cases y with
    | z => rw [show succ z = one from rfl,add_one_eq_app];rfl
    | psi d e f =>
      change add (psi a b c) (psi d e (Ytosk.succ f)) = _
      rw [add_psi_psi,add_psi_psi]
      split
      · rfl
      exact congrArg (psi a b) ih

theorem sf_s (x : T) : sf (Ytosk.succ x) = succ (sf x) := by
  induction x with
  | z => rfl
  | psi a b c _ _ ih =>
    change sf (psi a b (succ c)) = _
    rw [sf,sf,ih,add_s]

theorem last_zero {x : T} (hne : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hv : Val M x) : ∃ t, x = succ t := by
  obtain ⟨ρ,rk,hC,_,rfl⟩ := hv
  have hpos := List.length_pos_of_ne_nil hne
  let i := M.length - 1
  have hi : i < M.length := by unfold i;omega
  let f := fun k => if col M k = (0,0,0) then ρ.o k else z
  have hox : ρ.o i = one := by
    obtain ⟨ho,hv⟩ := hC i hi
    have he : entry M 1 i = 0 := by
      have h : col M i = M.getD i (0,0,0) := rfl
      simp only [entry]
      rw [← h,hz];rfl
    have hvz : ρ.v i = z := by rw [hv];simp [vRhs,he]
    rw [ho]
    unfold oRhs
    rw [hvz,children_last (show i+1 = M.length by omega)]
    rfl
  have hf : f i = one := (if_pos hz).trans hox
  change ∃ t, sumN ((List.range M.length).map f) = succ t
  rw [show M.length = i+1 by omega,List.range_succ,List.map_append,List.map_singleton,
    hf,sumN_snoc,add_one_eq_app,← succ,sf_s]
  exact ⟨_,rfl⟩

theorem Point.limit (h : Point X n a D) (x : T) : readTerm a.1 ≠ Ytosk.succ x := by
  have shape : ∃ s y, readTerm a.1 = psi z (psi s y z) z := by
    cases h with
    | succ Y n i => exact ⟨_,_,SuccTower.actual Y n i⟩
    | inner h => rw [Band.actual h.dom];exact ⟨_,_,rfl⟩
    | link h => rw [Band.actual h.info.2.1];exact ⟨_,_,rfl⟩
  obtain ⟨s,y,he⟩ := shape
  rw [he]
  cases x with
  | z => intro h;cases h
  | psi d e f =>
    intro hh
    have he : z = Ytosk.succ f := (T.psi.inj hh).2.2
    cases f <;> contradiction

theorem Point.live (h : Point X n a D) : Locate.live D.1 := by
  intro hz
  have hn : D.1 ≠ [] := by
    have he := val_unique (evaluate_val D.2.1 D.2.2) h.val
    intro hu
    rw [hu] at he
    exact ((z_le _).trans_lt h.above.1).ne he
  obtain ⟨x,hx⟩ := last_zero hn hz h.val
  exact h.limit x hx

theorem Point.escapes (h : Point X n a D) : ∃ b, exbOT.Rel b a ∧ ¬ Range b := by
  obtain ⟨b,E,g,hl,hu⟩ := h.prev
  let x := readTerm b.1
  have hh : Term.OT (writeTerm (Ytosk.succ x)) := (read_ot _).mp (by
    rw [read_write];exact isOT_succ ((read_ot _).mpr b.2.1))
  have ht : writeTerm (Ytosk.succ x) < a.1 := by
    rw [← read_lt,read_write]
    exact lt_of_le_of_ne (succ_le_of_lt hl) (h.limit x).symm
  have hn : a.1 ≠ .nil := by
    intro e
    rw [e] at hl
    exact (z_le _).not_gt hl
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step a hn hh ht
  refine ⟨_,⟨hn,i,rfl⟩,fun hd => ?_⟩
  obtain ⟨_,hg⟩ := range_iff.mp hd
  have hb := hu _ _ hg ((source_reach _ _).mp (.single ⟨hn,i,rfl⟩))
  have he : readTerm (writeTerm (Ytosk.succ x)) ≤ x := ((read_le _ _).mpr hi).trans hb
  rw [read_write] at he
  exact (lt_succ_self x).not_ge he

#print axioms Point.live
#print axioms Point.escapes
end Ytosk.Inverse.Index.NextLayer

