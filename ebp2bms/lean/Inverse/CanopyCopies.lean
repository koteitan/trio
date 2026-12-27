import Inverse.CanopySeries

/-! # Reading, lifting and copying a list of arbitrary nonempty payloads -/
namespace Ytosk.Inverse.Canopy
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
variable {S U : Cargo}
open Ramp (prior)
open Normal (many)

open Mountain (Copies Above above_append)
open Deep (shift)

theorem piece_eq (d r : Nat) (M : Mat) :
    piece d r M = core d r ++ liftBy (d+1) M := rfl

theorem piece_floor (d r : Nat) (ht : Tree M x) : Floor d (piece d r M) := by
  rintro (_|i) hi
  · exact le_rfl
  exact Nat.le_of_lt (inside_floor ht _ _ (Nat.lt_of_succ_lt_succ hi))

theorem floor_app (ha : Floor d A) (hm : Floor d M) : Floor d (A++M) := by
  intro j hj
  by_cases hl : j < A.length
  · rw [← entry_take _ 0 hl,List.take_left];exact ha hl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
  rw [Blocks.ent_right];apply hm
  rw [List.length_append] at hj;omega

theorem entries_floor (d r : Nat) (hs : Positive S) : Floor d (entries d r S) := by
  induction S with
  | nil => intro i hi;contradiction
  | cons u S ih =>
    obtain ⟨M,x⟩ := u
    rw [entries_cons]
    exact floor_app (piece_floor d r (hs _ List.mem_cons_self).1)
      (ih (fun _ hp => hs _ (List.mem_cons_of_mem _ hp)))

theorem entries_lift (d r n : Nat) (S : Cargo) :
    liftBy n (entries d r S) = entries (d+n) r S := by
  simp [lift_shift,TRIO.shiftr01,entries,piece,inside,List.map_flatMap,Function.comp_def,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem entries_shift (d e r : Nat) (S : Cargo) :
    shift d e (entries d r S) = entries e r S := by
  simp [shift,entries,piece,inside,List.map_flatMap,Function.comp_def,lift_shift,TRIO.shiftr01,
    Nat.add_comm,Nat.add_left_comm]

theorem copy_piece (he : N = A ++ piece (d+1) r M ++ R) (ht : Tree M x)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (piece (d+1) r M) (piece (d+j+1) (r+j) M) := by
  rw [piece_eq,← List.append_assoc] at he
  have ha := he
  rw [List.append_assoc (A ++ core _ _)] at ha
  have h1 := March.copy_core ha hc hp j
  have h2 := Mountain.copy_ground he (Tower.inv ht) (p:=p) (by have := hp.1;simp;omega) j
  rw [List.length_append,show d+2+j = d+j+2 by omega] at h2
  exact h1.join h2

theorem copy_entries (he : N = A ++ entries (d+1) r S ++ R) (hs : Positive S)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (entries (d+1) r S) (entries (d+j+1) (r+j) S) := by
  induction S generalizing A with
  | nil => exact ⟨rfl,fun _ h => by contradiction⟩
  | cons u S ih =>
    obtain ⟨M,x⟩ := u
    have ht : Tree M x := (hs _ List.mem_cons_self).1
    rw [entries_cons,← List.append_assoc] at he
    have ha := he
    rw [List.append_assoc (A ++ piece _ _ _)] at ha
    have h1 := copy_piece ha ht hc hp j
    have h2 := ih he (fun _ hh => hs _ (List.mem_cons_of_mem _ hh))
      (above_append ha hp (piece_floor _ _ ht))
    rw [List.length_append] at h2
    exact h1.join h2

theorem prepend {ts : List T} (hs : Positive S) (ho : isOT (total S) = true) (ht : Front d r M ts) :
    Front d r (entries (d+1) r S ++ M) (summands (total S) ++ ts) := by
  induction S with
  | nil => exact ht
  | cons u S ih =>
    obtain ⟨M',x⟩ := u
    obtain ⟨hv,hn⟩ := hs _ List.mem_cons_self
    rw [total_cons] at ho
    have hh := ih (fun _ hp => hs _ (List.mem_cons_of_mem _ hp)) (isOT_app_right ho)
    rw [entries_cons,List.append_assoc,total_cons,summands_app,List.append_assoc]
    exact prefix_front hv hn (isOT_app_left ho) hh.floor
      (fun _ => ⟨e0_of_col hh.head,.inr (e1_of_col hh.head)⟩)
      (fun hw hp he hg _ hs hc hf => (hh.read hw hp he hg hs hc hf).2)

theorem with_row (hs : Positive S) (hn : S ≠ []) (ho : isOT (total S) = true)
    (hL : Reading (d+1) L a) (hU : Sound U) (hu : isOT (weight U) = true) (r : Nat) :
    Front d r (entries (d+1) r S ++ row (d+1) r U ++ L)
      (summands (app (total S) (app (weight U) a))) := by
  induction S using List.reverseRecOn with
  | nil => contradiction
  | append_singleton S u _ =>
    obtain ⟨M,x⟩ := u
    obtain ⟨ht,hm⟩ := hs _ (List.mem_append_right _ List.mem_cons_self)
    rw [add] at ho
    have hv : Front d r (piece (d+1) r M ++ (row (d+1) r U ++ L))
        (fruit x::summands (app (weight U) a)) := by
      apply prefix_front ht hm (isOT_app_right ho) (Mountain.row_floor hL.shape _ _) (Port.row_start hL.shape _ _)
      intro D N i p ρ hw hp he hg hc hsi hf hv
      exact (Port.row_read hL hU hu hw hp he hg (.inl hc) hsi hf hv).2
    rw [snoc,List.append_assoc,List.append_assoc,add,app_assoc,summands_app]
    exact prepend hs.left (isOT_app_left ho) hv

#print axioms copy_entries
#print axioms with_row
end Ytosk.Inverse.Canopy

