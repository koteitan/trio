import Inverse.NormalFill

/-! # Iteration and cofinality for an arbitrary normalized branch -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
open Groups (liftBy lift_shift)
variable {a x y v b w u t : T} {r k d e n : Nat} {A L R M : Mat}

theorem Run.lift (h : Run a d L x b) (n : Nat) : Run a (d+n) (liftBy n L) x b := by
  induction h with
  | nil => rw [lift_nil]; exact .nil
  | @snoc a x b w u v r d L R M _ _ ht ho hf ih ih' =>
    rw [show d+1+n = d+n+1 by omega] at ih'
    simpa [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using ih.snoc ih' ht ho hf

theorem Piece.lift (h : Piece k d M v) (n : Nat) : Piece k (d+n) (liftBy n M) v := by
  obtain ⟨L,x,rfl,hr,ho⟩ := h
  refine ⟨liftBy n L,x,by simp [lift_shift,TRIO.shiftr01],?_,ho⟩
  rw [show d+n+1 = d+1+n by omega]; exact hr.lift _

theorem Branch.depth (h : Branch k a d A e y) : d ≤ e := by
  induction h with
  | leaf => exact le_rfl
  | up _ _ _ _ ih => exact Nat.le_of_succ_le ih

theorem next_copy (M : Mat) (d n : Nat) :
    copies M d (n+1) = M ++ liftBy d (copies M d n) := by
  rw [copies,copies,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
  simp [lift_shift,TRIO.shiftr01,List.map_flatMap,Function.comp_def,Nat.add_mul,
    Nat.add_left_comm,Nat.add_comm]

def block (k d : Nat) (A : Mat) := (d,k+1,0)::A
def repetition (k d e : Nat) (A : Mat) (n : Nat) := copies (block k d A) (e-d) n

structure Start (k : Nat) (d e : Nat) (A : Mat) (y v : T) : Prop where
  branch : Branch (k+1) (idx k) (d+1) A e y
  term : Piece k d (block k d A) v
  drop : Lhd z v y
  bound : v ≤ fs y z

theorem Branch.start (h : Branch (k+1) (idx k) (d+1) A e y) :
    ∃ v, Start k d e A y v := by
  obtain ⟨x,v,hr,ho,hh,_,hl⟩ := h.drop (isOT_natT _)
  exact ⟨v,h,⟨_,_,rfl,hr,ho⟩,hh,hl⟩

namespace Start
variable (h : Start k d e A y v)
include h

theorem seed (ha : a ≤ idx k) (ho : isOT (psi a y z) = true) :
    SeedOK a y (idx k) (node k v) :=
  seedOK_of_lhd ho h.branch.data.2.1 ha.not_gt h.term.ot h.bound h.drop

theorem iterate (n : Nat) :
    ∃ w, Piece k d (repetition k d e A (n+1)) w ∧ gamS (idx k) y (node k v) n = node k w := by
  induction n with
  | zero =>
    have he : repetition k d e A 1 = block k d A := by
      rw [repetition,next_copy,show copies (block k d A) (e-d) 0 = [] from rfl,lift_nil,List.append_nil]
    exact ⟨v,he.symm ▸ h.term,rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hh := hw.lift (e-d)
    rw [Nat.add_sub_of_le (Nat.le_of_succ_le h.branch.depth)] at hh
    have ho := h.branch.data.1
    have hc : cof y = .big (idx k) := h.branch.data.2.1
    have ht := isOT_diag_seed ho hc (lt_irrefl' _) (h.seed le_rfl ho) n
    rw [he] at ht
    obtain ⟨x,hx⟩ := h.branch.fill le_rfl hh ht
    refine ⟨fs y (node k w),⟨_,_,?_,hx,ht⟩,by rw [gamS,he];rfl⟩
    rw [repetition,next_copy]; rfl

theorem covers (n : Nat) :
    ∃ w, Piece k d (repetition k d e A (n+2)) w ∧
      fs (node k y) (natT n) ≤ node k w ∧ node k w < node k y := by
  obtain ⟨w,hw,he⟩ := h.iterate (n+1)
  have ho := h.branch.data.1
  have hc : cof y = .big (idx k) := h.branch.data.2.1
  have hn : y ≠ z := by intro e; rw [e] at hc; contradiction
  have hd : DiagAt (idx k) y (idx k) (node k y) := .here hn hc (lt_irrefl' _)
  refine ⟨w,hw,?_,?_⟩
  · have hh := hd.fs_le_fsD (Interval.gam_lower hc (node k v) (le_refl n))
    rw [node,fsD_here hn hc] at hh
    rw [← he,gamS];exact hh
  rw [← he,gamS]
  exact (lhd_diag_seed ho hc (lt_irrefl' _) (h.seed le_rfl ho) n).1

#print axioms covers
end Start
end Ytosk.Inverse.Normal
