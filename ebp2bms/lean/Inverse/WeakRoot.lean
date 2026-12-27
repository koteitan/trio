import Inverse.WeakNormalize

/-! # The value at a single root before proving OT -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


theorem sum_form (l : List T) : Form (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => exact .zero
  | append_singleton => rw [sumN_snoc];exact normal _

theorem raw_form (M : Mat) : Form (Snoc.arg M) := sum_form _

theorem root_formula (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) :
    (valuation M).o 0 = psi z (spArg z z (Snoc.arg M)) z := by
  have h10 := e1_of_col (mem_roots.mp (show 0 ∈ roots M by rw [ha.roots_eq hs];simp)).2
  obtain ⟨he,hv⟩ := consistent hs hn 0 (List.length_pos_iff.mpr ha.1)
  rw [he,oRhs,hv,vRhs,if_pos h10]
  change sf (psi z (Snoc.arg M) z) = _
  rw [sf,sf,(raw_form M).fixed,sp_eq_spArg,add_z_right]

theorem sum_zeros (l : List T) (n : Nat) :
    sumN (l ++ List.replicate n z) = sumN l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',← List.append_assoc,sumN_snoc,ih,add_z_right,(sum_form _).fixed]

theorem atomic_root (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) :
    evaluate M = (valuation M).o 0 := by
  have hh := consistent hs hn
  have hpos := List.length_pos_iff.mpr ha.1
  have hz := (mem_roots.mp (show 0 ∈ roots M by rw [ha.roots_eq hs];simp)).2
  let f := fun i => if col M i = (0,0,0) then (valuation M).o i else z
  have hf : f 0 = (valuation M).o 0 := if_pos hz
  have ht : (List.range M.length).map f =
      [(valuation M).o 0] ++ List.replicate (M.length-1) z := by
    apply List.ext_getElem (by simp;omega)
    rintro (_|i) hi hi'
    · simpa using hf
    simp only [List.getElem_map,List.getElem_range,List.singleton_append,List.getElem_cons_succ,
      List.getElem_replicate]
    apply if_neg
    intro he
    have hm := ha.2 (i+1) (by omega) (by simpa using hi)
    rw [e0_of_col he] at hm;contradiction
  change sumN ((List.range M.length).map f) = _
  rw [ht,sum_zeros,show [(valuation M).o 0] = [] ++ [(valuation M).o 0] from rfl,
    sumN_snoc,sumN_nil,add_z_left,(hh 0 hpos).1,oRhs,idempotent]

theorem eval_atomic (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) :
    evaluate M = psi z (spArg z z (Snoc.arg M)) z :=
  (atomic_root ha hs hn).trans (root_formula ha hs hn)

theorem tail_atomic (hf : Free M) (hs : Std M) (hn : M ≠ SRO) :
    Fixed.Tail (spArg z z (Snoc.arg M)) :=
  Fixed.sp_tail (Fixed.high ((sInvX_std' hs).resolve_left hn) hf (consistent hs hn)) trivial

theorem fold {l : List T} (h : Form (app (sumN l) t)) :
    sumN (l ++ summands t) = app (sumN l) t := by
  induction t generalizing l with
  | z => simp [summands]
  | psi a b c _ _ ih =>
    have he : app (sumN l) (psi a b c) = app (app (sumN l) (psi a b z)) c :=
      (app_assoc (sumN l) (psi a b z) c).symm
    rw [he] at h ⊢
    have ho := h.left
    have hs : sumN (l ++ [psi a b z]) = app (sumN l) (psi a b z) := by
      rw [sumN_snoc,ho.sum,ho.fixed]
    rw [← hs] at h ⊢
    rw [← ih h,List.append_assoc];rfl

#print axioms atomic_root
#print axioms eval_atomic
end Ytosk.Inverse.Weak

