import Inverse.LocateMarkers

/-! # Prefix values in a shifted copy of an arbitrary forest -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top seq F width chunk push)
open Continuity Stack
variable {x : T} {ρ : Valn}

structure Readable (M : Mat) : Prop where
  std : standard M
  values : Roots M (evaluate M)

theorem first_readable (k : Nat) : Readable (Mlen k) := by
  have hs := (first_visit k).spec.1
  refine ⟨hs,?_⟩
  cases k with
  | zero => exact Roots.two (Interval.high_step 0)
  | succ k =>
    have ha : Atomic (Mlen (k+1)) := by
      refine ⟨List.length_pos_iff.mp (by simp),?_⟩
      intro i hi hi'
      simp only [Mlen_length] at hi'
      rw [Mlen_e0 hi',if_neg hi.ne'];omega
    have hc := consistent hs.1 hs.2
    have ho : isOT ((valuation (Mlen (k+1))).o 0) = true := by
      by_cases he : k = 0
      · subst k;decide
      by_cases hh : (k+1)%3 = 2
      · obtain ⟨j,hj⟩ : ∃ j, k+1 = 1+3*j+1 := ⟨k/3,by omega⟩
        rw [hj,stem,(Strip.stem_data j).1];exact Strip.hot _
      rcases (show (k+1)%3 = 1 ∨ (k+1)%3 = 0 by omega) with hm|hm
      · exact (Markers.base_terms (β := one) (.inl ⟨hm,rfl⟩) (by omega) hc).1
      exact (Markers.base_terms (β := w2) (.inr ⟨hm,rfl⟩) (by omega) hc).1
    have hr := atom hc ha hs.1 hs.2 ho
    rw [hr.value hs.1 hs.2];exact hr

namespace Readable
theorem inv (ht : Readable M) : SInvX M := (sInvX_std' ht.std.1).resolve_left ht.std.2
open Markers

theorem root_sum (ht : Readable M) (hc : Cons M ρ) : sumN ((roots M).map ρ.o) = (evaluate M) := by
  have h := ht.values
  obtain ⟨r,hr⟩ := rk_std ht.std.1 ht.std.2
  have he : (roots M).map ρ.o = summands (evaluate M) := by simpa using h.eq [] ρ r hc hr
  rw [he]; exact eq_of_summands (sumN_dec _ h.single h.dec).2

theorem terminal (ht : Readable M) (hc : Cons (push k M) ρ) :
    sumN ((children (push k M) (Markers.width k-1)).map ρ.o) = (evaluate M) := by
  have hw := Shift.base (ht.inv)
  have he := root_sum ht (Shift.inner hw (Shift.inner (Shift.shift hw)
    (Shift.inner (Shift.shift (Shift.shift hw)) hc)))
  rw [kids k (ht.inv),List.map_map]
  simpa [Graft.inside,ix,chunk,Function.comp_def] using he

theorem subscript (ht : Readable M) (hc : Cons (push k M) ρ) :
    ρ.v (Markers.width k-2) = q (evaluate M) := by
  have h := spine k (ht.inv)
  have hw : 3 ≤ Markers.width k := by unfold Markers.width; omega
  have hi : Markers.width k-2+1 < Markers.width k := by omega
  have hl : Markers.width k-2 < Markers.width k := by omega
  have he : entry (push k M) 2 (Markers.width k-2) = 1 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg (by omega),if_neg (by unfold Markers.width; omega)]
  rw [(hc _ (hl.trans_le h.size)).2,vRhs,h.row1 hl (by omega),he,if_neg one_ne_zero,
    if_neg one_ne_zero,h.par1 hl (by omega),vOpt,h.zero hc,add_z_left,before hi,chunk,
    Mlen_children_AB hi (by omega) (by unfold Markers.width; omega),List.map_singleton,bumpTerm,
    if_pos (h.bumpA hi (by omega) (by unfold Markers.width; omega)),show Markers.width k-2+1 = Markers.width k-1 by omega,
    terminal ht hc]
  have ho := ht.values.ot
  have hs : sumN [one,omega (evaluate M)] = add one (omega (evaluate M)) := by
    simp [sumN,sf_ot isOT_one,sf_ot (isOT_add isOT_one (isOT_omega ho))]
  rw [hs]; exact sf_ot (q_ot ho)

theorem push_data (ht : Readable M) (hl : (evaluate M) < top k)
    (hs : Std (push k M)) (hn : push k M ≠ SRO) :
    (valuation (push k M)).o 0 = F k (q (evaluate M)) ∧ Snoc.arg (push k M) = tw (q (evaluate M)) (k+1) ∧
    evaluate (push k M) = F k (q (evaluate M)) ∧ Readable (push k M) := by
  have hc := consistent hs hn
  have d := q_seed ht.values.ot hl
  have h := spine k (ht.inv)
  have hv := subscript ht hc
  have he := d.result h hc hv
  have hm := atom hc (Graft.atomic (chunk_atom k)) hs hn (by rw [he]; exact d.outer)
  exact ⟨he,d.argument h hc hv,(hm.value hs hn).trans he,⟨hs,hn⟩,by rw [hm.value hs hn];exact hm⟩

end Readable

/-- A strictly increasing finite list of prefix values, including the empty prefix. -/
structure Line (k : Nat) (M : Mat) : Prop where
  read : ∀ i, i ≤ M.length → Readable (M.take i)
  small : ∀ i, i ≤ M.length → evaluate (M.take i) < top k
  step : ∀ i, i < M.length → evaluate (M.take i) < evaluate (M.take (i+1))

theorem Line.lt (h : Line k M) (hh : i < j) (hj : j ≤ M.length) :
    evaluate (M.take i) < evaluate (M.take j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff.mp hh |>.eq_or_lt with he|hl
    · rw [he];exact h.step _ hj
    exact (ih hl (by omega)).trans (h.step _ hj)

theorem first_line (k : Nat) : Line k (chunk k) := by
  unfold chunk
  constructor
  · intro i hi;rw [Mlen_length] at hi;rw [Mlen_take hi];exact first_readable _
  · intro i hi;rw [Mlen_length] at hi
    rw [Mlen_take hi,← Markers.eval_top,← whole]
    exact first_mono (by unfold Markers.width at hi;omega : i < 1+3*(k+1))
  intro i hi
  rw [Mlen_length] at hi
  rw [Mlen_take hi.le,Mlen_take hi];exact (first_ot _).2

theorem push_take (k : Nat) (M : Mat) (i : Nat) :
    (push k M).take (Markers.width k+i) = push k (M.take i) := by
  have hh (N : Mat) (j : Nat) : (Graft.graft [] N).take j = Graft.graft [] (N.take j) := by
    simpa using Graft.take [] N j
  unfold push Markers.shift
  rw [← show (chunk k).length = Markers.width k from Mlen_length,Graft.take,hh,hh]

theorem before_take (M : Mat) (hi : i ≤ Markers.width k) :
    (push k M).take i = (chunk k).take i := by
  rw [← pre k M,List.take_take,min_eq_left hi]

theorem Line.push_line (h : Line k M) (hs : standard (push k M)) : Line k (push k M) := by
  have hp (i : Nat) (hi : i ≤ M.length) :
      evaluate ((push k M).take (Markers.width k+i)) = F k (q (evaluate (M.take i))) ∧
      Readable ((push k M).take (Markers.width k+i)) := by
    have hh := Sibling.take (i := Markers.width k+i) hs
    rw [push_take] at hh ⊢
    exact ((h.read i hi).push_data (h.small i hi) hh.1 hh.2).2.2
  constructor
  · intro i hi
    rw [Continuity.len] at hi
    rcases le_total i (Markers.width k) with hl|hl
    · rw [before_take M hl];exact (first_line k).read _ (by simpa [chunk])
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (hp j (by omega)).2
  · intro i hi
    rw [Continuity.len] at hi
    rcases le_total i (Markers.width k) with hl|hl
    · rw [before_take M hl];exact (first_line k).small _ (by simpa [chunk])
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
    have hj : j ≤ M.length := by omega
    rw [(hp j hj).1,Markers.top_eq]
    exact Markers.F_lt k (Continuity.countable (q_bound (h.read j hj).values.ot (h.small j hj)))
  intro i hi
  rw [Continuity.len] at hi
  rcases lt_or_ge i (Markers.width k) with hl|hl
  · rw [before_take M hl.le,before_take M hl];exact (first_line k).step _ (by simpa [chunk])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hj : j < M.length := by omega
  rw [Nat.add_assoc, (hp j hj.le).1,(hp (j+1) hj).1]
  exact Markers.F_lt k (q_lt (h.read j hj.le).values.ot (h.read (j+1) hj).values.ot (h.step j hj))

theorem second_line (k n : Nat) : Line k (B k (n+1)).1 := by
  induction n with
  | zero => rw [Markers.B_one];exact first_line _
  | succ n ih =>
    have hs : standard (B k (n+1+1)).1 := (B k (n+1+1)).2
    rw [Markers.B_succ] at hs ⊢
    exact ih.push_line hs

#print axioms Line.push_line
#print axioms second_line
end Ytosk.Inverse.Locate
