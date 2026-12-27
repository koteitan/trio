import Inverse.OmegaIntervals

/-! # The omega-subscript clause of Val is an uncollapsed application -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s t : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)
open OmegaTower (top matrixAt)
open Forest (Earlier Atomic Certified)
variable {D E : trio.State} {u : Mode}

open Mountain (upper)

theorem Below.index (h : Below u m (psi s y c)) : s ≤ wT := by
  have ht : s < add wT one := (psi_lt_psi_z_iff.mp
    (h.1.trans (gate_max m))).resolve_right (fun h => not_lt_z _ h.2)
  rw [add_one_eq_app,← succ] at ht
  exact lt_succ_iff.mp ht

theorem Below.rise (h : Below u m x) : x < upper x := by
  induction x with
  | z => exact z_lt_psi _ _ _
  | psi s y c _ ih _ =>
    rcases h.index.eq_or_lt with rfl|hs
    · exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(ih h.2.1).trans_le (head_le_self (psi wT y c))⟩)
    exact psi_lt_psi_z_iff.mpr (.inl hs)

theorem Below.exposed (h : Below u m x) (hf : Form x)
    (hy : psi s y z ∈ summands x) (hs : ¬ s < wT) : y < head x := by
  induction x with
  | z => contradiction
  | psi a b c _ _ ih =>
    rcases List.mem_cons.mp hy with he|he
    · obtain ⟨rfl,rfl,_⟩ := T.psi.inj he
      have he := le_antisymm h.index (le_of_not_gt hs)
      subst s
      exact h.2.1.rise
    obtain ⟨_,_,hc,hl,_⟩ := cons_iff.mp hf
    exact (ih h.2.2 hc he).trans_le hl

theorem Below.flat (h : Below u m x) (hf : Form x) : Weak.Flat wT x :=
  fun hy hs => (h.exposed hf hy hs).trans_le (head_le_self x)

theorem Below.fixed (h : Below u m x) (hf : Form x) : sf (upper x) = upper x :=
  (show Form (upper x) from .cons (.of_ot (by decide)) hf .zero (z_le _) (h.flat hf)).fixed

theorem Below.standard (h : Below u m x) : isOT (upper x) = true ↔ isOT x = true := by
  refine ⟨isOT_arg,fun ho => isOT_psi_iff.mpr ⟨by decide,ho,rfl,z_le _,?_⟩⟩
  intro q hq
  induction x with
  | z => contradiction
  | psi s y c _ iy ic =>
    rw [comps] at hq
    rcases List.mem_append.mp hq with hh|hh
    · split at hh
      · contradiction
      rename_i hs
      have he := le_antisymm h.index (le_of_not_gt hs)
      subst s
      have hl := h.2.1.rise.trans_le (head_le_self (psi wT y c))
      rcases List.mem_cons.mp hh with rfl|hh
      · exact hl
      rcases List.mem_append.mp hh with hh|hh
      · exact (iy h.2.1 (isOT_arg ho) hh).trans hl
      have : comps wT wT = [] := by decide
      rw [this] at hh
      contradiction
    exact (ic h.2.2 (isOT_rest ho) hh).trans (rest_lt ho)

theorem Track.zero_below (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hh : High M i) (hj : j ∈ children M i) : entry M 2 j = 0 := by
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  by_contra! hn
  have hi := (h.active hs hJ ((par_lt _ _ _ _ hp).trans hl) hh).1
  exact hn (h.edge hl hp hi (hJ j i hn hp)).2.1

theorem uncollapsed (h : Track M (m+1) f) (hs : SInvX M) (hJ : RowJ M)
    (hc : Cons M ρ) (hr : Rk M rk) (hi : i < M.length) (hh : High M i) :
    ρ.o i = upper (sumN ((children M i).map ρ.o)) ∧
    (isOT (ρ.o i) = true ↔ isOT (sumN ((children M i).map ρ.o)) = true) := by
  have hv := ((subscript h hs hJ hc hr hi).resolve_right (fun ht => ht.1 hh)).2
  have hm : (children M i).map (cnt M ρ i) = (children M i).map ρ.o :=
    List.map_congr_left fun _ hj => Lift.clean (h.zero_below hs hJ hh hj)
  have hb : Below .row (m+1) (sumN ((children M i).map ρ.o)) := by
    rw [← hm]
    exact Below.sum (argument (by trivial) hc hr hi
      (fun _ hj _ _ => (column h hs hJ hc hr hj (u := .row) (by simp)).1))
  have he := hb.fixed (sum_form _)
  unfold upper at he
  rw [(hc i hi).1,oRhs,hv,hm,he]
  exact ⟨rfl,hb.standard⟩


theorem omega_column (h : rank A < rank wall) (hc : Cons A.1 ρ) (hr : Rk A.1 rk)
    (hi : i < A.1.length) (hv : ρ.v i = wT) :
    ρ.o i = upper (sumN ((children A.1 i).map ρ.o)) ∧
    (isOT (ρ.o i) = true ↔ isOT (sumN ((children A.1 i).map ρ.o)) = true) := by
  obtain ⟨m,hm⟩ := safe_iff.mpr h
  obtain ⟨f,hf⟩ := fits_iff.mpr ((fits_iff.mp hm).trans (increasing (Nat.lt_succ_self m)))
  obtain ⟨hs,hJ⟩ := sInvXJ_std A.2.1 A.2.2
  apply uncollapsed hf hs hJ hc hr hi
  rcases subscript hf hs hJ hc hr hi with hh|hh
  · exact hh.1
  exact ((Deep.nat_lt _).ne (hh.2.symm.trans hv)).elim

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.omega_column
