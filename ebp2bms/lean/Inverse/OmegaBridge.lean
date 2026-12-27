import Inverse.OmegaIntervals

/-! # A closure test entirely inside an interval between two barriers -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y : T}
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
open Grove
variable {a b : exbOT.State}

def Near (D A : trio.State) (a : exbOT.State) : Prop :=
  ∃ B : trio.State, TRIO.seqlex D.1 B.1 ∧ TRIO.seqlex B.1 A.1 ∧ Val B.1 (readTerm a.1)

/-- All matrix and term comparisons in this condition are syntactic.
The upper endpoint is included only on the term side. -/
def Bridge (D E : trio.State) (x y : T) : Prop :=
  ∀ (A : trio.State) (a : exbOT.State), TRIO.seqlex D.1 A.1 → TRIO.seqlex A.1 E.1 →
    Width.critical (readTerm a.1) = true → x < readTerm a.1 → readTerm a.1 ≤ y →
    (∀ b, exbOT.Rel b a → x < readTerm b.1 → Near D A b) →
      Near D A a ∨ Val A.1 (readTerm a.1)

theorem near_iff (lo : Barrier D x) (hl : rank D < rank A) (ih : Earlier A)
    (ha : x < readTerm a.1) : Near D A a ↔ Term.val a.1 < rank A := by
  refine ⟨fun ⟨B,_,hb,hv⟩ => (Width.before ih).mp ⟨B,hb,hv⟩,fun h => ?_⟩
  obtain ⟨B,hb,hv⟩ := (Width.before ih).mpr h
  have hd : Earlier D := fun E he => ih E (BMRank.rank_lt_iff.mp ((BMRank.lt he).trans hl))
  have he := (BMRank.value_lt lo.ot ((read_ot _).mpr a.2.1)).mpr ha
  rw [← lo.correct hd,value,write_read,← Width.earlier_value ih (Peel.lex.mpr hb) hv] at he
  exact ⟨B,Peel.lex.mp he,hb,hv⟩

theorem full_rank (lo : Barrier D x) (hl : rank D < rank A) (ih : Earlier A)
    (h : ∀ b, exbOT.Rel b a → x < readTerm b.1 → Near D A b) :
    Term.val a.1 ≤ rank A := by
  have hd : Earlier D := fun E he => ih E (BMRank.rank_lt_iff.mp ((BMRank.lt he).trans hl))
  rw [← Term.rank_exbOT_eq_val a,IsWellFounded.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨b,hb⟩
  rw [Order.succ_le_iff,Term.rank_exbOT_eq_val]
  rcases lt_or_ge x (readTerm b.1) with hx|hx
  · exact (near_iff lo hl ih hx).mp (h b hb hx)
  have he := BMRank.value_le ((read_ot _).mpr b.2.1) lo.ot hx
  rw [← lo.correct hd,value,write_read] at he
  exact he.trans_lt hl

theorem bridge_of (lo : Barrier D x) (h : Earlier E) : Bridge D E x y := by
  intro A a hD hE _ hx _ ht
  have hl := Peel.lex.mpr hD
  have hh := Peel.lex.mpr hE
  have ih : Earlier A := fun B hb => h B (BMRank.rank_lt_iff.mp ((BMRank.lt hb).trans hh))
  rcases (full_rank lo hl ih ht).eq_or_lt with he|he
  · right
    have hc := BMRank.of_tree (A := A) (h A (BMRank.rank_lt_iff.mp hh))
    have heq := Common.term_inj (a := (⟨writeTerm (evaluate A.1),
      (read_ot _).mp (by rw [read_write];exact hc.1),
      (read_lt _ _).mp (by rw [read_write];exact val_lt_Om1 (evaluate_val A.2.1 A.2.2))⟩ :
        exbOT.State)) (b := a) (hc.2.symm.trans he.symm)
    subst a
    rw [read_write]
    exact evaluate_val A.2.1 A.2.2
  exact .inl ((near_iff lo hl ih hx).mpr he)

theorem cross (lo : Barrier D x) (hi : Barrier E y) (hD : Earlier D)
    (h : Bridge D E x y) : Earlier E := by
  apply Shield.localize
  intro A hl ih hp hu
  rcases lt_trichotomy (rank A) (rank D) with hd|hd|hd
  · exact BMRank.of_tree (A := A) (hD _ (BMRank.rank_lt_iff.mp hd))
  · rw [Common.injective hd]
    apply BMRank.of_tree
    unfold Certified;rw [lo.value];exact lo.tree hD
  obtain ⟨a,he,hc,_⟩ := Width.candidate hp ih hu
  have hx : x < readTerm a.1 := by
    rw [← BMRank.value_lt lo.ot ((read_ot _).mpr a.2.1),← lo.correct hD,value,write_read,← he]
    exact hd
  have hy : readTerm a.1 ≤ y := by
    by_contra! hn
    have he' := (BMRank.value_lt hi.ot ((read_ot _).mpr a.2.1)).mpr hn
    rw [value,value,write_read,← he] at he'
    exact he'.not_ge (hi.upper hl.le ih)
  have hh := h A a (Peel.lex.mp hd) (Peel.lex.mp hl) hc hx hy (by
    intro b hb hb'
    rw [near_iff lo hd ih hb',he]
    exact Term.val_lt_val b.2.1 a.2.1 (Term.exbOT_Rel_lt hb).2.2)
  exact Width.conclude he (hh.resolve_left (fun hn => ((near_iff lo hd ih hx).mp hn).ne he.symm))

theorem bridge_iff (lo : Barrier D x) (hi : Barrier E y) (hl : x < y) :
    Earlier E ↔ Earlier D ∧ Bridge D E x y := by
  have hh := (lo.compare hi).mpr hl
  exact ⟨fun h => ⟨fun B hb => h B (BMRank.rank_lt_iff.mp ((BMRank.lt hb).trans hh)),
    bridge_of lo h⟩,fun h => cross lo hi h.1 h.2⟩

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.bridge_iff
