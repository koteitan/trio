import Inverse.WidthExpand

/-! # Agreement at equal ranks suffices. No comparison of the heights is needed. -/
namespace Ytosk.Inverse.Common
open T Relation Forest
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open BMRank (rank Correct)
variable {A B : trio.State} {a : exbOT.State}
noncomputable section

/-- A bound on the rank of a matrix using *only* its children, even if
its own raw evaluation is not a standard term. -/
theorem bounded (h : ∀ B, trio.Rel B A → isOT (evaluate B.1) = true ∧
    rank B ≤ BMRank.value (evaluate B.1)) :
    rank A ≤ Term.val (marker (Width.budget A.1.length)).1 := by
  by_cases he : A.1 = []
  · rw [BMRank.empty he]; exact zero_le
  rw [BMRank.eqn _ he]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨ho,hr⟩ := h _ ⟨he,n,rfl⟩
  apply Order.succ_le_iff.mpr
  apply hr.trans_lt
  have hl := (BMRank.value_lt ho ((read_ot _).mpr (marker (Width.budget A.1.length)).2.1)).mpr
    (Width.marker A.2.1 A.2.2 n)
  rwa [BMRank.value,BMRank.value,write_read] at hl

theorem under (h : ∀ B, trio.Rel B A → Correct B) : rank A < ceiling :=
  (bounded (fun B hb => ⟨(h B hb).1,(h B hb).2.le⟩)).trans_lt (term_below _)

/-- A one-sided estimate on the common initial segment already bounds the height. -/
theorem upper (h : ∀ (A : trio.State), rank A < ceiling →
    isOT (evaluate A.1) = true ∧ rank A ≤ BMRank.value (evaluate A.1)) : height ≤ ceiling := by
  by_contra! he
  obtain ⟨A,ha⟩ := (range_iff _).mpr he
  have hh := bounded (A := A) fun B hb => h B ((BMRank.decrease hb).trans_eq ha)
  exact (hh.trans_lt (term_below _)).ne ha

theorem upper_of_agreement (h : Agreement) : height ≤ ceiling :=
  upper fun _ hA => ⟨(correct h hA).1,(correct h hA).2.le⟩

theorem agreement_height (h : Agreement) : height = ceiling :=
  le_antisymm (upper_of_agreement h) (lower h)

theorem complete_iff_agreement : Complete ↔ Agreement :=
  ⟨fun h => (complete_iff.mp h).1,fun h => complete_iff.mpr ⟨h,upper_of_agreement h⟩⟩

theorem complete_iff_sound : Complete ↔ ∀ a, Val (convert a).1 (readTerm a.1) :=
  complete_iff_agreement.trans sound_iff.symm

/-- Existence of a representative of the right rank for every term suffices.
The reverse implication, uniqueness and surjectivity are consequences. -/
theorem complete_iff_exists : Complete ↔ ∀ a : exbOT.State, ∃ A : trio.State,
    Val A.1 (readTerm a.1) ∧ rank A = Term.val a.1 := by
  constructor
  · intro h a
    exact ⟨convert a,complete_iff_sound.mp h a,rank_convert ((convert_iff.mp h).1 a)⟩
  intro h
  apply complete_iff_agreement.mpr
  intro a A ha
  obtain ⟨B,hb,he⟩ := h a
  rwa [injective (ha.trans he.symm)]

theorem complete_iff_below : Complete ↔ ∀ A : trio.State, rank A < ceiling → Correct A := by
  refine ⟨fun h A _ => BMRank.complete_iff.mp h A,fun h => BMRank.complete_iff.mpr fun A => ?_⟩
  exact h A ((below A).trans_le (upper fun B hb => ⟨(h B hb).1,(h B hb).2.le⟩))

theorem first_failure (h : ¬ Complete) : ∃ (A : trio.State) (a : exbOT.State),
    (∀ B, rank B < rank A → Correct B) ∧
    rank A = Term.val a.1 ∧ ¬ Val A.1 (readTerm a.1) ∧
    Term.val a.1 ≤ Term.val (marker (Width.budget A.1.length)).1 := by
  have ht : ∃ A : trio.State, ¬ Correct A := not_forall.mp (mt BMRank.complete_iff.mpr h)
  obtain ⟨A,ha,hm⟩ := bm4_wf.transGen.has_min { A | ¬ Correct A } ht
  have he : ∀ B, rank B < rank A → Correct B :=
    fun B hb => by_contra fun hh => hm B hh (BMRank.rank_lt_iff.mp hb)
  have hl := bounded (A := A) fun B hb =>
    ⟨(he B (BMRank.decrease hb)).1,(he B (BMRank.decrease hb)).2.le⟩
  obtain ⟨a,hr,_⟩ := (matched_term A).mpr (hl.trans_lt (term_below _))
  refine ⟨A,a,he,hr,?_,hr ▸ hl⟩
  intro hv
  apply ha
  unfold Correct
  rw [val_unique (evaluate_val A.2.1 A.2.2) hv,BMRank.value,write_read]
  exact ⟨(read_ot _).mpr a.2.1,hr⟩

end
end Ytosk.Inverse.Common
#print axioms Ytosk.Inverse.Common.bounded
#print axioms Ytosk.Inverse.Common.agreement_height
#print axioms Ytosk.Inverse.Common.complete_iff_agreement
#print axioms Ytosk.Inverse.Common.complete_iff_sound
#print axioms Ytosk.Inverse.Common.complete_iff_exists
#print axioms Ytosk.Inverse.Common.first_failure
