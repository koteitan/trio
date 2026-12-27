import Inverse.WidthShape

/-! # A closure test on initial segments for the remaining input syntax -/
namespace Ytosk.Inverse.Width
open T Relation Forest Graft
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open BMRank (rank value Correct)
open Weak (Base)
open Grove
variable {A B : trio.State} {a : exbOT.State} {x y p b t c : T}


def Before (A : trio.State) (a : exbOT.State) : Prop :=
  ∃ B : trio.State, TRIO.seqlex B.1 A.1 ∧ Val B.1 (readTerm a.1)

def Through (A : trio.State) (a : exbOT.State) : Prop :=
  Before A a ∨ Val A.1 (readTerm a.1)

theorem earlier_value (ih : Earlier A) (hb : rank B < rank A)
    (hv : Val B.1 (readTerm a.1)) : rank B = Term.val a.1 := by
  have he := (BMRank.of_tree (A := B) (ih B (BMRank.rank_lt_iff.mp hb))).2
  rwa [val_unique (evaluate_val B.2.1 B.2.2) hv,value,write_read] at he

theorem before (ih : Earlier A) : Before A a ↔ Term.val a.1 < rank A := by
  constructor
  · rintro ⟨B,hl,hv⟩
    have hb := Peel.lex.mpr hl
    exact (earlier_value ih hb hv).symm.trans_lt hb
  intro hl
  obtain ⟨B,he,_⟩ := Common.realizes A hl.le
  have hb := he.trans_lt hl
  have hc := BMRank.of_tree (A := B) (ih B (BMRank.rank_lt_iff.mp hb))
  have ho : isOT (readTerm a.1) = true := (read_ot _).mpr a.2.1
  have heq : value (evaluate B.1) = value (readTerm a.1) := by
    rw [← hc.2,he,value,write_read]
  have hq : evaluate B.1 = readTerm a.1 := by
    rcases lt_trichotomy (evaluate B.1) (readTerm a.1) with h|h|h
    · exact (((BMRank.value_lt hc.1 ho).mpr h).ne heq).elim
    · exact h
    · exact (((BMRank.value_lt ho hc.1).mpr h).ne heq.symm).elim
  exact ⟨B,Peel.lex.mp hb,hq ▸ evaluate_val B.2.1 B.2.2⟩

/-- If the entire fundamental sequence occurs strictly before A, the
limit occurs by A. No choice of inverse or ordering of the witnesses is required. -/
def ClosedAt (A : trio.State) (a : exbOT.State) : Prop :=
  (∀ b, exbOT.Rel b a → Before A b) → Through A a

theorem closed_of_complete (h : Complete) (A : trio.State) (a : exbOT.State) : ClosedAt A a := by
  intro ht
  obtain ⟨M,hv,he⟩ := Common.complete_iff_exists.mp h a
  rcases lt_trichotomy (rank M) (rank A) with hl|hl|hl
  · exact .inl ⟨_,Peel.lex.mp hl,hv⟩
  · exact .inr (Common.injective hl ▸ hv)
  have ha := (Common.convert_iff.mp h).1 a
  have hm := Common.injective (he.trans (Common.rank_convert ha).symm)
  subst M
  obtain ⟨E,he',hr⟩ : ∃ E, ReflTransGen trio.Rel A E ∧ trio.Rel E (Common.convert a) := by
    cases BMRank.rank_lt_iff.mp hl with
    | single hr => exact ⟨_,.refl,hr⟩
    | tail he hr => exact ⟨_,he.to_reflTransGen,hr⟩
  obtain ⟨b,hb,hs,hc⟩ := Common.cofinal ha hr
  obtain ⟨D,hd,hv'⟩ := ht b hs
  have hq := (Common.pair_of_complete h _ _).mpr hv'
  have heq := Common.injective (hq.trans (Common.rank_convert hb).symm)
  subst D
  exact ((Peel.lex.mpr hd).not_ge (BMRank.le (he'.trans hc))).elim

theorem extend (ih : Earlier A) (he : rank A = Term.val a.1) (h : ClosedAt A a) :
    Val A.1 (readTerm a.1) := by
  have ht : ∀ b, exbOT.Rel b a → Before A b := by
    intro b hb
    rw [before ih,he]
    exact Term.val_lt_val b.2.1 a.2.1 (Term.exbOT_Rel_lt hb).2.2
  exact (h ht).resolve_left fun hh => ((before ih).mp hh).ne he.symm

theorem conclude (he : rank A = Term.val a.1) (h : Val A.1 (readTerm a.1)) : Correct A := by
  unfold Correct
  rw [val_unique (evaluate_val A.2.1 A.2.2) h,value,write_read]
  exact ⟨(read_ot _).mpr a.2.1,he⟩

theorem closure_iff : Complete ↔ ∀ A a, critical (readTerm a.1) = true → ClosedAt A a := by
  refine ⟨fun h A a _ => closed_of_complete h A a,fun h => Diagonal.complete_above.mpr ?_⟩
  intro A ih hp hl
  obtain ⟨a,he,ha,_⟩ := candidate hp ih hl
  exact conclude he (extend ih he (h A a ha))

theorem upper_iff : Complete ↔ ∀ a : exbOT.State, critical (readTerm a.1) = true →
    ∃ B : trio.State, Val B.1 (readTerm a.1) ∧ rank B ≤ Term.val a.1 := by
  constructor
  · intro h a _
    obtain ⟨B,hv,he⟩ := Common.complete_iff_exists.mp h a
    exact ⟨B,hv,he.le⟩
  intro h
  apply Diagonal.complete_above.mpr
  intro A ih hp hl
  obtain ⟨a,he,ha,_⟩ := candidate hp ih hl
  obtain ⟨B,hv,hb⟩ := h a ha
  rw [← he] at hb
  rcases hb.eq_or_lt with e|e
  · exact conclude he (Common.injective e ▸ hv)
  · exact (e.ne ((earlier_value ih e hv).trans he.symm)).elim


/-- The statement on equal-rank pairs can itself be restricted to this
decidable syntax, without requiring completeness on smaller inputs. -/
theorem agreement_iff : Complete ↔ ∀ (a : exbOT.State) (A : trio.State),
    critical (readTerm a.1) = true → rank A = Term.val a.1 → Val A.1 (readTerm a.1) := by
  refine ⟨fun h a A _ => Common.complete_iff_agreement.mp h a A,
    fun h => Diagonal.complete_above.mpr ?_⟩
  intro A ih hp hl
  obtain ⟨a,he,ha,_⟩ := candidate hp ih hl
  exact conclude he (h a A ha he)

/-- The test even works with a length-dependent upper bound and only at
syntactically selected matrices. -/
theorem restricted_iff : Complete ↔ ∀ (A : trio.State) (a : exbOT.State),
    Weak.Blocks.Pending Peak.rule A → TRIO.seqlex Diagonal.roof.1 A.1 →
    critical (readTerm a.1) = true →
    readTerm a.1 ≤ readTerm (Common.marker (budget A.1.length)).1 → ClosedAt A a := by
  refine ⟨fun h A a _ _ _ _ => closed_of_complete h _ _,fun h => Diagonal.complete_above.mpr ?_⟩
  intro A ih hp hl
  obtain ⟨a,he,ha,hb⟩ := candidate hp ih hl
  refine conclude he (extend ih he (h A a hp (Peel.lex.mp hl) ha (le_of_not_gt fun ht => ?_)))
  exact hb.not_gt (Term.val_lt_val (Common.marker _).2.1 a.2.1 ((read_lt _ _).mp ht))

/-- If the conjecture fails, the failure can always be seen at the limit of
an actual fundamental sequence that already has its witnesses below A. -/
theorem failure (h : ¬ Complete) : ∃ (A : trio.State) (a : exbOT.State),
    Earlier A ∧ Weak.Blocks.Pending Peak.rule A ∧ rank Diagonal.roof < rank A ∧
    critical (readTerm a.1) = true ∧ rank A = Term.val a.1 ∧
    (∀ b, exbOT.Rel b a → Before A b) ∧ ¬ Through A a := by
  rw [Diagonal.complete_above] at h
  push Not at h
  obtain ⟨A,ih,hp,hl,hc⟩ := h
  obtain ⟨a,he,ha,_⟩ := candidate hp ih hl
  refine ⟨A,a,ih,hp,hl,ha,he,?_,?_⟩
  · intro b hb
    rw [before ih,he]
    exact Term.val_lt_val b.2.1 a.2.1 (Term.exbOT_Rel_lt hb).2.2
  · rintro (hv|hv)
    · exact ((before ih).mp hv).ne he.symm
    · exact hc (conclude he hv)

end Ytosk.Inverse.Width

#print axioms Ytosk.Inverse.Width.closure_iff
#print axioms Ytosk.Inverse.Width.upper_iff
#print axioms Ytosk.Inverse.Width.agreement_iff
#print axioms Ytosk.Inverse.Width.restricted_iff
#print axioms Ytosk.Inverse.Width.failure
