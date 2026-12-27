import Inverse.Blocks

/-! # Inverting the evaluator on a closed initial segment

A cut only needs local descent and evaluation cofinality at the matrices
reachable from its endpoint. Its source and target inherit all brackets
and ranks from the two original rewrite systems.
-/
namespace Ytosk.Inverse
open Googology Googology.Notation.ExBuchholz Relation T Witness
open Term (exbOT exbOT_wf)
open Interval (restrict restrict_wf restrict_rank rel_iff path_iff reach_total)

structure Cut where
  last : trio.State
  good : ∀ A, ReflTransGen trio.Rel A last → Remaining.Local A
  covers : ∀ A, ReflTransGen trio.Rel A last → ∀ t, isOT t = true →
    t < evaluate A.1 → ∃ n, t ≤ evaluate (expand A.1 n)

namespace Cut
variable (U : Cut)

def Below (a : exbOT.State) := readTerm a.1 ≤ evaluate U.last.1
def Inside (A : trio.State) := ReflTransGen trio.Rel A U.last

theorem closed {a b : exbOT.State} (ha : U.Below a) (hr : exbOT.Rel b a) : U.Below b :=
  le_trans ((source_reach a b).mp (.single hr)).le ha

theorem down {A B : trio.State} (ha : U.Inside A) (hr : trio.Rel B A) : U.Inside B :=
  ReflTransGen.head hr ha

theorem smaller {A B : trio.State} (ha : U.Inside A) (h : TransGen trio.Rel B A)
    {x y : T} (hx : Val A.1 x) (hy : Val B.1 y) : y < x := by
  rw [val_unique hx (evaluate_val A.2.1 A.2.2), val_unique hy (evaluate_val B.2.1 B.2.2)]
  clear hx hy
  induction h with
  | single hr => exact (U.good _ ha).2 _ hr
  | tail _ hr ih => exact lt_trans (ih (U.down ha hr)) ((U.good _ ha).2 _ hr)

theorem upper {A : trio.State} (ha : U.Inside A) : evaluate A.1 ≤ evaluate U.last.1 := by
  rcases reflTransGen_iff_eq_or_transGen.mp ha with e | h
  · rw [e]
  · exact (U.smaller .refl h (evaluate_val U.last.2.1 U.last.2.2)
      (evaluate_val A.2.1 A.2.2)).le

theorem unique {A B : trio.State} (ha : U.Inside A) (hb : U.Inside B)
    {x : T} (hx : Val A.1 x) (hy : Val B.1 x) : B = A := by
  rcases reach_total A B with e | h | h
  · exact e
  · exact (lt_irrefl _ (U.smaller ha h hx hy)).elim
  · exact (lt_irrefl _ (U.smaller hb h hy hx)).elim

local instance : WellFoundedRelation trio.State := ⟨trio.Rel, bm4_wf⟩

def descend (t : T) (hot : isOT t = true) (A : trio.State)
    (ha : U.Inside A) (hl : t ≤ evaluate A.1) : {B : trio.State // U.Inside B ∧ Val B.1 t} :=
  if he : evaluate A.1 = t then
    ⟨A, ha, he ▸ evaluate_val A.2.1 A.2.2⟩
  else
    have hlt := lt_of_le_of_ne hl (Ne.symm he)
    have hex := U.covers A ha t hot hlt
    let i := Nat.find hex
    have hr : trio.Rel (trio.step A i) A := ⟨Interval.not_empty hlt, i, rfl⟩
    descend t hot (trio.step A i) (U.down ha hr) (Nat.find_spec hex)
termination_by A
decreasing_by exact hr

def terms : Rewrite := restrict exbOT U.Below (by
  intro a k ha
  by_cases he : a.1 = .nil
  · have e : exbOT.step a k = a := by
      apply Subtype.ext
      change Term.fs a.1 (Term.idx a.1 k) = a.1
      rw [he, Term.fs]
    rwa [e]
  exact U.closed ha ⟨he, k, rfl⟩)

def matrices : Rewrite := restrict trio U.Inside (by
  intro A k ha
  by_cases he : A.1 = []
  · have e : trio.step A k = A := by
      apply Subtype.ext
      change expand A.1 k = A.1
      rw [he, expand_nil']
    rwa [e]
  exact U.down ha ⟨he, k, rfl⟩)

theorem terms_wf : U.terms.WF := restrict_wf exbOT_wf
theorem matrices_wf : U.matrices.WF := restrict_wf bm4_wf

def convert (a : U.terms.State) : U.matrices.State :=
  let r := U.descend (readTerm a.1.1) ((read_ot _).mpr a.1.2.1) U.last .refl a.2
  ⟨r.1, r.2.1⟩

theorem sound (a : U.terms.State) : Val (U.convert a).1.1 (readTerm a.1.1) :=
  (U.descend (readTerm a.1.1) ((read_ot _).mpr a.1.2.1) U.last .refl a.2).2.2

theorem spec (a : U.terms.State) (M : U.matrices.State) :
    U.convert a = M ↔ Val M.1.1 (readTerm a.1.1) := by
  constructor
  · rintro rfl; exact U.sound a
  · intro hv
    exact Subtype.ext (U.unique M.2 (U.convert a).2 hv (U.sound a))

theorem injective : Function.Injective U.convert := by
  intro a b e
  exact Subtype.ext (Subtype.ext (read_inj (val_unique ((U.spec _ _).mp e) (U.sound b))))

theorem onto : Function.Surjective U.convert := by
  intro M
  have hv := evaluate_val M.1.2.1 M.1.2.2
  let a := stateOf _ (U.good _ M.2 |>.1) (val_lt_Om1 hv)
  have he : readTerm a.1 = evaluate M.1.1 := read_write _
  have ha : U.Below a := by unfold Below; rw [he]; exact U.upper M.2
  refine ⟨⟨a, ha⟩, (U.spec _ _).mpr ?_⟩
  change Val _ (readTerm a.1)
  rwa [he]

theorem reach (a b : U.terms.State) :
    TransGen U.matrices.Rel (U.convert b) (U.convert a) ↔ TransGen U.terms.Rel b a := by
  refine path_iff.trans (Iff.trans ?_ (path_iff.trans (source_reach a.1 b.1)).symm)
  constructor
  · exact fun h => U.smaller (U.convert a).2 h (U.sound a) (U.sound b)
  intro hl
  rcases reach_total (U.convert a).1 (U.convert b).1 with e | h | h
  · have he : b = a := U.injective (Subtype.ext e)
    subst b; exact (lt_irrefl _ hl).elim
  · exact h
  · exact absurd (U.smaller (U.convert b).2 h (U.sound b) (U.sound a)) hl.not_gt

theorem cofinal (a : U.terms.State) (c : U.matrices.State) (hr : U.matrices.Rel c (U.convert a)) :
    ∃ b, U.terms.Rel b a ∧ ReflTransGen U.matrices.Rel c (U.convert b) := by
  obtain ⟨d, rfl⟩ := U.onto c
  have hl := (source_reach _ _).mp (path_iff.mp ((U.reach a d).mp (.single hr)))
  have hne : a.1.1 ≠ .nil := by
    intro he
    rw [he, readTerm] at hl
    exact not_lt_z _ hl
  obtain ⟨n, hn⟩ := Term.exbOT_exists_le_step a.1 hne d.1.2.1 ((read_lt _ _).mp hl)
  refine ⟨U.terms.step a n, ⟨hne, n, rfl⟩, ?_⟩
  rcases Term.le_iff_lt_or_eq.mp hn with l | e
  · exact ((U.reach _ _).mpr (path_iff.mpr ((source_reach _ _).mpr
      ((read_lt _ _).mpr l)))).to_reflTransGen
  · rw [show d = U.terms.step a n from Subtype.ext (Subtype.ext e)]

private theorem rank_lt_path {R : Rewrite} [IsWellFounded R.State R.Rel]
    {a b : R.State} (h : TransGen R.Rel b a) :
    IsWellFounded.rank R.Rel b < IsWellFounded.rank R.Rel a := by
  induction h with
  | single hr => exact IsWellFounded.rank_lt_of_rel hr
  | tail _ hr ih => exact lt_trans ih (IsWellFounded.rank_lt_of_rel hr)

theorem rank (a : U.terms.State) :
    Rewrite.rank U.matrices_wf (U.convert a) = Rewrite.rank U.terms_wf a := by
  letI : IsWellFounded U.matrices.State U.matrices.Rel := ⟨U.matrices_wf⟩
  letI : IsWellFounded U.terms.State U.terms.Rel := ⟨U.terms_wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def]
  induction a using WellFounded.induction U.terms_wf with
  | h a ih =>
    refine le_antisymm ?_ ?_
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨c, hc⟩
      obtain ⟨b, hb, hbc⟩ := U.cofinal a c hc
      have hle : IsWellFounded.rank U.matrices.Rel c ≤ IsWellFounded.rank U.matrices.Rel (U.convert b) := by
        rcases reflTransGen_iff_eq_or_transGen.mp hbc with e | l
        · rw [e]
        · exact (rank_lt_path l).le
      rw [ih _ hb] at hle
      exact Order.succ_le_of_lt (lt_of_le_of_lt hle (IsWellFounded.rank_lt_of_rel hb))
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨b, hb⟩
      have hlt := rank_lt_path ((U.reach a b).mpr (.single hb))
      rw [ih b hb] at hlt
      exact Order.succ_le_of_lt hlt


theorem full_rank (a : U.terms.State) :
    Rewrite.rank bm4_wf (U.convert a).1 = Rewrite.rank exbOT_wf a.1 :=
  (restrict_rank bm4_wf (U.convert a)).symm.trans ((U.rank a).trans (restrict_rank exbOT_wf a))

theorem rank_val (a : U.terms.State) :
    Rewrite.rank bm4_wf (U.convert a).1 = Term.val a.1.1 := by
  rw [U.full_rank, Rewrite.rank_def, Term.rank_exbOT_eq_val]

theorem full_cofinal (a : U.terms.State) (c : trio.State) (hr : trio.Rel c (U.convert a).1) :
    ∃ b : U.terms.State, exbOT.Rel b.1 a.1 ∧ ReflTransGen trio.Rel c (U.convert b).1 := by
  let C : U.matrices.State := ⟨c, U.down (U.convert a).2 hr⟩
  obtain ⟨b, hb, hbc⟩ := U.cofinal a C (rel_iff.mpr hr)
  refine ⟨b, rel_iff.mp hb, ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hbc with e | l
  · rw [show c = (U.convert b).1 from congrArg Subtype.val e.symm]
  · exact (path_iff.mp l).to_reflTransGen


/-- A successful result is characterized by the valuation and reachability.
In particular different certified endpoints give identical results on overlaps. -/
def run? (x : Term) : Option Mat :=
  if h : Term.OT x ∧ x < Term.tW ∧ readTerm x ≤ evaluate U.last.1 then
    some (U.convert ⟨⟨x, h.1, h.2.1⟩, h.2.2⟩).1.1
  else none

theorem run_spec (a : U.terms.State) : U.run? a.1.1 = some (U.convert a).1.1 := by
  unfold run?
  rw [dif_pos ⟨a.1.2.1, a.1.2.2, a.2⟩]; rfl

theorem run_iff {x : Term} {M : Mat} : U.run? x = some M ↔
    (∃ A : trio.State, A.1 = M ∧ U.Inside A) ∧ Val M (readTerm x) := by
  constructor
  · unfold run?
    split
    · rename_i h
      let a : U.terms.State := ⟨⟨x, h.1, h.2.1⟩, h.2.2⟩
      intro he
      have e : (U.convert a).1.1 = M := Option.some.inj he
      rw [← e]
      exact ⟨⟨_, rfl, (U.convert a).2⟩, U.sound a⟩
    · simp
  · rintro ⟨⟨A, rfl, ha⟩, hv⟩
    obtain ⟨a, e⟩ := U.onto ⟨A, ha⟩
    have he := U.sound a
    rw [e] at he
    rw [← read_inj (val_unique he hv), U.run_spec, e]

theorem agree (V : Cut) {t : Term} {A B : Mat}
    (h : U.run? t = some A) (k : V.run? t = some B) : A = B := by
  obtain ⟨⟨a, rfl, ha⟩, hx⟩ := U.run_iff.mp h
  obtain ⟨⟨b, rfl, hb⟩, hy⟩ := V.run_iff.mp k
  rcases reach_total a b with e | hl | hl
  · rw [e]
  · exact (lt_irrefl _ (U.smaller ha hl hx hy)).elim
  · exact (lt_irrefl _ (V.smaller hb hl hy hx)).elim

/-- The original finite budget search succeeds when started at any certified endpoint. -/
theorem search_total (a : U.terms.State) :
    ∃ k, searchFrom (readTerm a.1.1) U.last.1 k = some (U.convert a).1.1 := by
  let t := readTerm a.1.1
  suffices ∀ A : trio.State, U.Inside A → t ≤ evaluate A.1 →
      ∃ k, searchFrom t A.1 k = some (U.convert a).1.1 from this U.last .refl a.2
  intro A
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    intro ha hl
    rcases eq_or_lt_of_le hl with e | hlt
    · have hv := evaluate_val A.2.1 A.2.2
      rw [← e] at hv
      have he := U.unique ha (U.convert a).2 hv (U.sound a)
      exact ⟨1, by rw [searchFrom, if_pos ⟨A.2.2, e.symm⟩, he]⟩
    obtain ⟨n, hn⟩ := U.covers _ ha t ((read_ot _).mpr a.1.2.1) hlt
    have h : nextIndex t A.1 (n+1) ≠ none := by
      intro e
      exact List.find?_eq_none.mp e n (List.mem_range.mpr (Nat.lt_succ_self n)) (decide_eq_true hn)
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
    have hr : trio.Rel (trio.step A i) A := ⟨Interval.not_empty hlt, i, rfl⟩
    obtain ⟨k, hk⟩ := ih _ hr (U.down ha hr)
      (of_decide_eq_true (List.find?_some (p := fun j => decide (t ≤ evaluate (expand A.1 j))) hi))
    have hh : nextIndex t A.1 (n+1+k) = some i := by
      unfold nextIndex at *
      rw [List.range_add, List.find?_append, hi]
      rfl
    refine ⟨n+k+1, ?_⟩
    rw [show n+1+k = n+k+1 by omega] at hh
    rw [searchFrom, if_neg (fun h => hlt.ne h.2.symm), hh, Nat.add_comm n k]
    exact searchFrom_mono hk n

end Cut

namespace Blocks

def segment : Cut where
  last := top
  good A h := local_good ((shape_iff A).mpr h)
  covers A h _ ht hl := Blocks.covers ((shape_iff A).mpr h) ht hl

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ Multiples.limit := by
  change readTerm a.1 ≤ evaluate Multiples.peak ↔ _
  rw [Multiples.peak_eval]

theorem run_iff {x : Term} {M : Mat} : segment.run? x = some M ↔
    (∃ A : trio.State, A.1 = M ∧ Shape A) ∧ Val M (readTerm x) := by
  rw [segment.run_iff]
  simp only [shape_iff, Cut.Inside, segment]

theorem includes {A : trio.State} (ha : Interval.Inside A) : segment.Inside A :=
  (shape_iff A).mp (.inr ⟨0, A, ha, rfl⟩)

theorem extends_interval {x : Term} {M : Mat} (h : Interval.run? x = some M) :
    segment.run? x = some M := by
  obtain ⟨hh, hv⟩ := Interval.run_iff.mp h
  refine run_iff.mpr ⟨?_, hv⟩
  rcases hh with rfl | hm
  · exact ⟨highM, rfl, .inr ⟨0, highM, .inl rfl, rfl⟩⟩
  · let A : trio.State := ⟨M, Interval.standard hm⟩
    exact ⟨A, rfl, .inr ⟨0, A, .inr hm, rfl⟩⟩

theorem not_preserves :
    ¬ ∀ a b, segment.terms.Rel b a → segment.matrices.Rel (segment.convert b) (segment.convert a) := by
  intro h
  let a : segment.terms.State := ⟨high, by rw [domain]; decide⟩
  let b : segment.terms.State := ⟨low, segment.closed a.2 Witness.source⟩
  have ha : (segment.convert a).1 = highM :=
    segment.unique (includes (.inl rfl)) (segment.convert a).2 high_val (segment.sound a)
  have hl : Interval.Inside lowM := .inr (Std2.exp 2 (.diag 1))
  have hb : (segment.convert b).1 = lowM :=
    segment.unique (includes hl) (segment.convert b).2 low_val (segment.sound b)
  have hr := rel_iff.mp (h a b (rel_iff.mpr Witness.source))
  rw [hb, ha] at hr
  exact Witness.no_step hr

def goals : TransGoals (fun _ : Unit => segment.terms) (fun _ => segment.matrices)
    (fun _ _ => True) (fun _ => segment.convert) where
  sourceEn := "extended Buchholz up to and including psi_0(Omega_omega + 1)"
  sourceJa := "拡張ブーフホルツの psi_0(W_w + 1) 以下"
  targetEn := "standard BM4 matrices through (000)(111)(100)"
  targetJa := "(000)(111)(100) 以下の標準行列 (BM4)"
  preserves := .refuted fun h => not_preserves (fun a b => h () a b trivial trivial)
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply not_preserves
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => segment.injective h
  surjective := .proved (by
    intro _ M
    obtain ⟨a, e⟩ := segment.onto M
    exact ⟨a, trivial, e⟩)
  cofinal := .proved (by
    intro _ a _ c hr
    obtain ⟨b, hb, hbc⟩ := segment.cofinal a c hr
    exact ⟨b, trivial, hb, hbc⟩)
  rank := .proved fun _ => ⟨segment.terms_wf, segment.matrices_wf, fun a _ => segment.rank a⟩


open Multiples

/-- Equality with the actual googology-lean source and target ranks. -/
theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (Googology.Trans.BMS.bmsAllL_wf 2) (embed (segment.convert a).1) =
      Term.val a.1.1 :=
  (bm4_rank (segment.convert a).1).symm.trans (segment.rank_val a)

#guard segment.run? Term.tw == some lowM.1
#guard segment.run? high.1 == some highM.1
#guard segment.run? (.cons .nil (Term.psi Term.tw .nil) Term.t1) ==
  some (highM.1 ++ [(0,0,0)])
#guard segment.run? (.cons .nil (Term.psi Term.tw .nil) high.1) == some (blocks 2)
#guard segment.run? (.cons .nil (Term.psi Term.tw .nil) Term.tw) ==
  some (highM.1 ++ lowM.1)
#guard segment.run? (.psi .nil (.cons Term.tw .nil Term.t1)) == some peak
#guard segment.run? (.cons .nil (.cons Term.tw .nil Term.t1) Term.t1) == none

#print axioms goals
#print axioms run_iff
#print axioms extends_interval
#print axioms rank_val
#print axioms Cut.agree
#print axioms Cut.search_total
#print axioms Cut.full_cofinal

end Blocks
end Ytosk.Inverse
