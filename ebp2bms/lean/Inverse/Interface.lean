import Inverse.Stack

/-! # Translation properties shared by every certified interval containing highM

The two failing properties share a witness at highM. The image can be
described using only matrix order, without reference to the evaluator.
-/
namespace Ytosk.Inverse.Cut
open T Relation Witness
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Interval (rel_iff)

variable (U : Cut)

theorem includes (hu : U.Inside highM) {A : trio.State} (ha : Interval.Inside A) : U.Inside A := by
  rcases Interval.reach_total highM A with e | h | h
  · rw [e]; exact hu
  · exact h.to_reflTransGen.trans hu
  · exact absurd (Interval.smaller ha h (evaluate_val A.2.1 A.2.2) high_val)
      (Interval.upper ha).not_gt

theorem nonempty (hu : U.Inside highM) : U.last.1 ≠ [] := by
  intro he
  have hl := U.upper hu
  rw [val_unique (evaluate_val highM.2.1 highM.2.2) high_val, he] at hl
  exact absurd hl (by decide)

theorem not_preserves (hu : U.Inside highM) :
    ¬ ∀ a b, U.terms.Rel b a → U.matrices.Rel (U.convert b) (U.convert a) := by
  intro h
  let a : U.terms.State := ⟨high, by
    have h := U.upper hu
    rw [val_unique (evaluate_val highM.2.1 highM.2.2) high_val] at h
    exact h⟩
  let b : U.terms.State := ⟨low, U.closed a.2 Witness.source⟩
  have ha : (U.convert a).1 = highM :=
    U.unique (U.includes hu (.inl rfl)) (U.convert a).2 high_val (U.sound a)
  have hl : Interval.Inside lowM := .inr (Std2.exp 2 (.diag 1))
  have hb : (U.convert b).1 = lowM :=
    U.unique (U.includes hu hl) (U.convert b).2 low_val (U.sound b)
  have hr := rel_iff.mp (h a b (rel_iff.mpr Witness.source))
  rw [hb, ha] at hr
  exact Witness.no_step hr

def goals (hu : U.Inside highM) (srcEn srcJa dstEn dstJa : String) :
    TransGoals (fun _ : Unit => U.terms) (fun _ => U.matrices)
      (fun _ _ => True) (fun _ => U.convert) where
  sourceEn := srcEn
  sourceJa := srcJa
  targetEn := dstEn
  targetJa := dstJa
  preserves := .refuted fun h => U.not_preserves hu (fun a b => h () a b trivial trivial)
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply U.not_preserves hu
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => U.injective h
  surjective := .proved (by
    intro _ M
    obtain ⟨a, e⟩ := U.onto M
    exact ⟨a, trivial, e⟩)
  cofinal := .proved (by
    intro _ a _ c hr
    obtain ⟨b, hb, hbc⟩ := U.cofinal a c hr
    exact ⟨b, trivial, hb, hbc⟩)
  rank := .proved fun _ => ⟨U.terms_wf, U.matrices_wf, fun a _ => U.rank a⟩

/-- Equality with the actual googology-lean source and target ranks. -/
theorem rank_val_all (a : U.terms.State) :
    Rewrite.rank (Googology.Trans.BMS.bmsAllL_wf 2) (embed (U.convert a).1) =
      Term.val a.1.1 :=
  (bm4_rank (U.convert a).1).symm.trans (U.rank_val a)

/-- Membership in the image only requires a matrix comparison once standardness is known. -/
theorem inside_iff (hu : U.Inside highM) (A : trio.State) : U.Inside A ↔ ¬ TRIO.seqlex U.last.1 A.1 := by
  have hn : U.last.1 ≠ [] := U.nonempty hu
  constructor
  · intro ha hl
    have hr := Interval.reach_lex A U.last hn hl
    exact (U.upper ha).not_gt (U.smaller ha hr
      (evaluate_val A.2.1 A.2.2) (evaluate_val U.last.2.1 U.last.2.2))
  · intro h
    by_cases he : A.1 = []
    · exact (reach_empty U.last A hn he).to_reflTransGen
    rcases TRIO.seqlex_total U.last.1 A.1 with e | hl | hl
    · rw [show A = U.last from Subtype.ext e.symm]; exact .refl
    · exact (h hl).elim
    · exact (Interval.reach_lex U.last A he hl).to_reflTransGen

theorem run_lex (hu : U.Inside highM) {x : Term} {M : Mat} : U.run? x = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex U.last.1 M ∧ Val M (readTerm x) := by
  rw [U.run_iff]
  constructor
  · rintro ⟨⟨A, rfl, ha⟩, hv⟩
    exact ⟨A.2.1, A.2.2, (U.inside_iff hu A).mp ha, hv⟩
  · rintro ⟨hs, hn, hl, hv⟩
    exact ⟨⟨⟨M, hs, hn⟩, rfl, (U.inside_iff hu _).mpr hl⟩, hv⟩

section
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

def toAll (a : U.terms.State) := embed (U.convert a).1

theorem raw_image (hu : U.Inside highM) (M : Mat) : (∃ a, U.toAll a = asBms M) ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex U.last.1 M := by
  constructor
  · rintro ⟨a, ha⟩
    have he : (U.convert a).1.1 = M := toL_injective (congrArg Subtype.val ha)
    rw [← he]
    exact ⟨(U.convert a).1.2.1, (U.convert a).1.2.2,
      (U.inside_iff hu _).mp (U.convert a).2⟩
  · rintro ⟨hs, hn, hl⟩
    let A : trio.State := ⟨M, hs, hn⟩
    obtain ⟨a, ha⟩ := U.onto ⟨A, (U.inside_iff hu A).mpr hl⟩
    exact ⟨a, congrArg (fun B : U.matrices.State => embed B.1) ha⟩

theorem rank_of_run {x : Term} {M : Mat} (h : U.run? x = some M) :
    Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val x := by
  unfold run? at h
  split at h
  · rename_i hx
    cases h
    exact U.rank_val_all ⟨⟨x,hx.1,hx.2.1⟩,hx.2.2⟩
  · contradiction

/-- Any two standard matrices below SRO have different ranks unless they
are equal. This uses only reachability and the BMS termination proof. -/
theorem rank_injective :
    Function.Injective (fun A : trio.State => Rewrite.rank (bmsAllL_wf 2) (embed A)) := by
  intro A B he
  change Rewrite.rank (bmsAllL_wf 2) (embed A) = Rewrite.rank (bmsAllL_wf 2) (embed B) at he
  unfold embed at he
  rw [← bm4_rank A, ← bm4_rank B, Rewrite.rank_def, Rewrite.rank_def] at he
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  rcases Interval.reach_total A B with e | h | h
  · exact e.symm
  · exact absurd he.symm (Googology.rank_lt_of_transGen h).ne
  · exact absurd he (Googology.rank_lt_of_transGen h).ne

/-- It suffices to know that *one* side is in the certified interval.
The other side may be any countable OT or any standard matrix below SRO. -/
theorem run_iff_rank (a : exbOT.State) (A : trio.State) (h : U.Below a ∨ U.Inside A) :
    U.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 := by
  refine ⟨fun hr => U.rank_of_run hr, ?_⟩
  intro he
  rcases h with ha | hA
  · let b : U.terms.State := ⟨a, ha⟩
    have eq : A = (U.convert b).1 := rank_injective (he.trans (U.rank_val_all b).symm)
    rw [eq]
    exact U.run_spec b
  · obtain ⟨b, hb⟩ := U.onto ⟨A, hA⟩
    have hr := U.rank_val_all b
    rw [hb] at hr
    have eq : a.1 = b.1.1 := Term.val_inj_of_OT a.2.1 b.1.2.1 (he.symm.trans hr)
    rw [eq, U.run_spec, hb]

def goalsAll (hu : U.Inside highM) (srcEn srcJa : String) :
    TransGoals (fun _ : Unit => U.terms) (fun _ => bmsAllL 2)
      (fun _ _ => True) (fun _ => U.toAll) where
  sourceEn := srcEn
  sourceJa := srcJa
  targetEn := "all three-row matrices"
  targetJa := "全ての3行行列"
  preserves := .refuted fun h => U.not_preserves hu fun a b hr =>
    rel_iff.mpr (reflect_step (h () a b trivial trivial hr))
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply U.not_preserves hu
    rintro a _ ⟨hne, k, rfl⟩
    apply rel_iff.mpr
    exact reflect_step ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ e => U.injective (Subtype.ext (embed_injective e))
  surjective := .refuted (by
    intro h
    obtain ⟨a, _, he⟩ := h () (asBms SRO)
    exact embed_ne_sro (U.convert a).1 he)
  cofinal := .proved (by
    rintro _ a _ _ ⟨hne, n, rfl⟩
    let C := trio.step (U.convert a).1 (n+1)
    have he : embed C = (bmsAllL 2).step (U.toAll a) n := expand_bridge (U.convert a).1.2.1 n
    have hs : trio.Rel C (U.convert a).1 := reflect_step ⟨hne, n, he⟩
    obtain ⟨b, hb, hr⟩ := U.full_cofinal a C hs
    rw [← he]
    exact ⟨b, trivial, rel_iff.mpr hb, embed_reach hr⟩)
  rank := .proved fun _ => ⟨U.terms_wf, bmsAllL_wf 2, fun a _ =>
    (bm4_rank (U.convert a).1).symm.trans
      ((Interval.restrict_rank bm4_wf (U.convert a)).symm.trans (U.rank a))⟩

end

/-- The unresolved bounds now start strictly above the endpoint in matrix order. -/
def Above : Prop :=
  ∀ A : trio.State, TRIO.seqlex U.last.1 A.1 → col A.1 (A.1.length-1) ≠ (0,0,0) →
    Remaining.At A.1

theorem above_iff (hu : U.Inside highM) : U.Above ↔ Remaining.Bounds := by
  constructor
  · intro h A hp
    by_cases hl : TRIO.seqlex U.last.1 A.1
    · exact h _ hl hp.2.2.1
    exact Stack.bounds U ((U.inside_iff hu A).mpr hl) (List.length_pos_iff.mp (by have := hp.1; omega))
  · intro h A hl hz
    have ho : ¬ Interval.Inside A := fun hi => (U.inside_iff hu A).mp (U.includes hu hi) hl
    exact Remaining.outside_bounds h A ho hz

theorem rank_inverse_iff_above (hu : U.Inside highM) :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ U.Above :=
  Remaining.full_inverse_iff.trans (U.above_iff hu).symm

end Ytosk.Inverse.Cut
