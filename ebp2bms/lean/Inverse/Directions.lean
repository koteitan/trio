import Inverse.Markers

/-! # What the two directions of the successful-search test prove separately -/
namespace Ytosk.Inverse.Directions
open T Relation Forest Criterion
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open BMRank (rank)

variable {a b : exbOT.State} {A B : trio.State}

/-- Output coverage uses smaller successful inputs, with no lower
bound on the input. -/
def Output (a : exbOT.State) (A : trio.State) :=
  A.1 ≠ [] → ∀ n : Nat, ∃ (c : exbOT.State) (C : trio.State),
    Hit c C ∧ c.1 < a.1 ∧ ¬ TRIO.seqlex C.1 (expand A.1 n)

/-- Input coverage has no lower bound on the output. -/
def Input (a : exbOT.State) :=
  ∀ b : exbOT.State, b.1 < a.1 → ∃ (c : exbOT.State) (C : trio.State),
    Hit c C ∧ b.1 ≤ c.1 ∧ c.1 < a.1

def Outputs := ∀ (a : exbOT.State) (A : trio.State), Hit a A → Output a A
def Inputs := ∀ (a : exbOT.State) (A : trio.State), Hit a A → Input a

theorem split (h : Hit a A) (g : Test a A) : Output a A ∧ Input a := by
  constructor
  · intro hn n
    have hr : exbOT.Rel (exbOT.step a 0) a := ⟨h.nonzero hn,0,rfl⟩
    obtain ⟨c,C,hc,_,hl,he⟩ := g _ (Term.exbOT_Rel_lt hr).2.2 n
    exact ⟨c,C,hc,hl,he⟩
  intro b hb
  obtain ⟨c,C,hc,h1,h2,_⟩ := g _ hb 0
  exact ⟨c,C,hc,h1,h2⟩

theorem inputs_iff : Inputs ↔ ∀ a, ∃ A, Hit a A := by
  constructor
  · intro H a
    obtain ⟨c,C,hh,hl⟩ := above a
    induction c using WellFounded.induction exbOT_wf.transGen generalizing C with
    | h c ih =>
      obtain ⟨d,D,hd,had,hdc⟩ := H c C hh a hl
      rcases Term.le_iff_lt_or_eq.mp had with h|e
      · exact ih d ((source_reach _ _).mpr ((read_lt _ _).mpr hdc)) D hd h
      rw [show a = d from Subtype.ext e]
      exact ⟨D,hd⟩
  intro H a _ _ b hb
  obtain ⟨B,hB⟩ := H b
  exact ⟨b,B,hB,Term.le_iff_lt_or_eq.mpr (.inr rfl),hb⟩

/-- For every strict predecessor of an output, there is a smaller
successful input returning exactly that predecessor. -/
theorem down (H : Outputs) (h : Hit a A) (hl : rank B < rank A) :
    ∃ b, Hit b B ∧ b.1 < a.1 := by
  induction a using WellFounded.induction exbOT_wf.transGen generalizing A with
  | h a ih =>
    have hn : A.1 ≠ [] := by intro e; rw [BMRank.empty e] at hl; exact not_lt_zero hl
    rw [BMRank.eqn _ hn,Ordinal.lt_iSup_iff] at hl
    obtain ⟨n,hn'⟩ := hl
    obtain ⟨c,C,hc,ha,he⟩ := H a A h hn n
    have hb := (Order.lt_succ_iff.mp hn').trans (lex_le (A := trio.step A n) (B := C) he)
    rcases hb.lt_or_eq with hb|hb
    · obtain ⟨b,hb,hbc⟩ := ih c ((source_reach _ _).mpr ((read_lt _ _).mpr ha)) hc hb
      exact ⟨b,hb,Term.lt_trans hbc ha⟩
    rw [Common.injective hb]
    exact ⟨c,hc,ha⟩

theorem onto (H : Outputs) (B : trio.State) : ∃ b, Hit b B := by
  have hl := Common.below B
  rw [Common.height_eq,Ordinal.lt_iSup_iff] at hl
  obtain ⟨n,hn⟩ := hl
  have hh : Hit (Common.marker n) (Snoc.first (n+1)) := ⟨_,Search.marker n⟩
  rcases (Order.lt_succ_iff.mp hn).lt_or_eq with he|he
  · obtain ⟨b,hb,_⟩ := down H hh he; exact ⟨b,hb⟩
  rw [Common.injective he]; exact ⟨_,hh⟩

theorem descent (H : Outputs) : Desc3 := by
  intro M n hs hn he
  let A : trio.State := ⟨M,hs,hn⟩
  obtain ⟨a,ha⟩ := onto H A
  obtain ⟨b,hb,hl⟩ := down H ha (B := trio.step A n) (BMRank.decrease ⟨he,n,rfl⟩)
  exact ⟨_,_,ha.sound,hb.sound,(read_ot _).mpr a.2.1,(read_lt _ _).mpr hl⟩

/-- A target known to be an evaluation needs no assumption of cofinality. -/
theorem search_from (hd : Desc3) (ha : Val A.1 (readTerm a.1))
    (hb : readTerm a.1 ≤ evaluate B.1) : Search.Succeeds (readTerm a.1) A.1 B.1 := by
  induction B using WellFounded.induction bm4_wf with
  | h B ih =>
    have hv := evaluate_val B.2.1 B.2.2
    rcases eq_or_lt_of_le hb with he|hl
    · have h : B = A := value_unique_matrix hd (he.symm ▸ hv : Val B.1 (readTerm a.1)) ha
      exact ⟨1,by rw [searchFrom,if_pos ⟨B.2.2,he.symm⟩,h]⟩
    have hr := BMRank.lt ((reach_iff hd hv ha).mpr hl)
    have he := Interval.not_empty hl
    rw [BMRank.eqn _ he,Ordinal.lt_iSup_iff] at hr
    obtain ⟨n,hn⟩ := hr
    have hh : readTerm a.1 ≤ evaluate (trio.step B n).1 := by
      have hv' := evaluate_val (trio.step B n).2.1 (trio.step B n).2.2
      rcases (Order.lt_succ_iff.mp hn).lt_or_eq with h|h
      · exact ((reach_iff hd hv' ha).mp (BMRank.rank_lt_iff.mp h)).le
      · rw [← Common.injective h]
        exact (val_unique ha (evaluate_val A.2.1 A.2.2)).le
    refine Search.raise (n := n) (fun e => hl.ne e.2.symm) hh ?_
    exact fun i _ h => ih (trio.step B i) ⟨he,i,rfl⟩ h

theorem hit_iff (hd : Desc3) : Hit a A ↔ Val A.1 (readTerm a.1) := by
  refine ⟨Hit.sound,fun ha => ?_⟩
  obtain ⟨n,t,hv,hl⟩ := below_sro_step a
  rw [val_unique hv (evaluate_val (.exp n .sro) (expand_ne_SRO .sro n))] at hl
  exact Search.raise (fun h => h.1 rfl) hl.le
    (fun i _ h => search_from (B := Snoc.first i) hd ha h)

theorem outputs_iff : Outputs ↔ Desc3 := by
  refine ⟨descent,fun hd a A h hn n => ?_⟩
  let B := trio.step A n
  obtain ⟨b,hb⟩ := lookup_onto hd B
  have hv := lookup_sound hb
  have hl := value_step hd h.sound hv (show trio.Rel B A from ⟨hn,n,rfl⟩)
  exact ⟨b,B,(hit_iff hd).mpr hv,(read_lt _ _).mp hl,seqlex_irrefl _⟩

theorem cof_iff (hd : Desc3) : Inputs ↔ EvalCof := by
  rw [inputs_iff,← search_total_iff hd]
  constructor
  · intro h a
    obtain ⟨A,k,hk⟩ := h a
    exact ⟨A.1,k,hk⟩
  intro h a
  obtain ⟨M,k,hk⟩ := h a
  have hs := search_sound hk
  exact ⟨⟨M,hs.1,fun e => not_val_SRO _ (e ▸ hs.2)⟩,k,hk⟩

theorem independent : Complete ↔ Outputs ∧ Inputs := by
  rw [outputs_iff]
  exact rank_inverse_iff.trans ⟨fun h => ⟨h.1,(cof_iff h.1).mpr h.2⟩,
    fun h => ⟨h.1,(cof_iff h.1).mp h.2⟩⟩


theorem upper (H : Outputs) (h : Hit a A) : rank A ≤ Term.val a.1 := by
  induction a using WellFounded.induction exbOT_wf.transGen generalizing A with
  | h a ih =>
    by_cases he : A.1 = []
    · rw [BMRank.empty he]; exact zero_le
    rw [BMRank.eqn _ he]
    apply Ordinal.iSup_le
    intro n
    have hl := BMRank.decrease (show trio.Rel (trio.step A n) A from ⟨he,n,rfl⟩)
    obtain ⟨b,hb,hlt⟩ := down H h hl
    have hm := ih b ((source_reach _ _).mpr ((read_lt _ _).mpr hlt)) hb
    exact Order.succ_le_iff.mpr (hm.trans_lt (Term.val_lt_val b.2.1 a.2.1 hlt))

theorem height_le (H : Outputs) : Common.height ≤ Common.ceiling := by
  rw [Common.height_eq]
  apply Ordinal.iSup_le
  intro k
  have h : Hit (Common.marker k) (Snoc.first (k+1)) := ⟨_,Search.marker k⟩
  exact Order.succ_le_iff.mpr ((upper H h).trans_lt (Common.term_below _))

def Outside (a : exbOT.State) (A : trio.State) :=
  Powers.ceiling < readTerm a.1 ∧ ∀ k, A ≠ Markers.A k

theorem reduce (h : Hit a A) (hh : ¬ Outside a A) : Output a A ∧ Input a := by
  apply split h
  by_cases ht : Powers.ceiling < readTerm a.1
  · have he : ∃ k, A = Markers.A k := by
      by_contra hn; exact hh ⟨ht,not_exists.mp hn⟩
    obtain ⟨k,rfl⟩ := he
    have hg : Hit (Common.marker k) (Markers.A k) := ⟨_,Search.marker k⟩
    rw [h.inj hg]
    exact Markers.all_pass k
  exact test_below h (le_of_not_gt ht)

theorem output_iff : Desc3 ↔
    ∀ (a : exbOT.State) (A : trio.State), Hit a A → Outside a A → Output a A := by
  refine ⟨fun hd a A h _ => outputs_iff.mpr hd a A h,fun H => descent ?_⟩
  intro a A h
  by_cases hh : Outside a A
  · exact H a A h hh
  exact (reduce h hh).1

theorem input_iff : (∀ a, ∃ A, Hit a A) ↔
    ∀ (a : exbOT.State) (A : trio.State), Hit a A → Outside a A → Input a := by
  refine ⟨fun h a A ha _ => inputs_iff.mpr h a A ha,fun H => inputs_iff.mp ?_⟩
  intro a A h
  by_cases hh : Outside a A
  · exact H a A h hh
  exact (reduce h hh).2

end Ytosk.Inverse.Directions

#print axioms Ytosk.Inverse.Directions.onto
#print axioms Ytosk.Inverse.Directions.hit_iff
#print axioms Ytosk.Inverse.Directions.outputs_iff
#print axioms Ytosk.Inverse.Directions.inputs_iff
#print axioms Ytosk.Inverse.Directions.cof_iff
#print axioms Ytosk.Inverse.Directions.independent
#print axioms Ytosk.Inverse.Directions.height_le
#print axioms Ytosk.Inverse.Directions.output_iff
#print axioms Ytosk.Inverse.Directions.input_iff

