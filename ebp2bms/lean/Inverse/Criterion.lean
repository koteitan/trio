import Inverse.Search

/-! # A test on successful searches only

The test mentions neither ranks nor inaccessible matrices. Every
comparison on a proposed witness is a finite computation.
-/
namespace Ytosk.Inverse.Criterion
open T Relation Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)

variable {a b c : exbOT.State} {A B : trio.State}

/-- A search result carries no unproved assumptions on the evaluator. -/
def Hit (a : exbOT.State) (A : trio.State) := ∃ k, search a k = some A.1

theorem Hit.sound (h : Hit a A) : Val A.1 (readTerm a.1) :=
  (search_sound h.choose_spec).2

theorem Hit.unique (h : Hit a A) (g : Hit a B) : A = B :=
  Subtype.ext (Search.stable h.choose_spec g.choose_spec)

theorem Hit.inj (h : Hit a A) (g : Hit b A) : a = b :=
  represents_injective ⟨A.2.1,h.sound⟩ ⟨A.2.1,g.sound⟩

theorem Hit.nonzero (h : Hit a A) (hn : A.1 ≠ []) : a.1 ≠ .nil := by
  intro he
  have hz : a = Witness.num 0 := Subtype.ext he
  subst a
  have hg : Hit (Witness.num 0) (Witness.zeros 0) := by
    exact ⟨3,by decide⟩
  rw [h.unique hg] at hn
  exact hn rfl

theorem lex_le (h : ¬ TRIO.seqlex B.1 A.1) : BMRank.rank A ≤ BMRank.rank B := by
  by_cases he : A.1 = []
  · rw [BMRank.empty he]; exact zero_le
  rcases TRIO.seqlex_total A.1 B.1 with e|hl|hl
  · rw [show A = B from Subtype.ext e]
  · exact (BMRank.lt (Interval.reach_lex _ _ he hl)).le
  · contradiction

theorem not_lex (h : BMRank.rank A ≤ BMRank.rank B) : ¬ TRIO.seqlex B.1 A.1 := by
  intro hl
  by_cases he : B.1 = []
  · rw [BMRank.empty he] at h
    have hn : A.1 ≠ [] := by rw [he] at hl; exact hl
    exact h.not_gt (BMRank.pos hn)
  exact h.not_gt (BMRank.lt (Interval.reach_lex _ _ he hl))

/-- A successful search has enough smaller successful searches on both
sides. There is no requirement that the witness be an immediate step. -/
def Test (a : exbOT.State) (A : trio.State) : Prop :=
  ∀ b : exbOT.State, b.1 < a.1 → ∀ n : Nat,
    ∃ (c : exbOT.State) (C : trio.State), Hit c C ∧
      b.1 ≤ c.1 ∧ c.1 < a.1 ∧ ¬ TRIO.seqlex C.1 (expand A.1 n)

theorem of_exact (he : BMRank.rank A = Term.val a.1)
    (ih : ∀ b : exbOT.State, b.1 < a.1 → Search.Exact b) : Test a A := by
  intro b hb n
  have hn : A.1 ≠ [] := by
    intro h
    rw [BMRank.empty h] at he
    exact (not_lt_zero (he.symm ▸ Term.val_lt_val b.2.1 a.2.1 hb))
  have hl := BMRank.decrease (show trio.Rel (trio.step A n) A from ⟨hn,n,rfl⟩)
  rw [he] at hl
  obtain ⟨z,hz,he'⟩ := (Common.matched_term (trio.step A n)).mpr
    (hl.trans (Common.term_below a))
  obtain ⟨c,hc,hcb,hcz⟩ : ∃ c : exbOT.State, c.1 < a.1 ∧ b.1 ≤ c.1 ∧
      Term.val z.1 ≤ Term.val c.1 := by
    rcases lt_or_ge (Term.val b.1) (Term.val z.1) with h|h
    · rw [hz] at hl
      exact ⟨z,Term.lt_of_val_lt_OT z.2.1 a.2.1 hl,
        Term.le_iff_lt_or_eq.mpr (.inl (Term.lt_of_val_lt_OT b.2.1 z.2.1 h)),le_rfl⟩
    exact ⟨b,hb,Term.le_iff_lt_or_eq.mpr (.inr rfl),h⟩
  obtain ⟨k,M,hk,hr⟩ := ih c hc
  have hs := search_sound hk
  have hs' : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
  let C : trio.State := ⟨M,hs.1,hs'⟩
  have hC : BMRank.rank C = Term.val c.1 := (bm4_rank C).trans hr
  refine ⟨c,C,⟨k,hk⟩,hcb,hc,not_lex (A := trio.step A n) (B := C) ?_⟩
  rw [hz,hC]; exact hcz

theorem test_below (h : Hit a A) (ha : readTerm a.1 ≤ Powers.ceiling) : Test a A := by
  refine of_exact ((bm4_rank A).trans (Search.rank ha h.choose_spec)) ?_
  intro b hb
  exact Search.exact_below (((read_lt _ _).mpr hb).le.trans ha)


/-- Every term is below a successful search, unconditionally. -/
theorem above (a : exbOT.State) :
    ∃ (c : exbOT.State) (C : trio.State), Hit c C ∧ a.1 < c.1 := by
  obtain ⟨n,hn⟩ := Common.above_term a
  exact ⟨Common.marker n,Snoc.first (n+1),⟨_,Search.marker n⟩,
    Term.lt_of_val_lt_OT a.2.1 (Common.marker n).2.1 hn⟩

def Pass : Prop := ∀ (a : exbOT.State) (A : trio.State), Hit a A → Test a A

theorem total (H : Pass) (a : exbOT.State) : ∃ A, Hit a A := by
  obtain ⟨c,C,hh,hl⟩ := above a
  induction c using WellFounded.induction exbOT_wf.transGen generalizing C with
  | h c ih =>
    obtain ⟨d,D,hd,had,hdc,_⟩ := H c C hh a hl 0
    rcases Term.le_iff_lt_or_eq.mp had with h|e
    · exact ih d ((source_reach _ _).mpr ((read_lt _ _).mpr hdc)) D hd h
    rw [show a = d from Subtype.ext e]
    exact ⟨D,hd⟩

theorem upper (H : Pass) (h : Hit a A) : BMRank.rank A ≤ Term.val a.1 := by
  induction a using WellFounded.induction exbOT_wf.transGen generalizing A with
  | h a ih =>
    by_cases he : A.1 = []
    · rw [BMRank.empty he]; exact zero_le
    rw [BMRank.eqn _ he]
    apply Ordinal.iSup_le
    intro n
    have h0 : exbOT.Rel (exbOT.step a 0) a := ⟨h.nonzero he,0,rfl⟩
    obtain ⟨c,C,hc,_,hl,he'⟩ := H _ _ h _ (Term.exbOT_Rel_lt h0).2.2 n
    have hi := ih c ((source_reach _ _).mpr ((read_lt _ _).mpr hl)) hc
    have hb := lex_le (A := trio.step A n) (B := C) he'
    exact Order.succ_le_iff.mpr ((hb.trans hi).trans_lt (Term.val_lt_val c.2.1 a.2.1 hl))

/-- An injective search cannot move the first incorrect term downward:
all lower ranks are already occupied. -/
theorem lower (h : Hit a A) (ih : ∀ b : exbOT.State, b.1 < a.1 → Search.Exact b) :
    Term.val a.1 ≤ BMRank.rank A := by
  by_contra! hl
  obtain ⟨b,hb,_⟩ := (Common.matched_term A).mpr (hl.trans (Common.term_below a))
  rw [hb] at hl
  obtain ⟨k,M,hk,hr⟩ := ih b (Term.lt_of_val_lt_OT b.2.1 a.2.1 hl)
  have hs := search_sound hk
  have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
  let B : trio.State := ⟨M,hs.1,hn⟩
  have he : BMRank.rank B = Term.val b.1 := (bm4_rank B).trans hr
  have hB : Hit b B := ⟨k,hk⟩
  rw [Common.injective (he.trans hb.symm)] at hB
  rw [h.inj hB] at hl
  exact (lt_irrefl _ hl).elim

theorem by_upper : Complete ↔ ∀ a : exbOT.State, Powers.ceiling < readTerm a.1 →
    ∃ A : trio.State, Hit a A ∧ BMRank.rank A ≤ Term.val a.1 := by
  constructor
  · intro h a ha
    obtain ⟨k,M,hk,hr⟩ := Search.exact_iff.mp h a ha
    have hs := search_sound hk
    have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
    let A : trio.State := ⟨M,hs.1,hn⟩
    exact ⟨A,⟨k,hk⟩,((bm4_rank A).trans hr).le⟩
  intro h
  suffices main : ∀ a, Search.Exact a from Search.exact_iff.mpr (fun a _ => main a)
  intro a
  induction a using WellFounded.induction exbOT_wf.transGen with
  | h a ih =>
    rcases lt_or_ge Powers.ceiling (readTerm a.1) with ha|ha
    · obtain ⟨A,hA,hr⟩ := h a ha
      have hl := lower hA (fun b hb => ih _ ((source_reach _ _).mpr ((read_lt _ _).mpr hb)))
      exact ⟨_,_,hA.choose_spec,(bm4_rank A).symm.trans (le_antisymm hr hl)⟩
    exact Search.exact_below ha

theorem pass_iff : Pass ↔ Complete := by
  constructor
  · intro H
    apply by_upper.mpr
    intro a _
    obtain ⟨A,hA⟩ := total H a
    exact ⟨A,hA,upper H hA⟩
  intro h a A ha
  apply of_exact ((Common.pair_of_complete h a A).mpr ha.sound)
  intro b _
  rcases lt_or_ge Powers.ceiling (readTerm b.1) with hb|hb
  · exact Search.exact_iff.mp h _ hb
  exact Search.exact_below hb


/-- A finite check on one proposed copy index and search budget. -/
def check (a : exbOT.State) (M : Mat) (j n i k : Nat) : Bool :=
  decide ((exbOT.step a j).1 ≤ (exbOT.step a i).1) &&
    match search (exbOT.step a i) k with
    | none => false
    | some C => !Search.lex C (expand M n)

theorem check_iff {j n i k : Nat} : check a A.1 j n i k = true ↔
    (exbOT.step a j).1 ≤ (exbOT.step a i).1 ∧
    ∃ C : trio.State, search (exbOT.step a i) k = some C.1 ∧
      ¬ TRIO.seqlex C.1 (expand A.1 n) := by
  unfold check
  rw [Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases h : search (exbOT.step a i) k with
  | none => simp
  | some M =>
    have hs := search_sound h
    have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
    simp only [Bool.not_eq_true',← Search.lex_iff,Bool.not_eq_true,Option.some.injEq]
    constructor
    · exact fun he => ⟨⟨M,hs.1,hn⟩,rfl,he⟩
    · rintro ⟨C,e,hc⟩
      rwa [e]

theorem test_of_check (hc : ∀ j n, ∃ i k, check a A.1 j n i k = true) :
    Test a A := by
  intro b hb n
  have hn : a.1 ≠ .nil := by
    intro he
    have hh := (read_lt _ _).mpr hb
    rw [he,readTerm] at hh
    exact not_lt_z _ hh
  obtain ⟨j,hj⟩ := Term.exbOT_exists_le_step a hn b.2.1 hb
  obtain ⟨i,k,hk⟩ := hc j n
  obtain ⟨hi,C,hC,he⟩ := check_iff.mp hk
  exact ⟨exbOT.step a i,C,⟨k,hC⟩,Term.le_trans hj hi,
    (Term.exbOT_Rel_lt (show exbOT.Rel (exbOT.step a i) a from ⟨hn,i,rfl⟩)).2.2,he⟩

theorem check_of_complete (g : Complete) (h : Hit a A) (hn : a.1 ≠ .nil) (j n : Nat) :
    ∃ i k, check a A.1 j n i k = true := by
  have hi := (Term.exbOT_Rel_lt (show exbOT.Rel (exbOT.step a j) a from ⟨hn,j,rfl⟩)).2.2
  obtain ⟨b,B,hb,hl,ht,hm⟩ := pass_iff.mpr g _ _ h _ hi n
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step a hn b.2.1 ht
  obtain ⟨C,⟨k,hk⟩⟩ := total (pass_iff.mpr g) (exbOT.step a i)
  have hh : Hit (exbOT.step a i) C := ⟨k,hk⟩
  refine ⟨i,k,check_iff.mpr ⟨Term.le_trans hl hi,C,hk,not_lex (A := trio.step A n)
    (B := C) (le_trans (lex_le (A := trio.step A n) (B := B) hm) ?_)⟩⟩
  rw [(Common.pair_of_complete g _ _).mpr hb.sound,
    (Common.pair_of_complete g _ _).mpr hh.sound]
  exact Term.val_le_val_OT b.2.1 (exbOT.step a i).2.1 hi

theorem check_below (ha : readTerm a.1 ≤ Powers.ceiling) (h : Hit a A) (hn : a.1 ≠ .nil)
    (j n : Nat) : ∃ i k, check a A.1 j n i k = true := by
  have hi := (Term.exbOT_Rel_lt (show exbOT.Rel (exbOT.step a j) a from ⟨hn,j,rfl⟩)).2.2
  obtain ⟨b,B,hb,hl,ht,hm⟩ := test_below h ha _ hi n
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step a hn b.2.1 ht
  have hh := (Term.exbOT_Rel_lt (show exbOT.Rel (exbOT.step a i) a from ⟨hn,i,rfl⟩)).2.2
  have h1 := ((read_lt _ _).mpr ht).le.trans ha
  have h2 := ((read_lt _ _).mpr hh).le.trans ha
  obtain ⟨k,hk⟩ := Search.agrees h2
  let C := Common.convert (exbOT.step a i)
  refine ⟨i,k,check_iff.mpr ⟨Term.le_trans hl hi,C,hk k le_rfl,not_lex (A := trio.step A n)
    (B := C) (le_trans (lex_le (A := trio.step A n) (B := B) hm) ?_)⟩⟩
  have he : BMRank.rank B = Term.val b.1 := (bm4_rank B).trans (Search.rank h1 hb.choose_spec)
  rw [he,Common.rank_convert (Common.agrees_below _ h2).1]
  exact Term.val_le_val_OT b.2.1 (exbOT.step a i).2.1 hi


/-- One bound for both the trial index and the search fuel. -/
def probe (a : exbOT.State) (M : Mat) (j n l : Nat) : Bool :=
  (List.range l).any (fun i => check a M j n i l)

theorem eventually {j n i k : Nat} (h : check a A.1 j n i k = true) {l : Nat}
    (hi : i < l) (hk : k ≤ l) : probe a A.1 j n l = true := by
  obtain ⟨ht,C,hc,hm⟩ := check_iff.mp h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,
    check_iff.mpr ⟨ht,C,searchFrom_mono hc d,hm⟩⟩

theorem probe_below (ha : readTerm a.1 ≤ Powers.ceiling) (h : Hit a A) (hn : a.1 ≠ .nil)
    (j n : Nat) : ∃ k, ∀ l ≥ k, probe a A.1 j n l = true := by
  obtain ⟨i,k,hk⟩ := check_below ha h hn j n
  exact ⟨i+k+1,fun _ hl => eventually hk (by omega) (by omega)⟩

/-- Only finite successful searches above the current interval have to
be checked. In particular the converse does not assume search totality. -/
theorem probe_iff : Complete ↔
    ∀ (a : exbOT.State) (k : Nat) (M : Mat), Powers.ceiling < readTerm a.1 →
      search a k = some M → ∀ j n, ∃ l, probe a M j n l = true := by
  constructor
  · intro g a k M ha hm j n
    have hs := search_sound hm
    have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
    let A : trio.State := ⟨M,hs.1,hn⟩
    have he : a.1 ≠ .nil := by
      intro e; rw [e,readTerm] at ha; exact not_lt_z _ ha
    obtain ⟨i,l,hl⟩ := check_of_complete (A := A) g ⟨k,hm⟩ he j n
    exact ⟨i+l+1,eventually hl (by omega) (by omega)⟩
  intro g
  apply pass_iff.mp
  intro a A h
  rcases lt_or_ge Powers.ceiling (readTerm a.1) with ha|ha
  · apply test_of_check
    intro j n
    obtain ⟨l,hl⟩ := g a _ _ ha h.choose_spec j n
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hl
    exact ⟨i,l,hi⟩
  exact test_below h ha

end Ytosk.Inverse.Criterion

#print axioms Ytosk.Inverse.Criterion.total
#print axioms Ytosk.Inverse.Criterion.upper
#print axioms Ytosk.Inverse.Criterion.lower
#print axioms Ytosk.Inverse.Criterion.by_upper
#print axioms Ytosk.Inverse.Criterion.pass_iff
#print axioms Ytosk.Inverse.Criterion.probe_below
#print axioms Ytosk.Inverse.Criterion.probe_iff

