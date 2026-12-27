import Inverse.Powers

/-! # The actual rank of SRO, and the two initial segments of ordinals -/
namespace Ytosk.Inverse.Common
open T Relation Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
open BMRank (rank)
noncomputable section

def height : Ordinal.{0} := Rewrite.rank (bmsAllL_wf 2) (asBms SRO)
def ceiling : Ordinal.{0} := Ord.psi Lam 0

theorem height_eq : height = ⨆ n : Nat, Order.succ (rank (Snoc.first (n+1))) := by
  letI : IsWellFounded (bmsAllL 2).State (bmsAllL 2).Rel := ⟨bmsAllL_wf 2⟩
  rw [height,Rewrite.rank_def,Rewrite.rank_eq_iSup_nat (by intro h; cases h)]
  congr 1
  funext n
  rw [BMRank.rank,bm4_rank]
  change _ = Order.succ (Rewrite.rank _ (asBms (expand SRO (n+1))))
  rw [expand_bridge .sro,Rewrite.rank_def]

theorem below (A : trio.State) : rank A < height := by
  obtain ⟨n,hn⟩ := Snoc.under A.2.1 A.2.2
  have hr := Snoc.strict_prefix (A := Snoc.first n) (B := Snoc.first (n+1))
    (Forest.base n).1 (expansion_prefix SRO (Nat.le_succ n)) (by
      change (expand SRO n).length < (expand SRO (n+1)).length
      rw [expand_SRO_length,expand_SRO_length]; omega)
  rw [height_eq,Ordinal.lt_iSup_iff]
  exact ⟨n,Order.lt_succ_iff.mpr (BMRank.lt (Snoc.trans hn hr)).le⟩

theorem realizes (A : trio.State) {α : Ordinal.{0}} (h : α ≤ rank A) :
    ∃ B : trio.State, rank B = α ∧ ReflTransGen trio.Rel B A := by
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    rcases h.lt_or_eq with h|h
    · by_cases he : A.1 = []
      · rw [BMRank.empty he] at h; exact (not_lt_zero h).elim
      rw [BMRank.eqn _ he,Ordinal.lt_iSup_iff] at h
      obtain ⟨n,hn⟩ := h
      have hr : trio.Rel (trio.step A n) A := ⟨he,n,rfl⟩
      obtain ⟨B,hb,hb'⟩ := ih _ hr (Order.lt_succ_iff.mp hn)
      exact ⟨B,hb,hb'.tail hr⟩
    · exact ⟨A,h.symm,.refl⟩

theorem range_iff (α : Ordinal.{0}) : (∃ A : trio.State, rank A = α) ↔ α < height := by
  constructor
  · rintro ⟨A,rfl⟩; exact below A
  rw [height_eq,Ordinal.lt_iSup_iff]
  rintro ⟨n,hn⟩
  obtain ⟨B,hb,_⟩ := realizes _ (Order.lt_succ_iff.mp hn)
  exact ⟨B,hb⟩

theorem injective : Function.Injective rank := by
  intro A B he
  rcases Interval.reach_total A B with e|h|h
  · exact e.symm
  · exact ((BMRank.lt h).ne he.symm).elim
  · exact ((BMRank.lt h).ne he).elim

def matrices : trio.State ≃ Set.Iio height :=
  Equiv.ofBijective (fun A => ⟨rank A,below A⟩)
    ⟨fun _ _ h => injective (congrArg Subtype.val h),fun x => by
      obtain ⟨A,h⟩ := (range_iff x.1).mpr x.2
      exact ⟨A,Subtype.ext h⟩⟩

def terms : exbOT.State ≃ Set.Iio ceiling := Term.countableEquiv

theorem term_below (a : exbOT.State) : Term.val a.1 < ceiling := (terms a).2

theorem term_inj {a b : exbOT.State} (h : Term.val a.1 = Term.val b.1) : a = b :=
  terms.injective (Subtype.ext h)

theorem matched_matrix (a : exbOT.State) :
    (∃! A : trio.State, rank A = Term.val a.1) ↔ Term.val a.1 < height := by
  rw [← range_iff]
  exact ⟨ExistsUnique.exists, fun ⟨A,h⟩ => ⟨A,h,fun _ he => injective (he.trans h.symm)⟩⟩

theorem matched_term (A : trio.State) :
    (∃! a : exbOT.State, rank A = Term.val a.1) ↔ rank A < ceiling := by
  constructor
  · rintro ⟨a,h,_⟩; rw [h]; exact term_below a
  intro h
  obtain ⟨a,ha⟩ := terms.surjective ⟨rank A,h⟩
  have he : rank A = Term.val a.1 := (congrArg Subtype.val ha).symm
  exact ⟨a,he,fun b hb => term_inj (hb.symm.trans he)⟩


/-- The term whose ytosk value is known at the direct SRO expansion. -/
def marker (n : Nat) : exbOT.State :=
  ⟨writeTerm (psi z (tw one (n+2)) z), (read_ot _).mp (by
    rw [read_write]; exact isOT_psi_tw (.inl rfl) _ rfl _),
    (read_lt _ _).mp (by rw [read_write]; exact val_lt_Om1 (sro_step_val n))⟩

theorem marker_val (n : Nat) :
    Val (Snoc.first (n+1)).1 (readTerm (marker n).1) := by
  unfold marker
  rw [read_write]
  exact sro_step_val n

theorem above_term (a : exbOT.State) : ∃ n, Term.val a.1 < Term.val (marker n).1 := by
  have ht : readTerm a.1 < Om one := (read_lt _ _).mpr a.2.2
  suffices ∃ n, readTerm a.1 < readTerm (marker n).1 by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,Term.val_lt_val a.2.1 (marker n).2.1 ((read_lt _ _).mp hn)⟩
  cases he : readTerm a.1 with
  | z => exact ⟨0,by unfold marker; rw [read_write]; exact z_lt_psi _ _ _⟩
  | psi u v w =>
    rw [he] at ht
    have hu := lt_one_iff.mp ((lt_om_iff.mp ht).resolve_left (by simp))
    obtain ⟨n,hn⟩ := below_tower v
    refine ⟨n,?_⟩
    unfold marker
    rw [read_write]
    exact T.psi_lt_psi.mpr (.inr (.inl ⟨hu,hn⟩))

theorem ceiling_eq : ceiling = ⨆ n : Nat, Order.succ (Term.val (marker n).1) := by
  refine le_antisymm (le_of_forall_lt fun α h => ?_)
    (Ordinal.iSup_le (fun n => Order.succ_le_iff.mpr (term_below _)))
  obtain ⟨a,ha⟩ := terms.surjective ⟨α,h⟩
  obtain ⟨n,hn⟩ := above_term a
  rw [← show Term.val a.1 = α from congrArg Subtype.val ha,Ordinal.lt_iSup_iff]
  exact ⟨n,Order.lt_succ_iff.mpr hn.le⟩

/-- Ytosk evaluation agrees with every pair of equal ranks. No
surjectivity, totality or comparison between the heights is assumed. -/
def Agreement : Prop :=
  ∀ (a : exbOT.State) (A : trio.State), rank A = Term.val a.1 → Val A.1 (readTerm a.1)

theorem lower (h : Agreement) : ceiling ≤ height := by
  by_contra! he
  rw [ceiling_eq,Ordinal.lt_iSup_iff] at he
  obtain ⟨n,hn⟩ := he
  obtain ⟨a,ha,_⟩ := (matched_term (Snoc.first (n+1))).mpr
    ((below _).trans (by rw [ceiling_eq,Ordinal.lt_iSup_iff]; exact ⟨n,hn⟩))
  have e := represents_injective (a := a) (b := marker n)
    ⟨(Snoc.first (n+1)).2.1,h a _ ha⟩ ⟨(Snoc.first (n+1)).2.1,marker_val n⟩
  subst a
  exact (below _).not_ge (ha.symm ▸ Order.lt_succ_iff.mp hn)

theorem correct (h : Agreement) {A : trio.State} (ha : rank A < ceiling) :
    BMRank.Correct A := by
  obtain ⟨a,he,_⟩ := (matched_term A).mpr ha
  have hv := val_unique (evaluate_val A.2.1 A.2.2) (h a A he)
  unfold BMRank.Correct
  rw [hv,BMRank.value,write_read]
  exact ⟨(read_ot _).mpr a.2.1,he⟩

theorem pair_of_complete (h : Complete) (a : exbOT.State) (A : trio.State) :
    rank A = Term.val a.1 ↔ Val A.1 (readTerm a.1) := by
  obtain ⟨f,hf,_,hr⟩ := h
  have he : rank (f a) = Term.val a.1 := by
    rw [BMRank.rank,hr,Rewrite.rank_def,Term.rank_exbOT_eq_val]
  rw [← he,← hf a A]
  exact ⟨fun h => (injective h).symm,fun h => congrArg rank h.symm⟩

theorem equal_height (h : Complete) : height = ceiling := by
  rw [height_eq,ceiling_eq]
  exact congrArg iSup (funext (fun n => congrArg Order.succ
    ((pair_of_complete h _ _).mpr (marker_val n))))

theorem complete_iff : Complete ↔ Agreement ∧ height ≤ ceiling := by
  refine ⟨fun h => ⟨fun a A => (pair_of_complete h a A).mp,(equal_height h).le⟩,?_⟩
  rintro ⟨h,e⟩
  exact BMRank.complete_iff.mpr (fun A => correct h ((below A).trans_le e))

theorem graph_iff : Complete ↔ ∀ (a : exbOT.State) (A : trio.State),
    Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 ↔ Val A.1 (readTerm a.1) := by
  simp only [embed,← bm4_rank]
  refine ⟨pair_of_complete,fun h => complete_iff.mpr ⟨fun a A => (h a A).mp,?_⟩⟩
  rw [height_eq,ceiling_eq]
  exact le_of_eq (congrArg iSup (funext (fun n => congrArg Order.succ
    ((h _ _).mpr (marker_val n)))))


/-- Only this domain is used below. Its maximality follows from range_iff. -/
def Domain (a : exbOT.State) := Term.val a.1 < height

def atRank (a : exbOT.State) (h : Domain a) : trio.State :=
  matrices.symm ⟨Term.val a.1,h⟩

theorem atRank_eq (a : exbOT.State) (h : Domain a) : rank (atRank a h) = Term.val a.1 :=
  congrArg Subtype.val (matrices.apply_symm_apply ⟨_,h⟩)

open scoped Classical in
def convert (a : exbOT.State) : trio.State :=
  if h : Domain a then atRank a h else Witness.zeros 0

theorem rank_convert {a : exbOT.State} (ha : Domain a) : rank (convert a) = Term.val a.1 := by
  rw [convert,dif_pos ha]; exact atRank_eq a ha

theorem agrees_with_cut {a : exbOT.State} {A : trio.State} (U : Cut)
    (h : U.run? a.1 = some A.1) : Domain a ∧ convert a = A := by
  have he : rank A = Term.val a.1 := (bm4_rank A).trans (U.rank_of_run h)
  have ha : Domain a := by unfold Domain; rw [← he]; exact below A
  exact ⟨ha,injective ((rank_convert ha).trans he.symm)⟩

theorem domain_all_iff : (∀ a, Domain a) ↔ ceiling ≤ height := by
  constructor
  · intro h
    rw [ceiling_eq]
    exact Ordinal.iSup_le (fun n => Order.succ_le_iff.mpr (h _))
  exact fun h a => (term_below a).trans_le h

theorem agreement_iff : Agreement ↔
    (∀ a, Domain a) ∧ ∀ a, Val (convert a).1 (readTerm a.1) := by
  constructor
  · intro h
    have hd := domain_all_iff.mpr (lower h)
    exact ⟨hd,fun a => h a _ (rank_convert (hd a))⟩
  rintro ⟨hd,hv⟩ a A he
  rw [injective (he.trans (rank_convert (hd a)).symm)]
  exact hv a

theorem image (A : trio.State) :
    (∃ a, Domain a ∧ convert a = A) ↔ rank A < ceiling := by
  constructor
  · rintro ⟨a,h,rfl⟩; rw [rank_convert h]; exact term_below a
  intro h
  obtain ⟨a,he,_⟩ := (matched_term A).mpr h
  have ha : Domain a := by unfold Domain; rw [← he]; exact below A
  exact ⟨a,ha,injective ((rank_convert ha).trans he.symm)⟩

theorem onto_iff :
    (∀ A : trio.State, ∃ a, Domain a ∧ convert a = A) ↔ height ≤ ceiling := by
  simp only [image]
  constructor
  · intro h
    rw [height_eq]
    exact Ordinal.iSup_le (fun n => Order.succ_le_iff.mpr (h _))
  exact fun h A => (below A).trans_le h

theorem convert_iff : Complete ↔ (∀ a, Domain a) ∧ IsInverse convert := by
  constructor
  · intro h
    have hd := domain_all_iff.mpr (equal_height h).symm.le
    refine ⟨hd,fun a A => ?_⟩
    rw [← pair_of_complete h,← rank_convert (hd a)]
    exact ⟨fun he => congrArg rank he.symm,fun he => (injective he).symm⟩
  rintro ⟨hd,h⟩
  apply graph_iff.mpr
  intro a A
  rw [← h,← rank_convert (hd a)]
  change Rewrite.rank _ (asBms A.1) = _ ↔ _
  rw [← bm4_rank]
  exact ⟨fun he => (injective he).symm,fun he => congrArg rank he.symm⟩

theorem convert_inj {a b : exbOT.State} (ha : Domain a) (hb : Domain b)
    (he : convert a = convert b) : a = b :=
  term_inj ((rank_convert ha).symm.trans ((congrArg rank he).trans (rank_convert hb)))

theorem reach {a b : exbOT.State} (ha : Domain a) (hb : Domain b) :
    TransGen trio.Rel (convert b) (convert a) ↔ TransGen exbOT.Rel b a := by
  rw [← BMRank.rank_lt_iff,rank_convert ha,rank_convert hb,source_reach,read_lt]
  exact (Term.lt_iff_val_lt b.2.1 a.2.1).symm

theorem closed {a b : exbOT.State} (ha : Domain a) (hr : exbOT.Rel b a) : Domain b :=
  (Term.val_lt_val b.2.1 a.2.1 (Term.exbOT_Rel_lt hr).2.2).trans ha

theorem cofinal {a : exbOT.State} (ha : Domain a) {C : trio.State} (hr : trio.Rel C (convert a)) :
    ∃ b, Domain b ∧ exbOT.Rel b a ∧ ReflTransGen trio.Rel C (convert b) := by
  have hl := BMRank.decrease hr
  rw [rank_convert ha] at hl
  obtain ⟨d,hd,he⟩ := (image C).mpr (hl.trans (term_below a))
  rw [← he,rank_convert hd] at hl
  have hne : a.1 ≠ .nil := by
    intro hh; rw [hh,Term.val_nil] at hl; exact (not_lt_zero hl).elim
  obtain ⟨n,hn⟩ := Term.exbOT_exists_le_step a hne d.2.1 (Term.lt_of_val_lt_OT d.2.1 a.2.1 hl)
  have hs : exbOT.Rel (exbOT.step a n) a := ⟨hne,n,rfl⟩
  refine ⟨_,closed ha hs,hs,?_⟩
  rw [← he]
  rcases Term.le_iff_lt_or_eq.mp hn with l|e
  · exact ((reach (closed ha hs) hd).mpr ((source_reach _ _).mpr ((read_lt _ _).mpr l))).to_reflTransGen
  · rw [show d = exbOT.step a n from Subtype.ext e]


open Witness

theorem pair {a : exbOT.State} {A : trio.State}
    (h : Rewrite.rank bm4_wf A = Rewrite.rank exbOT_wf a) : Domain a ∧ convert a = A := by
  rw [Rewrite.rank_def exbOT_wf,Term.rank_exbOT_eq_val] at h
  have hd : Domain a := by unfold Domain; rw [← h]; exact below A
  exact ⟨hd,injective ((rank_convert hd).trans h.symm)⟩

theorem sound_iff : (∀ a, Val (convert a).1 (readTerm a.1)) ↔ Agreement := by
  refine ⟨fun h => agreement_iff.mpr ⟨?_,h⟩,fun h => (agreement_iff.mp h).2⟩
  intro a
  by_contra hn
  have hz := pair (num_rank 0)
  have he : convert a = convert (num 0) := by rw [hz.2,convert,dif_neg hn]
  have ha := h a
  rw [he] at ha
  have heq : a = num 0 :=
    represents_injective ⟨(convert (num 0)).2.1,ha⟩ ⟨(convert (num 0)).2.1,h _⟩
  exact hn (heq.symm ▸ hz.1)

theorem inverse_iff : IsInverse convert ↔ Complete := by
  refine ⟨fun h => convert_iff.mpr ⟨?_,h⟩,fun h => (convert_iff.mp h).2⟩
  exact (agreement_iff.mp (sound_iff.mp fun a => (h a _).mp rfl)).1

def toAll (a : exbOT.State) := embed (convert a)

theorem not_preserves : ¬ ∀ a b, Domain a → Domain b → exbOT.Rel b a →
    (bmsAllL 2).Rel (toAll b) (toAll a) := by
  intro h
  have hr := reflect_step (h high low (pair high_rank).1 (pair low_rank).1 source)
  rw [(pair high_rank).2,(pair low_rank).2] at hr
  exact no_step hr

def goals : TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2)
    (fun _ => Domain) (fun _ => toAll) where
  sourceEn := "countable extended Buchholz terms of rank below the BMS rank of SRO"
  sourceJa := "BMS の SRO の階数未満の可算標準項"
  targetEn := "all three-row matrices"
  targetJa := "全ての3行行列"
  preserves := .refuted fun h => not_preserves (h ())
  commutes := .refuted (by
    rintro ⟨ρ,h⟩
    apply not_preserves
    rintro a _ ha _ ⟨hne,k,rfl⟩
    exact ⟨fun he => hne ((h ()).2 a ha he),ρ () k,((h ()).1 a k ha).2⟩)
  injective := .proved fun _ _ _ ha hb e => convert_inj ha hb (embed_injective e)
  surjective := .refuted (by
    intro h
    obtain ⟨a,_,he⟩ := h () (asBms SRO)
    exact embed_ne_sro (convert a) he)
  cofinal := .proved (by
    rintro _ a ha _ ⟨hne,n,rfl⟩
    let C := trio.step (convert a) (n+1)
    have he : embed C = (bmsAllL 2).step (toAll a) n := expand_bridge (convert a).2.1 n
    have hs : trio.Rel C (convert a) := reflect_step ⟨hne,n,he⟩
    obtain ⟨b,hb,hr,hc⟩ := cofinal ha hs
    rw [← he]
    exact ⟨b,hb,hr,embed_reach hc⟩)
  rank := .proved (by
    intro _
    refine ⟨exbOT_wf,bmsAllL_wf 2,fun a ha => ?_⟩
    rw [Rewrite.rank_def exbOT_wf,Term.rank_exbOT_eq_val]
    exact (bm4_rank _).symm.trans (rank_convert ha))


/-- A failure of the upper bound under agreement would already give two
distinct matrices for a *direct* SRO expansion term. -/
def UniqueMarkers := ∀ (n : Nat) (A : trio.State),
    Val A.1 (readTerm (marker n).1) → A = Snoc.first (n+1)

theorem markers_iff : Complete ↔ Agreement ∧ UniqueMarkers := by
  constructor
  · intro h
    refine ⟨(complete_iff.mp h).1,fun n A ha => injective ?_⟩
    exact ((pair_of_complete h _ _).mpr ha).trans
      ((pair_of_complete h _ _).mpr (marker_val n)).symm
  rintro ⟨h,hm⟩
  obtain ⟨hd,hv⟩ := agreement_iff.mp h
  apply complete_iff.mpr
  refine ⟨h,?_⟩
  rw [height_eq]
  apply Ordinal.iSup_le
  intro n
  rw [← hm n _ (hv _),rank_convert (hd _)]
  exact Order.succ_le_iff.mpr (term_below _)

/-- Without hypotheses either every countable term has its rank
represented, or every standard matrix does. -/
theorem comparison : (∀ a, Domain a) ∨ ∀ A : trio.State, ∃ a, Domain a ∧ convert a = A := by
  rw [domain_all_iff,onto_iff]
  exact le_total _ _

theorem agrees_below (a : exbOT.State) (h : readTerm a.1 ≤ Powers.ceiling) :
    Domain a ∧ Val (convert a).1 (readTerm a.1) := by
  let x : Powers.segment.terms.State := ⟨a,(Powers.domain a).mpr h⟩
  let A := (Powers.segment.convert x).1
  have he : rank A = Term.val a.1 := (bm4_rank A).trans (Powers.rank_val x)
  have hd : Domain a := by unfold Domain; rw [← he]; exact below A
  have he' := injective ((rank_convert hd).trans he.symm)
  rw [he']
  exact ⟨hd,Powers.segment.sound x⟩

theorem above_iff : Agreement ↔ ∀ (a : exbOT.State) (A : trio.State),
    Powers.ceiling < readTerm a.1 → TRIO.seqlex Powers.summit A.1 →
      rank A = Term.val a.1 → Val A.1 (readTerm a.1) := by
  refine ⟨fun h a A _ _ => h a A,?_⟩
  intro h a A he
  by_cases hl : Powers.ceiling < readTerm a.1
  · apply h a A hl _ he
    by_contra hh
    obtain ⟨x,hx⟩ := Powers.segment.onto
      ⟨A,(Powers.segment.inside_iff Powers.contains_high A).mpr hh⟩
    have hr : rank A = Term.val x.1.1 := by
      have e : (Powers.segment.convert x).1 = A := congrArg Subtype.val hx
      rw [← e]
      exact (bm4_rank _).trans (Powers.rank_val x)
    have e : a = x.1 := term_inj (he.symm.trans hr)
    exact hl.not_ge (e.symm ▸ (Powers.domain x.1).mp x.2)
  obtain ⟨hd,hv⟩ := agrees_below a (le_of_not_gt hl)
  rwa [injective ((rank_convert hd).trans he.symm)] at hv

end
end Ytosk.Inverse.Common

#print axioms Ytosk.Inverse.Common.matrices
#print axioms Ytosk.Inverse.Common.matched_matrix
#print axioms Ytosk.Inverse.Common.matched_term
#print axioms Ytosk.Inverse.Common.lower
#print axioms Ytosk.Inverse.Common.equal_height
#print axioms Ytosk.Inverse.Common.graph_iff
#print axioms Ytosk.Inverse.Common.complete_iff
#print axioms Ytosk.Inverse.Common.markers_iff
#print axioms Ytosk.Inverse.Common.comparison
#print axioms Ytosk.Inverse.Common.agrees_with_cut
#print axioms Ytosk.Inverse.Common.inverse_iff
#print axioms Ytosk.Inverse.Common.above_iff
#print axioms Ytosk.Inverse.Common.goals

