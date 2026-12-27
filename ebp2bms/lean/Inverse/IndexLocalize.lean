import Inverse.IndexInitial

/-! # Localization of the remaining agreement cases to a fixed initial segment -/
namespace Ytosk.Inverse.Index.Shield
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Grove
variable {α : exbOT.State}

open Graft Weak
open Limit (Free)
open Weak.Blocks (Pending)
open Width (critical)

theorem basic (ih : Earlier A)
    (H : Critical A → Certified A.1) : Certified A.1 := by
  apply Forest.induction_step ih
  intro ha hl
  by_cases hu : TRIO.seqlex Fan.summit.1 A.1
  · by_cases hf : Free A.1
    · have hn : 2 ≤ A.1.length := by
        by_contra! hc
        have hp := List.length_pos_iff.mpr ha.1
        obtain ⟨c,he⟩ := List.length_eq_one_iff.mp (show A.1.length = 1 by omega)
        have hh := Principal.head A
        rw [he] at hh hl
        change c = (0,0,0) at hh
        rw [hh] at hl
        simp [Tower.peak,TRIO.seqlex,TRIO.collt] at hl
      by_cases hz : col A.1 (A.1.length-1) = (1,1,0)
      · obtain ⟨B,hr,hb,hf',he⟩ := split_diag ha hf hn hz
        rw [he]
        exact diag_certified hb hf' (ih B (.single hr))
      exact H ⟨⟨⟨ha,hf,hn⟩,hz⟩,hu⟩
    obtain ⟨P,N,hf',he,hp,hq⟩ := Epsilon.gap ha hf
    have hd : Certified N.1 := by
      rw [he]
      exact diag_certified P.2 hf' (ih P.1 (BMRank.rank_lt_iff.mp hp))
    exact hd.path N rfl (BMRank.rank_lt_iff.mp hq).to_reflTransGen
  exact Fan.summit_tree.path Fan.summit rfl ((Fan.segment.inside_iff Fan.contains_high A).mpr hu)


open Weak.Blocks in
theorem advance (ih : Earlier A)
    (H : Pending Peak.rule A → rank Diagonal.roof < rank A → Correct A) : Certified A.1 := by
  by_cases hu : rank Diagonal.roof < rank A
  · apply basic ih
    intro hc
    have ht : rank Fan.summit < rank A := Peel.lex.mpr hc.2
    by_cases hn : Clean Peak.band A.1
    · have h : Edge Peak.band A := ⟨hc.1.toLarge,hn,ht.le⟩
      by_cases he : ∃ B : trio.State, ∃ g : Edge Peak.band B, A = Blocks.cap Peak.rule g
      · obtain ⟨B,g,rfl⟩ := he
        exact certify_cap Peak.rule g (ih B (BMRank.rank_lt_iff.mp (Blocks.lt Peak.rule g)))
      obtain ⟨ho,heq⟩ := H ((pending_iff Peak.rule).mpr ⟨h,ht,he⟩) hu
      apply BMRank.certified_of_rank ih hc.1.atomic
      · rw [← atomic_root hc.1.atomic A.2.1 A.2.2];exact ho
      rw [← BMRank.principal,← atomic_root hc.1.atomic A.2.1 A.2.2]
      exact heq
    obtain ⟨B,g,hb,hl⟩ := cover Peak.rule hc.1.toLarge ht.le hn
    have hw := certify_cap Peak.rule g (ih B (BMRank.rank_lt_iff.mp hb))
    exact hw.path (Blocks.cap Peak.rule g) rfl (BMRank.rank_lt_iff.mp hl).to_reflTransGen
  exact Diagonal.roof_tree.path Diagonal.roof rfl
    ((Locate.inside_rank Diagonal.segment A).mpr (le_of_not_gt hu))

theorem localize {D : trio.State}
    (H : ∀ A, rank A < rank D → Earlier A → Pending Peak.rule A →
      rank Diagonal.roof < rank A → Correct A) : Earlier D := by
  intro A
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    intro hr
    have he : Earlier A := fun B hb => ih B hb (hb.trans hr)
    exact advance he (H A (BMRank.lt hr) he)

/-- This test uses only countable terms in the interval for exbToTrio. -/
def Test (a : exbOT.State) : Prop :=
  critical (readTerm a.1) = true ∧ readTerm a.1 < cap

theorem agreement : Earlier top ↔ ∀ (a : exbOT.State) (A : trio.State),
    Test a → Pure A.1 → rank A = Term.val a.1 → Val A.1 (readTerm a.1) := by
  constructor
  · intro h a A _ hp he
    have hc := BMRank.of_tree (A := A) (earlier_iff_pure.mp h A hp)
    have heq := Common.term_inj (a := (⟨writeTerm (evaluate A.1),
      (read_ot _).mp (by rw [read_write];exact hc.1),
      (read_lt _ _).mp (by rw [read_write];exact val_lt_Om1 (evaluate_val A.2.1 A.2.2))⟩ :
        exbOT.State)) (b := a) (hc.2.symm.trans he)
    subst a
    rw [read_write]
    exact evaluate_val A.2.1 A.2.2
  intro h
  apply localize
  intro A hl ih hp hu
  obtain ⟨a,he,hc,_⟩ := Width.candidate hp ih hu
  have hA := below hl
  exact Width.conclude he (h a A ⟨hc,(candidate_iff ih he).mp hA⟩ hA he)

theorem by_upper : Earlier top ↔ ∀ a, Test a → ∃ A : trio.State,
    Val A.1 (readTerm a.1) ∧ rank A ≤ Term.val a.1 := by
  constructor
  · intro h a ha
    have hr := rank_top fun n => original_rank h (towerIndex n) (by simp [towerIndex,twr])
    have hl : Term.val a.1 < rank top := by
      have := (BMRank.value_lt ((read_ot _).mpr a.2.1) cap_ot).mpr ha.2
      rwa [value,write_read,← hr] at this
    obtain ⟨A,he,_⟩ := Common.realizes top hl.le
    exact ⟨A,agreement.mp h a A ha (below (he.trans_lt hl)) he,he.le⟩
  intro h
  apply localize
  intro A hl ih hp hu
  obtain ⟨a,he,hc,_⟩ := Width.candidate hp ih hu
  obtain ⟨B,hv,hb⟩ := h a ⟨hc,(candidate_iff ih he).mp (below hl)⟩
  rw [← he] at hb
  rcases hb.eq_or_lt with e|e
  · exact Width.conclude he (Common.injective e ▸ hv)
  exact (e.ne ((Width.earlier_value ih e hv).trans he.symm)).elim

/-- An equivalent closure test without ordinals on either side. -/
theorem closure : Earlier top ↔ ∀ (a : exbOT.State) (A : trio.State),
    Test a → Pure A.1 → Width.ClosedAt A a := by
  constructor
  · intro h a A ha hp ht
    have ih : Earlier A := fun B hb =>
      h _ (BMRank.rank_lt_iff.mp ((BMRank.lt hb).trans (pure_iff.mp hp)))
    obtain ⟨B,hv,he⟩ := by_upper.mp h a ha
    rcases lt_trichotomy (rank B) (rank A) with hl|hl|hl
    · exact .inl ⟨B,Peel.lex.mp hl,hv⟩
    · exact .inr (Common.injective hl ▸ hv)
    have hc := BMRank.of_tree (A := A) (earlier_iff_pure.mp h A hp)
    have heq := hc.2.symm.trans_lt (hl.trans_le he)
    have hn : a.1 ≠ .nil := by
      intro hz
      rw [hz,Term.val_nil] at heq
      exact not_lt_zero heq
    have ho : Term.OT (writeTerm (evaluate A.1)) :=
      (read_ot _).mp (by rw [read_write];exact hc.1)
    obtain ⟨n,hb⟩ := Term.exbOT_exists_le_step a hn ho (Term.lt_of_val_lt_OT ho a.2.1 heq)
    have hh := (Width.before ih).mp (ht _ ⟨hn,n,rfl⟩)
    rw [hc.2] at hh
    exact (Term.lt_of_val_lt_OT (exbOT.step a n).2.1 ho hh |>
      fun h => (Term.le_iff_lt_or_eq.mp hb).elim (fun g => (Term.lt_irrefl _ (Term.lt_trans g h)).elim)
        (fun g => (Term.lt_irrefl _ (g ▸ h)).elim))
  intro h
  apply localize
  intro A hl ih hp hu
  obtain ⟨a,he,hc,_⟩ := Width.candidate hp ih hu
  exact Width.conclude he (Width.extend ih he
    (h a A ⟨hc,(candidate_iff ih he).mp (below hl)⟩ (below hl)))

theorem ranks (h : ∀ (a : exbOT.State) (A : trio.State),
    Test a → Pure A.1 → Width.ClosedAt A a) :
    ∀ X : exbE0.State, X.1 ≠ .nil → TrioRankAt X := original_rank (closure.mpr h)

theorem finite_layers : Earlier top ↔ ∀ n, Earlier (line n) := by
  constructor
  · intro h n B hb
    exact h B (.tail hb ⟨(by decide : top.1 ≠ []),n+1,rfl⟩)
  intro h
  apply earlier_iff_pure.mpr
  intro A hp
  obtain ⟨n,hn⟩ := exists_line hp
  have hl : rank (line n) < rank (line (n+1)) := by
    apply Peel.lex.mpr
    obtain ⟨Q,hq⟩ := expansion_prefix top.1 (Nat.le_succ (n+1))
    have hq' : (line (n+1)).1 = (line n).1 ++ Q := hq
    have hne : Q ≠ [] := by
      intro he
      rw [he,List.append_nil] at hq'
      have := congrArg List.length hq'
      rw [line_len,line_len] at this;omega
    rw [hq']
    exact TRIO.seqlex_prefix hne _
  exact h (n+1) A (BMRank.rank_lt_iff.mp (hn.trans_lt hl))

end Ytosk.Inverse.Index.Shield
#print axioms Ytosk.Inverse.Index.Shield.agreement
#print axioms Ytosk.Inverse.Index.Shield.by_upper
#print axioms Ytosk.Inverse.Index.Shield.closure
#print axioms Ytosk.Inverse.Index.Shield.ranks
#print axioms Ytosk.Inverse.Index.Shield.finite_layers
