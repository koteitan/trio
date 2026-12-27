import Inverse.IndexCofinal

/-! # The remaining rank equations on the enlarged domain -/
namespace Ytosk.Inverse.Index.Extension
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b c : exbOT.State} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Witness (low lowM num)
variable (Y : exbE0.State)


open BMRank (rank)
def omegaIndex : exbE0.State := ⟨Term.tw,by decide,by decide⟩

theorem rank_iff (ha : Domain a) : EqualRank a ha ↔ BMRank.Correct (output a ha) := by
  have he : evaluate (output _ ha).1 = readTerm a.1 := val_unique
    (evaluate_val (output _ ha).2.1 (output _ ha).2.2) (correct ha).2
  rw [EqualRank,raw,embed,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val,
    BMRank.Correct,he,BMRank.value,write_read,and_iff_right ((read_ot _).mpr a.2.1)]
  rfl

theorem certified (ha : Domain a) (hl : ¬ TRIO.seqlex Fan.summit.1 (translate a.1)) :
    EqualRank _ ha ∧ Locate.Hit a (output a ha) := by
  have hi := (Fan.segment.inside_iff Fan.contains_high (output _ ha)).mpr hl
  have h := Fan.summit_tree.path Fan.summit rfl hi
  obtain ⟨b,hb⟩ := Locate.Fan.onto_below (D := output a ha) hl
  have he : a = b := Subtype.ext (read_inj (val_unique (correct ha).2 hb.sound))
  exact ⟨(rank_iff _).mpr (BMRank.of_tree h),he.symm ▸ hb⟩

theorem member_dom (n : Nat) : Domain (member X n) := .inr ⟨_,_,rfl⟩

theorem first_limit :
    EqualRank _ (member_dom omegaIndex 1) ∧
    Locate.Hit (member omegaIndex 1) (output _ (member_dom omegaIndex 1)) := by
  apply certified
  rw [on_member]
  exact fun h => (by decide :
    Search.lex Fan.summit.1 (ofL (towerMatrix omegaIndex.1 1)) ≠ true) (Search.lex_iff.mpr h)

theorem below (h : Domain a) (hl : a.1 ≤ (member omegaIndex 1).1) :
    EqualRank _ h ∧ Locate.Hit a (output a h) := by
  have hu : rank (output _ h) ≤ rank (output _ (member_dom omegaIndex 1)) := by
    rcases Term.le_iff_lt_or_eq.mp hl with hl|hl
    · exact (strict _ _ hl).le
    obtain rfl : a = member omegaIndex 1 := Subtype.ext hl
    exact le_rfl
  apply certified
  intro hh
  have ht := (Peel.lex.mpr (show TRIO.seqlex Fan.summit.1 (output _ h).1 from hh)).trans_le hu
  have hr := Peel.lex.mp ht
  change TRIO.seqlex Fan.summit.1 (translate (member omegaIndex 1).1) at hr
  rw [on_member] at hr
  exact (by decide : Search.lex Fan.summit.1 (ofL (towerMatrix omegaIndex.1 1)) ≠ true)
    (Search.lex_iff.mpr hr)

theorem finite (hl : X.1 < Term.tw) (n : Nat) :
    EqualRank _ (member_dom X n) ∧ Locate.Hit (member X n) (output _ (member_dom X n)) :=
  below _ (Term.le_iff_lt_or_eq.mpr (.inl (term_cross X omegaIndex hl n 1)))

theorem low_source (hl : X.1 ≤ Term.tw) : EqualRank _ (source X) := by
  by_cases hn : X.1 = .nil
  · obtain rfl : X = zero := Subtype.ext hn
    exact rank_zero
  exact (rank_positive X hn).mpr ((trioSource_rank_iff_of_le_omega X hl).mpr hn)

/-- Exact rank reduction. The height-zero members are proved by the rank
recurrence at the original sources, even at indices above omega. -/
theorem reduction : (∀ a, ∀ h : Domain a, EqualRank a h) ↔
    ∀ X : exbE0.State, Term.tw ≤ X.1 → ∀ n, 0 < n → (X.1 = Term.tw → 1 < n) →
      EqualRank _ (member_dom X n) := by
  refine ⟨fun h _ _ _ _ _ => h _ _,?_⟩
  intro h
  have pos (X : exbE0.State) (n : Nat) (hn : 0 < n) : EqualRank _ (member_dom X n) := by
    rcases Term.lt_trichotomy X.1 Term.tw with hl|he|hl
    · exact (finite X hl n).1
    · obtain rfl : X = omegaIndex := Subtype.ext he
      rcases (show 1 ≤ n from hn).eq_or_lt with he'|hl
      · rw [show n = 1 by omega];exact first_limit.1
      exact h _ (Term.le_iff_lt_or_eq.mpr (.inr rfl)) _ hn (by omega)
    exact h _ (Term.le_iff_lt_or_eq.mpr (.inl hl)) _ hn (fun he => (Term.lt_irrefl _ (he ▸ hl)).elim)
  have hall : ∀ X : exbE0.State, X.1 ≠ .nil → TrioRankAt X := by
    apply trioSource_rank_reduction.mpr
    intro X _ hd
    obtain ⟨Y,he,_⟩ := previous X hd
    obtain rfl : X = next Y := Subtype.ext he
    apply tower_rank (next Y) Y rfl
    intro i
    have hr := pos Y (i+1) (Nat.succ_pos _)
    rw [EqualRank,raw_member] at hr
    exact ⟨i+1,by omega,hr⟩
  intro a ha
  have ha' := ha
  rcases ha' with ⟨n,rfl⟩|⟨X,n,rfl⟩
  · rw [EqualRank,raw,embed,← bm4_rank,show output _ ha = Witness.zeros n from Subtype.ext (on_num n)]
    exact Witness.num_rank n
  cases n with
  | succ n => exact pos X _ (Nat.succ_pos _)
  | zero =>
    have he : EqualRank _ (source X) := by
      by_cases hn : X.1 = .nil
      · obtain rfl : X = zero := Subtype.ext hn
        exact rank_zero
      exact (rank_positive X hn).mpr (hall X hn)
    exact (show ∀ a, a = trioSource X → ∀ h : Domain a, EqualRank a h from
      by rintro a rfl _;exact he) _ (member_zero X) ha

#print axioms below
#print axioms reduction
end Ytosk.Inverse.Index.Extension
