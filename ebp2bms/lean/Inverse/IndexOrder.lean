import Inverse.IndexExtension

/-! # Order and reachability across different indices and tower heights -/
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

theorem raw_reach {D E : trio.State} :
    TransGen (bmsAllL 2).Rel (embed D) (embed E) ↔ rank D < rank E := by
  constructor
  · intro h
    have hl : Rewrite.rank (bmsAllL_wf 2) (embed D) < Rewrite.rank (bmsAllL_wf 2) (embed E) := by
      rw [Rewrite.rank_def,Rewrite.rank_def]
      exact rank_lt_of_transGen h
    exact (bm4_rank D).trans_lt (hl.trans_eq (bm4_rank E).symm)
  intro h
  rcases reflTransGen_iff_eq_or_transGen.mp (embed_reach (BMRank.rank_lt_iff.mp h).to_reflTransGen)
    with he|he
  · exact (h.ne (congrArg rank (embed_injective he.symm))).elim
  exact he

theorem out_zero (h : Domain (member X 0)) : output (member X 0) h = output _ (source X) :=
  Subtype.ext (congrArg (fun a : exbOT.State => translate a.1) (member_zero X))

theorem lower_member (n : Nat) (h : Domain (member X n)) :
    rank (output (trioSource X) (source X)) ≤ rank (output (member X n) h) := by
  cases n with
  | zero => rw [out_zero]
  | succ n =>
    have hh := (trio_transGen_iff (rawTower (next X) X rfl (n+1)) (rawTower (next X) X rfl 0)
      (tower_standard (next X) X rfl _) (tower_standard (next X) X rfl _)).mpr
      (TrioSucc.towerMatrix_strictMono X.1 (Nat.succ_pos n))
    rw [← raw_member X _ h,← raw_member X 0 (.inr ⟨X,0,rfl⟩),raw,raw,out_zero] at hh
    exact (raw_reach.mp hh).le

theorem member_cross (hl : X.1 < Y.1) (m n : Nat) (ha : Domain (member X m)) (hb : Domain (member Y n)) :
    rank (output _ ha) < rank (output _ hb) := by
  have hn : Y.1 ≠ .nil := fun e => Term.not_lt_nil _ (e ▸ hl)
  suffices rank (output _ ha) < rank (output (trioSource Y) (source Y)) from
    this.trans_le (lower_member Y n hb)
  apply raw_reach.mp
  change TransGen _ (raw _ ha) (raw _ (source Y))
  rw [raw_member,raw_source Y hn]
  have hh := tower_reach (next X) X rfl m
  rcases Term.lt_trichotomy (next X).1 Y.1 with h|h|h
  · have hr : TransGen exbOT.Rel (trioSource (next X)) (trioSource Y) := by
      rw [source_reach,read_lt]
      exact TrioCofPsi.psiOmega_lt_iff.mpr h
    exact hh.trans ((exbToTrio_transGen_iff (trioSource_dom Y) (trioSource_dom (next X))).mpr hr)
  · rw [← (show next X = Y from Subtype.ext h)];exact hh
  have he : Y.1 = (next X).1 := eq_addT_t1_of_between hl (Term.le_iff_lt_or_eq.mpr (.inl h))
  rw [he] at h;exact (Term.lt_irrefl _ h).elim

theorem term_cross (hl : X.1 < Y.1) (m n : Nat) : (member X m).1 < (member Y n).1 := by
  rw [member_eq,member_eq,towerT,towerT]
  exact Term.psi_lt_psi_iff.mpr (.inr ⟨rfl,Term.psi_lt_psi_iff.mpr (.inl hl)⟩)

theorem members_strict (m n : Nat) (ha : Domain (member X m)) (hb : Domain (member Y n))
    (hl : (member X m).1 < (member Y n).1) : rank (output _ ha) < rank (output _ hb) := by
  rcases Term.lt_trichotomy X.1 Y.1 with h|h|h
  · exact member_cross X Y h m n ha hb
  · obtain rfl : X = Y := Subtype.ext h
    apply raw_reach.mp
    change TransGen _ (raw _ ha) (raw _ hb)
    rw [raw_member,raw_member,tower_order,source_reach,read_lt]
    exact hl
  exact (Term.lt_irrefl _ (Term.lt_trans hl (term_cross Y X h n m))).elim

theorem nums (n : Nat) (h : Domain (num n)) : rank (output _ h) = Term.val (num n).1 := by
  rw [show output _ h = Witness.zeros n from Subtype.ext (on_num n),BMRank.rank,
    Witness.num_rank,Rewrite.rank_def,Term.rank_exbOT_eq_val]

theorem num_low (n : Nat) (h : Domain (num n)) : rank (output _ h) < rank (output (trioSource zero) (source zero)) := by
  rw [show output _ h = Witness.zeros n from Subtype.ext (on_num n)]
  exact BMRank.decrease (show trio.Rel (Witness.zeros n) lowM from ⟨(by intro h;cases h),n,rfl⟩)

theorem low_member (n : Nat) (h : Domain (member X n)) :
    rank (output (trioSource zero) (source zero)) ≤ rank (output _ h) := by
  by_cases hn : X.1 = .nil
  · obtain rfl : X = zero := Subtype.ext hn
    exact lower_member _ _ h
  have h' := member_cross zero X (by
    change Term.nil < X.1
    cases he : X.1 with
    | nil => contradiction
    | cons => exact Term.nil_lt_cons _ _ _) 0 n (.inr ⟨_,_,rfl⟩) h
  rw [out_zero] at h'
  exact h'.le

theorem num_member (m n : Nat) : (num m).1 < (member X n).1 := by
  have h : (member zero 0).1 < (member X n).1 ∨ (member zero 0).1 = (member X n).1 := by
    cases ht : X.1 with
    | nil =>
      obtain rfl : X = zero := Subtype.ext ht
      cases n with
      | zero => exact .inr rfl
      | succ n => left;rw [member_eq,member_eq];exact TrioSucc.member_lt _ (Nat.succ_pos n)
    | cons => exact .inl (term_cross zero X (by rw [ht];exact Term.nil_lt_cons _ _ _) 0 n)
  change Term.numeral m < _
  have hl : Term.numeral m < (member zero 0).1 := by rw [member_zero];exact Term.numeral_lt_tw m
  rcases h with h|h
  · exact Term.lt_trans hl h
  rw [← h];exact hl

theorem strict (ha : Domain a) (hb : Domain b) (hl : a.1 < b.1) :
    rank (output _ ha) < rank (output _ hb) := by
  have ha' := ha
  have hb' := hb
  rcases ha' with ⟨m,rfl⟩|⟨X,m,rfl⟩ <;> rcases hb' with ⟨n,rfl⟩|⟨Y,n,rfl⟩
  · rw [nums,nums];exact Term.val_lt_val (num m).2.1 (num n).2.1 hl
  · exact (num_low m ha).trans_le (low_member Y n hb)
  · exact (Term.lt_irrefl _ (Term.lt_trans hl (num_member X n m))).elim
  exact members_strict X Y m n ha hb hl

theorem order (ha : Domain a) (hb : Domain b) :
    rank (output _ ha) < rank (output _ hb) ↔ a.1 < b.1 := by
  refine ⟨fun h => ?_,strict ha hb⟩
  rcases Term.lt_trichotomy a.1 b.1 with hl|hl|hl
  · exact hl
  · obtain rfl : a = b := Subtype.ext hl;exact (lt_irrefl _ h).elim
  exact (h.not_gt (strict hb ha hl)).elim

theorem reach (ha : Domain a) (hb : Domain b) :
    TransGen (bmsAllL 2).Rel (raw a ha) (raw b hb) ↔ TransGen exbOT.Rel a b := by
  rw [raw,raw,raw_reach,order,source_reach,read_lt]

theorem compare_rank (ha : Domain a) (hb : Domain b) :
    Rewrite.rank (bmsAllL_wf 2) (raw a ha) < Rewrite.rank (bmsAllL_wf 2) (raw b hb) ↔
    Rewrite.rank Term.exbOT_wf a < Rewrite.rank Term.exbOT_wf b := by
  rw [raw,raw,embed,embed,← bm4_rank,← bm4_rank,Rewrite.rank_def Term.exbOT_wf,
    Rewrite.rank_def Term.exbOT_wf,Term.rank_exbOT_eq_val,Term.rank_exbOT_eq_val]
  exact (order ha hb).trans ⟨Term.val_lt_val a.2.1 b.2.1,Term.lt_of_val_lt_OT a.2.1 b.2.1⟩

#print axioms reach
#print axioms compare_rank
end Ytosk.Inverse.Index.Extension
