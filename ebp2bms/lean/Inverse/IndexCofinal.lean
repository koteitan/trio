import Inverse.IndexOrder

/-! # The two rank induction premises on the original family of sources -/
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



theorem input (n : Nat) :
    TransGen (bmsAllL 2).Rel (raw _ (step X n)) (raw _ (source X)) :=
  (reach _ _).mpr (.single ⟨(by intro h;cases h),n,rfl⟩)

theorem extend_old (h : TrioDom a) :
    ReflTransGen (bmsAllL 2).Rel (exbToTrio a) (raw a (of_dom h)) := by
  obtain ⟨β,ho,hl,he⟩ := h
  let Y : exbE0.State := ⟨β,ho,hl⟩
  obtain rfl : a = trioSource Y := Subtype.ext he
  by_cases hz : Y.1 = .nil
  · have he' : Y = zero := Subtype.ext hz
    have hr : ReflTransGen (bmsAllL 2).Rel (exbToTrio (trioSource zero))
        (raw _ (source zero)) := by
      apply TransGen.to_reflTransGen
      apply TransGen.tail (b := (bmsAllL 2).step (embed lowM) 0)
      · exact .single ⟨(by intro h;cases h),0,rfl⟩
      exact ⟨(by intro h;cases h),0,rfl⟩
    change ReflTransGen _ (exbToTrio (trioSource Y)) (raw _ (source Y))
    rw [he'];exact hr
  exact reflTransGen_iff_eq_or_transGen.mpr (.inl (raw_source Y hz))

theorem cofinal (C : (bmsAllL 2).State) (hr : (bmsAllL 2).Rel C (raw _ (source X))) :
    ∃ n, ReflTransGen (bmsAllL 2).Rel C (raw _ (step X n)) := by
  by_cases hz : X.1 = .nil
  · have he : X = zero := Subtype.ext hz
    subst X
    rw [raw_zero] at hr
    obtain ⟨_,k,rfl⟩ := hr
    have hh : exbOT.step (trioSource zero) (k+1) = num (k+1) := Witness.low_step _
    have hu : output _ (step zero (k+1)) = trio.step lowM (k+1) := by
      apply Subtype.ext
      change translate (exbOT.step (trioSource zero) (k+1)).1 = _
      rw [hh,on_num];rfl
    refine ⟨k+1,?_⟩
    rw [raw,hu]
    exact reflTransGen_iff_eq_or_transGen.mpr (.inl (expand_bridge lowM.2.1 k))
  rw [raw_source X hz] at hr
  rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) hz with hd|hd
  · obtain ⟨Y,he,_⟩ := previous X hd
    obtain rfl : X = next Y := Subtype.ext he
    obtain ⟨n,_,hh⟩ := tower_cofinal _ Y rfl C hr 0
    refine ⟨n,?_⟩
    change ReflTransGen _ C (raw (member Y n) _)
    rw [raw_member]
    exact hh.to_reflTransGen
  obtain ⟨b,hb,⟨_,n,rfl⟩,hr'⟩ := trioSource_cofinal_limit X hd _ hr
  exact ⟨n,hr'.trans (extend_old hb)⟩

theorem cofinal_at (ha : TrioDom a) (C : (bmsAllL 2).State)
    (hc : (bmsAllL 2).Rel C (raw _ (of_dom ha))) :
    ∃ b, ∃ hb : Domain b, exbOT.Rel b a ∧ ReflTransGen (bmsAllL 2).Rel C (raw b hb) := by
  obtain ⟨α,ho,hl,he⟩ := ha
  obtain rfl : a = trioSource ⟨α,ho,hl⟩ := Subtype.ext he
  obtain ⟨n,hn⟩ := cofinal ⟨α,ho,hl⟩ C hc
  exact ⟨_,step _ n,⟨(by intro h;cases h),n,rfl⟩,hn⟩

def EqualRank (a : exbOT.State) (h : Domain a) :=
  Rewrite.rank (bmsAllL_wf 2) (raw a h) = Rewrite.rank Term.exbOT_wf a

theorem rank_at (h : ∀ n, EqualRank _ (step X n)) : EqualRank _ (source X) := by
  simp only [EqualRank,Rewrite.rank_def] at *
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨C,hc⟩
    obtain ⟨n,hn⟩ := cofinal X C hc
    have hl : IsWellFounded.rank (bmsAllL 2).Rel C ≤
        IsWellFounded.rank (bmsAllL 2).Rel (raw _ (step X n)) := by
      rcases reflTransGen_iff_eq_or_transGen.mp hn with e|hr
      · rw [e]
      exact (rank_lt_of_transGen hr).le
    rw [h n] at hl
    exact Order.succ_le_of_lt (hl.trans_lt (IsWellFounded.rank_lt_of_rel
      (show exbOT.Rel (exbOT.step (trioSource X) n) (trioSource X) from ⟨(by intro h;cases h),n,rfl⟩)))
  rw [IsWellFounded.rank_eq]
  refine Ordinal.iSup_le ?_
  rintro ⟨_,_,n,rfl⟩
  rw [← h n]
  exact Order.succ_le_of_lt (rank_lt_of_transGen (input X n))

theorem rank_zero : EqualRank _ (source zero) := by
  rw [EqualRank,raw_zero,embed,← bm4_rank];exact Witness.low_rank

theorem rank_positive (hn : X.1 ≠ .nil) : EqualRank _ (source X) ↔ TrioRankAt X := by
  rw [EqualRank,raw_source X hn,TrioRankAt]

#print axioms input
#print axioms cofinal_at
#print axioms rank_at
end Ytosk.Inverse.Index.Extension
