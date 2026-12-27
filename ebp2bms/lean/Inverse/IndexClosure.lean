import Inverse.IndexTrace

/-! # Local bounds for closed inputs and application to all limit indices -/
namespace Ytosk.Inverse.Locate
open T Relation Forest
open Googology Googology.Notation.ExBuchholz
open Term (exbOT)
variable {D E : trio.State} {a b : exbOT.State}

theorem Hit.le (ha : Hit a D) (hb : Hit b E) (h : ReflTransGen trio.Rel D E) :
    readTerm a.1 ≤ readTerm b.1 := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with rfl|hr
  · rw [ha.inj hb]
  exact ((source_reach _ _).mp ((ha.reach hb).mp hr)).le

theorem Closed.bounds (h : Closed a D) (hd : Hit a D) (hne : D.1 ≠ []) :
    Remaining.At D.1 := by
  have hv := evaluate_val D.2.1 D.2.2
  have he := val_unique hv hd.sound
  have hot := (read_ot a.1).mpr a.2.1
  have light (i : Nat) : ∃ b, Hit b (trio.step D i) ∧ readTerm b.1 < readTerm a.1 := by
    have hr : trio.Rel (trio.step D i) D := ⟨hne,i,rfl⟩
    obtain ⟨b,hb⟩ := h.output _ hr
    exact ⟨b,hb,(source_reach _ _).mp ((hb.reach hd).mp (.single hr))⟩
  obtain ⟨_,_,hh⟩ := light 0
  have hn : readTerm a.1 ≠ z := fun e => not_lt_z _ (e ▸ hh)
  have ha : a.1 ≠ .nil := fun e => hn (by rw [e];rfl)
  unfold Remaining.At
  rw [he]
  refine ⟨hot,?_⟩
  intro k
  have hf : isOT (fs (readTerm a.1) (natT k)) = true ∧
      fs (readTerm a.1) (natT k) < readTerm a.1 := by
    rcases cof_of_lt_Om1 _ hot (val_lt_Om1 hd.sound) hn with h | h
    · rw [fs_eq_fsD_of_cof_succ _ h (natT k) z,← fs_eq_fsD_of_cof_succ _ h z z]
      exact fs_ot_lt hot ⟨rfl, by rw [h]⟩
    · exact fs_ot_lt hot ⟨isOT_natT k, by rw [h]; exact ⟨k,rfl⟩⟩
  obtain ⟨n,hp⟩ := Term.exbOT_exists_le_step a ha
    ((read_ot (writeTerm (fs (readTerm a.1) (natT k)))).mp (by rw [read_write];exact hf.1))
    ((read_lt _ _).mp (by rw [read_write];exact hf.2))
  have hr : exbOT.Rel (exbOT.step a n) a := ⟨ha,n,rfl⟩
  obtain ⟨B,hb⟩ := h.input _ hr
  have hg := (hb.reach hd).mpr (.single hr)
  rcases hg.to_reflTransGen.cases_tail with e|⟨C,hbc,hc⟩
  · exact ((BMRank.lt hg).ne (congrArg BMRank.rank e.symm)).elim
  obtain ⟨_,i,rfl⟩ := hc
  let j := max i (k+2)
  obtain ⟨c,hj,hl⟩ := light j
  refine ⟨j,le_max_right _ _,?_⟩
  change _ ≤ evaluate (trio.step D j).1 ∧ evaluate (trio.step D j).1 < _
  rw [val_unique (evaluate_val (trio.step D j).2.1 (trio.step D j).2.2) hj.sound]
  have ht := (read_le _ _).mpr hp
  rw [read_write] at ht
  exact ⟨ht.trans (hb.le hj (hbc.trans (expansion_reach D (le_max_left _ _)))),hl⟩

#print axioms Closed.bounds
end Ytosk.Inverse.Locate

namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)

open Locate

theorem output_limit (hd : Term.dom X.1 = Term.tw) (n : Nat) :
    Trace 0 (expand (matrix X) n) := by
  cases n with
  | zero =>
    obtain ⟨L,he⟩ := expansion_prefix (matrix X) (by decide : 0 ≤ 2)
    exact restrict_trace (trace_limit X (trace X) hd 0) ⟨L,he.symm⟩
  | succ n =>
    cases n with
    | zero => rw [expand_one];exact (trace X).take _
    | succ n => exact trace_limit X (trace X) hd n

theorem input_limit (hd : Term.dom X.1 = Term.tw) (n : Nat) :
    ∃ D, Hit (exbOT.step (trioSource X) n) D := by
  obtain ⟨β,ho,hl,he⟩ := trioSource_limit_step_dom X hd n
  let Y : exbE0.State := ⟨β,ho,hl⟩
  have hy : exbOT.step (trioSource X) n = trioSource Y := Subtype.ext he
  rw [hy]
  by_cases hn : Y.1 = .nil
  · exact Locate.Fan.total_below (by
      change readTerm (psiOmega Y.1) ≤ Fan.ceiling
      rw [hn];decide)
  exact ⟨_,hit Y hn⟩

theorem closed (hd : Term.dom X.1 = Term.tw) : Locate.Closed (trioSource X) (state X) := by
  constructor
  · rintro _ ⟨_,n,rfl⟩
    exact input_limit X hd n
  rintro _ ⟨_,n,rfl⟩
  exact roundTrip_iff.mp (output_limit X hd n).round

theorem bounds (hd : Term.dom X.1 = Term.tw) : Remaining.At (matrix X) := by
  have hn := (TrioCofPsi.lim_of_dom _ (allNil_of_state X) hd).1
  exact (closed X hd).bounds (hit X hn) (nonempty X hn)

#print axioms closed
#print axioms bounds
end Ytosk.Inverse.Index
