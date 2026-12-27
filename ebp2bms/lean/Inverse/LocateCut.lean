import Inverse.LocateTerm

/-! # A successful endpoint and a certified interval suffice for the whole prefix search -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
variable {c : Cursor} {U : Cut}
open BMRank (rank)

theorem inside_rank (U : Cut) (D : trio.State) : U.Inside D ↔ rank D ≤ rank U.last := by
  refine ⟨BMRank.le,fun h => ?_⟩
  rcases h.eq_or_lt with he|he
  · rw [Common.injective he];exact .refl
  exact (BMRank.rank_lt_iff.mp he).to_reflTransGen

def Scope (U : Cut) (c : Cursor) :=
  (c.top ≠ SRO ∧ ¬ TRIO.seqlex U.last.1 c.top) ∨ Visit (compareTerm (evaluate U.last.1)) c U.last.1

theorem Scope.pivot (h : Scope U c) (hc : c.Valid) :
    U.Inside ⟨c.pivot,hc.pivot_std⟩ ∨
      (TRIO.seqlex U.last.1 c.pivot ∧ evaluate U.last.1 < evaluate c.pivot ∧
        Visit (compareTerm (evaluate U.last.1)) c.left U.last.1) := by
  by_cases hh : TRIO.seqlex U.last.1 c.pivot
  · right
    rcases h with ⟨hn,hl⟩|h
    · exact (hl (TRIO.seqlex_trans hh (hc.pivot_lt hn))).elim
    generalize he : U.last.1 = Q at h hh
    cases h with
    | here => exact (seqlex_irrefl _ hh).elim
    | left hx hl hv =>
      refine ⟨hh,?_,hv⟩
      rw [compareTerm] at hx
      split at hx
      · contradiction
      rename_i hn
      split at hx
      · contradiction
      exact (le_of_not_gt (by assumption : ¬ evaluate c.pivot < evaluate Q)).lt_of_ne (Ne.symm hn)
    | right _ hv =>
      have hl := (hv.spec hc.right.1).2.2.1
      rw [hc.right.2] at hl
      exact (seqlex_irrefl _ (TRIO.seqlex_trans hh hl)).elim
  exact .inl ((inside_rank _ _).mpr (Criterion.lex_le hh))

theorem Scope.right (h : Scope U c) (hc : c.Valid) (hl : TRIO.seqlex c.pivot U.last.1) :
    Scope U c.right := by
  rcases h with h|h
  · exact .inl h
  generalize he : U.last.1 = Q at h hl
  cases h with
  | here => exact (seqlex_irrefl _ hl).elim
  | left _ hh hv =>
    have hm : TRIO.seqlex _ c.pivot := (hv.spec (hc.left hh)).2.2.2 hc.pivot_std.2
    exact (seqlex_irrefl _ (TRIO.seqlex_trans hl hm)).elim
  | right _ hv => right;rwa [he]

theorem visit_inside {c : Cursor} (hd : U.Inside D) (hc : c.Valid) (h : Between c D.1) (hg : Scope U c) :
    Visit (compareTerm (evaluate D.1)) c D.1 := by
  let P : trio.State := ⟨c.pivot,hc.pivot_std⟩
  rcases TRIO.seqlex_total c.pivot D.1 with he|hl|hl
  · rw [← he];exact .here (by simp [compareTerm])
  · have hp : rank P < rank D := Peel.lex.mpr hl
    have hx := U.smaller hd (BMRank.rank_lt_iff.mp hp) (evaluate_val D.2.1 D.2.2)
      (evaluate_val P.2.1 P.2.2)
    have hu := hp.trans_le (BMRank.le hd)
    have hb := h.right hc hl
    apply Visit.right
    · exact show compareTerm (evaluate D.1) P.1 = _ by rw [compareTerm,if_neg hx.ne,if_pos hx]
    exact visit_inside hd hc.right.1 hb (hg.right hc (Peel.lex.mp hu))
  obtain ⟨hu,hb⟩ := h.left hc D.2 hl
  have hp : rank D < rank P := Peel.lex.mpr hl
  have hh : evaluate D.1 < evaluate c.pivot ∧ Scope U c.left := by
    rcases hg.pivot hc with hv|⟨_,hx,hh⟩
    · exact ⟨U.smaller hv (BMRank.rank_lt_iff.mp hp) (evaluate_val P.2.1 P.2.2)
        (evaluate_val D.2.1 D.2.2),.inl ⟨P.2.2,Criterion.not_lex (BMRank.le hv)⟩⟩
    exact ⟨(U.upper hd).trans_lt hx,.inr hh⟩
  exact .left (by rw [compareTerm,if_neg hh.1.ne',if_neg hh.1.not_gt]) hu
    (visit_inside hd (hc.left hu) hb hh.2)
termination_by c.cost D.1.length
decreasing_by
  · exact hc.right_cost (hb.room hc.right.1 D.2)
  exact hc.left_cost hu (h.room hc D.2).le


def roundTrip (M : Mat) : Bool :=
  isOT (evaluate M) && decide (locate (compareTerm (evaluate M)) (budget M.length) = some M)

theorem roundTrip_iff : roundTrip D.1 = true ↔ ∃ a, Hit a D := by
  rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
  constructor
  · rintro ⟨ho,ht⟩
    let a := stateOf (evaluate D.1) ho (val_lt_Om1 (evaluate_val D.2.1 D.2.2))
    have he : readTerm a.1 = evaluate D.1 := read_write _
    exact ⟨a,by rw [Hit,he];exact ht⟩
  rintro ⟨a,h⟩
  rw [val_unique (evaluate_val D.2.1 D.2.2) h.sound]
  exact ⟨(read_ot _).mpr a.2.1,h⟩

theorem descent_iff : Desc3 ↔ ∀ M, accepts M = true → roundTrip M = true := by
  rw [← onto_iff]
  exact ⟨fun h M hm => (roundTrip_iff (D := ⟨_,accepts_iff.mp hm⟩)).mpr (h _),
    fun h D => roundTrip_iff.mp (h _ (accepts_iff.mpr D.2))⟩

def Endpoint (U : Cut) := roundTrip U.last.1 = true

theorem Endpoint.down (h : Endpoint U) (hd : U.Inside D) : roundTrip D.1 = true := by
  have hv := (U.good _ hd).1
  rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded,found_iff]
  refine ⟨hv,?_⟩
  by_cases hn : D.1 = []
  · left;rw [hn];simp [compareTerm]
  have he : evaluate D.1 ≠ z := by
    intro he
    have hl : Val D.1 z := he ▸ evaluate_val D.2.1 D.2.2
    exact not_lt_z _ (U.smaller hd (reach_empty D ⟨[],Interval.standard (Interval.high_step 0)⟩ hn rfl) hl val_nil)
  have hx : compareTerm (evaluate D.1) [] = .lt := by
    change (if z = evaluate D.1 then Ordering.eq else if z < evaluate D.1 then .lt else .gt) = _
    rw [if_neg he.symm,if_pos ((z_le _).lt_of_ne he.symm)]
  refine .inr ⟨hx,visit_inside hd Cursor.initial (.start hn) (.inr ?_)⟩
  rw [Endpoint,roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded,found_iff] at h
  rcases h.2 with ⟨_,hz⟩|⟨_,ht⟩
  · have hu := U.upper hd
    rw [hz] at hu
    exact (he (hu.antisymm (z_le _))).elim
  exact ht

theorem Endpoint.hit (h : Endpoint U) (a : U.terms.State) :
    Hit a.1 (U.convert a).1 := by
  obtain ⟨b,hb⟩ := roundTrip_iff.mp (h.down (U.convert a).2)
  have he : b = a.1 := Subtype.ext (read_inj (val_unique hb.sound (U.sound a)))
  exact he ▸ hb

theorem Endpoint.agrees (h : Endpoint U) (a : U.terms.State) :
    run a.1.1 (budget (U.convert a).1.1.length) = some (U.convert a).1.1 :=
  run_iff.mp (h.hit a)

theorem Endpoint.iff_run (h : Endpoint U) (ha : U.Below a) :
    Hit a D ↔ U.run? a.1 = some D.1 := by
  let b : U.terms.State := ⟨a,ha⟩
  have hb : U.run? a.1 = some (U.convert b).1.1 := U.run_spec b
  rw [hb,Option.some.injEq]
  have ht := h.hit b
  exact ⟨fun hg => congrArg Subtype.val (ht.unique hg),fun he => (show (U.convert b).1 = D from Subtype.ext he) ▸ ht⟩

theorem Endpoint.rank (h : Endpoint U) (ha : U.Below a) (hd : Hit a D) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) = Term.val a.1 :=
  U.rank_of_run ((h.iff_run ha).mp hd)

#print axioms Endpoint.rank
#print axioms descent_iff
end Ytosk.Inverse.Locate
