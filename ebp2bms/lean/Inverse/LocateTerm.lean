import Inverse.LocateMatrix

/-! # Unconditional order and reachability on the domain of successful prefix searches -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
variable {x y : T}

def compareTerm (x : T) : Test := fun M =>
  if evaluate M = x then .eq else if evaluate M < x then .lt else .gt

def run (a : Term) (fuel : Nat) := locate (compareTerm (readTerm a)) fuel
def Hit (a : exbOT.State) (D : trio.State) := Found (compareTerm (readTerm a.1)) D.1

theorem run_iff : Hit a D ↔ run a.1 (budget D.1.length) = some D.1 := found_bounded

theorem sound (h : run a.1 n = some M) : standard M ∧ Val M (readTerm a.1) := by
  obtain ⟨hs,he⟩ := Found.spec (f := compareTerm (readTerm a.1)) (M := M) ⟨n,h⟩
  have hx : evaluate M = readTerm a.1 := by
    unfold compareTerm at he
    split at he
    · assumption
    split at he <;> contradiction
  exact ⟨hs,hx ▸ evaluate_val hs.1 hs.2⟩

theorem Hit.sound (h : Hit a D) : Val D.1 (readTerm a.1) :=
  (Locate.sound (a := a) (run_iff.mp h)).2

theorem Hit.unique (h : Hit a D) (hh : Hit a E) : D = E := Subtype.ext (Found.unique h hh)

theorem Hit.inj (h : Hit a D) (hh : Hit b D) : a = b :=
  Subtype.ext (read_inj (val_unique h.sound hh.sound))

theorem separated (h : x < y) : Separated (compareTerm x) (compareTerm y) := by
  intro Q
  by_cases hl : x < evaluate Q
  · left;rw [compareTerm,if_neg hl.ne',if_neg hl.not_gt]
  have he := (le_of_not_gt hl).trans_lt h
  right;rw [compareTerm,if_neg he.ne,if_pos he]

theorem Hit.mono (h : Hit a D) (hh : Hit b E) (hl : readTerm a.1 < readTerm b.1) :
    TRIO.seqlex D.1 E.1 := Found.order h (separated hl) hh

theorem Hit.lex (h : Hit a D) (hh : Hit b E) :
    TRIO.seqlex D.1 E.1 ↔ readTerm a.1 < readTerm b.1 := by
  refine ⟨fun he => ?_,h.mono hh⟩
  rcases lt_trichotomy (readTerm a.1) (readTerm b.1) with hl|he'|hl
  · exact hl
  · have hx : a = b := Subtype.ext (read_inj he')
    subst b;rw [h.unique hh] at he
    exact (seqlex_irrefl _ he).elim
  exact (seqlex_irrefl _ (TRIO.seqlex_trans he (hh.mono h hl))).elim

theorem Hit.reach (h : Hit a D) (hh : Hit b E) :
    TransGen trio.Rel D E ↔ TransGen exbOT.Rel a b := by
  rw [← BMRank.rank_lt_iff,Peel.lex,h.lex hh,source_reach]

theorem Hit.step (h : Hit a D) (hh : Hit b E) (he : exbOT.Rel a b) :
    TransGen (bmsAllL 2).Rel (embed D) (embed E) := by
  have hr := (h.reach hh).mpr (.single he)
  have hg := embed_reach hr.to_reflTransGen
  rcases reflTransGen_iff_eq_or_transGen.mp hg with he|he
  · have hx := embed_injective he
    exact (BMRank.lt hr).ne (congrArg BMRank.rank hx.symm) |>.elim
  exact he

theorem Hit.compare_rank (h : Hit a D) (hh : Hit b E) :
    Rewrite.rank (bmsAllL_wf 2) (embed D) < Rewrite.rank (bmsAllL_wf 2) (embed E) ↔
      Term.val a.1 < Term.val b.1 := by
  unfold embed
  rw [← bm4_rank,← bm4_rank]
  change BMRank.rank D < BMRank.rank E ↔ _
  rw [Peel.lex,h.lex hh,read_lt]
  exact ⟨Term.val_lt_val a.2.1 b.2.1,Term.lt_of_val_lt_OT a.2.1 b.2.1⟩

theorem compares_of_desc (hd : Desc3) (hv : Val D.1 x) : Compares (compareTerm x) D.1 := by
  intro M hm
  have hu := evaluate_val hm.1 hm.2
  refine ⟨fun he => ?_,fun hl => ?_,fun hl => ?_⟩
  · rw [he,compareTerm,if_pos (val_unique (evaluate_val D.2.1 D.2.2) hv)]
  · have h := value_strict (B := ⟨M,hm⟩) hd hv hu hl
    rw [compareTerm,if_neg h.ne,if_pos h]
  have h := value_strict (A := ⟨M,hm⟩) hd hu hv hl
  rw [compareTerm,if_neg h.ne',if_neg h.not_gt]

theorem hit_iff (hd : Desc3) : Hit a D ↔ Val D.1 (readTerm a.1) :=
  ⟨Hit.sound,fun h => finds D.2 (compares_of_desc hd h)⟩

def Onto : Prop := ∀ D : trio.State, ∃ a, Hit a D
def Total : Prop := ∀ a : exbOT.State, ∃ D, Hit a D

theorem onto_iff : Onto ↔ Desc3 := by
  constructor
  · intro h M n hs hn he
    let A : trio.State := ⟨M,hs,hn⟩
    obtain ⟨a,ha⟩ := h A
    obtain ⟨b,hb⟩ := h (trio.step A n)
    exact ⟨_,_,ha.sound,hb.sound,(read_ot _).mpr a.2.1,(hb.lex ha).mp
      (Peel.lex.mp (BMRank.decrease ⟨he,n,rfl⟩))⟩
  intro hd A
  obtain ⟨a,ha⟩ := lookup_onto hd A
  exact ⟨a,(hit_iff hd).mpr (lookup_sound ha)⟩

theorem total_iff (hd : Desc3) : Total ↔ EvalCof := by
  rw [evalCof_iff_total hd]
  exact forall_congr' fun a => exists_congr fun D => (hit_iff hd).trans (lookup_iff hd a D).symm

theorem complete_iff : Complete ↔ Onto ∧ Total := by
  rw [Complete,rank_inverse_iff,onto_iff]
  exact and_congr_right fun hd => (total_iff hd).symm

#print axioms Hit.step
#print axioms Hit.reach
#print axioms Hit.compare_rank
#print axioms complete_iff
end Ytosk.Inverse.Locate
