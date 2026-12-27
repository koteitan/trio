import Inverse.IndexReplaySearch
import Inverse.OmegaDomain

/-! # Agreement of the two executable inverses on the entire extended domain -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Locate
variable (Y : exbE0.State)


theorem replay_hit (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) : Found (compareTerm (readTerm (exbOT.step (trioSource X) (n+1)).1))
      (ofL (towerMatrix Y.1 (n+1))) := by
  obtain ⟨A,r,ha,hd,hr,ht,h₀,hh⟩ := (frame Y hn hz).end_col
  have hv := (twin_roots X Y he hn hz n).value (replay_standard X Y he hn hz n).1
    (replay_standard X Y he hn hz n).2
  have hm : ofL (towerMatrix Y.1 (n+1)) =
      matrix Y ++ rail (sR Y.1) (sI Y.1-1) (n+1) ++ replayTag Y := by
    have app (A B : List (List Nat)) : ofL (A ++ B) = ofL A ++ ofL B := List.map_append
    rw [TrioSucc.towerMatrix_lim_succ hn hz,app,app,ladder_eq];rfl
  rw [hm,step_value X Y he,hd] at hv ⊢
  refine replay_search ha hr h₀ ht hh ?_ ?_ ?_ hv ?_
  · rw [← hd,← shape_row X Y he hn hz];exact row_trace X Y he hn hz _
  · rw [← hd,← shape_row X Y he hn hz,← step_value X Y he]
    exact (sandwich X Y he hn hz n).2
  · rw [← hd]
    exact fun _ hi _ hl => cap_above X Y he hn hz hi hl
  rw [← hd]
  exact fun _ hi hl => tag_lt Y hn hz hi hl n

#print axioms replay_hit
end Ytosk.Inverse.Index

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


open Locate

theorem member_hit (n : Nat) : Hit (member X n) (output _ (member_dom X n)) := by
  cases n with
  | zero => rw [out_zero,member_zero];exact original_hit _
  | succ n =>
    by_cases hn : X.1 = .nil
    · exact (finite X (by rw [hn];decide) _).2
    change Found _ (translate (member X (n+1)).1)
    rw [on_member]
    cases hz : sZ X.1 with
    | false => exact replay_hit (next X) X rfl hn hz _
    | true =>
      rw [TrioSucc.towerMatrix_pz hn hz,← show (next X).1 = X.1.addT Term.t1 from rfl,← mapped]
      exact double_hit (next X) X rfl hn hz _

theorem search (ha : Domain a) : Hit a (output a ha) := by
  have hh := ha
  rcases hh with ⟨n,rfl⟩|⟨X,n,rfl⟩
  · exact (below ha (Term.le_iff_lt_or_eq.mpr (.inl (num_member _ _ _)))).2
  exact member_hit _ _

theorem convert_run (h : convert? α = some M) :
    Locate.run α (budget M.length) = some M := by
  obtain ⟨a,ha,rfl,rfl⟩ := convert_iff.mp h
  exact Locate.run_iff.mp (search ha)

theorem source_closed : Locate.Closed (trioSource X) (output _ (source X)) := by
  by_cases hn : X.1 = .nil
  · obtain rfl : X = zero := Subtype.ext hn
    exact closed_below _ (by rw [member_eq];decide)
  constructor
  · intro b hr
    exact ⟨_,search (domain_iff.mpr (.inr ⟨_,⟨_,X.2.1,X.2.2,rfl⟩,hr⟩))⟩
  rw [show output _ (source X) = state X from Subtype.ext (agrees X hn)]
  rintro _ ⟨_,n,rfl⟩;exact step_hit X hn _

#print axioms search
#print axioms convert_run
#print axioms source_closed
end Ytosk.Inverse.Index.Extension

