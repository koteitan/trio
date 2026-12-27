import Inverse.LinkExponent

/-! # The positive basic sequence when the last exponent is a successor -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace LinkCell
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}

theorem Linked.info (h : Linked X.1) :
    X.1 ≠ .nil ∧ Term.dom X.1 = Term.tw ∧ sZ X.1 = false := by
  have hm : lastExp X.1 ≠ .nil := h.nonzero
  have hd := not_plain (allNil_of_state X) X.2.1 hm
  exact ⟨fun e => hm (by rw [e];rfl),hd.1,hd.2 0 0 1⟩

theorem top_eq (hn : X.1 ≠ .nil) (hz : sZ X.1 = false) (n : Nat) :
    (Band.state X n).1 = topAt X.1 0 0 n := by
  have app (A B : List (List Nat)) : ofL (A ++ B) = ofL A ++ ofL B := List.map_append
  change Extension.translate _ = _
  rw [Extension.on_member,TrioSucc.towerMatrix_lim_succ hn hz,app,app,ladder_eq]
  rfl

theorem Linked.roots (h : Linked X.1) (n k : Nat) :
    Stack.Roots (expand (Band.state X n).1 (k+1))
      (readTerm (exbOT.step (member X (n+1)) (k+1)).1) := by
  obtain ⟨hn,hd,hz⟩ := h.info
  obtain ⟨N,he,ht⟩ := read_units (allNil_of_state X) X.2.1 h n k 0 0 z rfl
    (by rw [add_z_left];exact (read_ot _).mpr (trioSource X).2.1)
    (by rw [add_z_left];exact (read_lt _ _).mpr X.2.2)
  specialize he []
  simp only [add_z_left,List.nil_append,← top_eq hn hz n] at he ht
  have ho := (read_ot _).mpr (exbOT.step (member X (n+1)) (k+1)).2.1
  rw [Band.actual hd] at ho ⊢
  subst N
  apply ht.roots (.exp _ (Band.state X n).2.1)
  refine ⟨ho,?_⟩
  cases n <;> exact z_lt_psi _ _ _

theorem Linked.value (h : Linked X.1) (n k : Nat) :
    evaluate (expand (Band.state X n).1 (k+1)) =
      readTerm (exbOT.step (member X (n+1)) (k+1)).1 := by
  have hs := (trio.step (Band.state X n) (k+1)).2
  exact (h.roots n k).value hs.1 hs.2

theorem fs_inc (h : AllNil α) (hs : (lastExp α).dom = Term.t1) :
    StrictMono (fun k => readTerm (α.fs (Term.numeral k))) := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    obtain ⟨rfl,hb,ht⟩ := h
    cases t with
    | nil =>
      intro i j hij
      simp only [Term.fs_psi_of_one_numeral (show b.dom = Term.t1 from hs),rep]
      exact strictMono_nat_of_lt_succ (mulT_lt_succ ⟨_,_,rfl⟩) hij
    | cons =>
      intro i j hij
      simp only [Term.fs,readTerm]
      exact psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,ih ht hs hij⟩))

theorem strict (hd : Term.dom X.1 = Term.tw) (hs : (lastExp X.1).dom = Term.t1) (n : Nat) :
    StrictMono (fun k => readTerm (exbOT.step (member X (n+1)) k).1) := by
  intro i j hij
  simp only [Band.actual hd]
  exact midway_lt _ _ (fs_inc (allNil_of_state X) hs hij)


structure Aligned (X : exbE0.State) (n : Nat) : Prop where
  inc : StrictMono (fun k => readTerm (exbOT.step (member X (n+1)) k).1)
  value : ∀ k, evaluate (expand (Band.state X n).1 (k+1)) =
      readTerm (exbOT.step (member X (n+1)) (k+1)).1

theorem Linked.aligned (h : Linked X.1) (n : Nat) : Aligned X n :=
  ⟨strict h.info.2.1 h n,h.value n⟩

namespace Aligned
variable (h : Aligned X n)
include h
theorem match_step (k : Nat) :
    Val (ofL ((bmsAllL 2).step (Extension.raw _ (member_dom X (n+1))) k).1)
      (readTerm (exbOT.step (member X (n+1)) (k+1)).1) := by
  rw [Extension.raw,embed,← expand_bridge (Extension.output _ (member_dom X (n+1))).2.1]
  change Val (ofL (toL (expand (Band.state X n).1 (k+1)))) _
  rw [ofL_toL,← h.value k]
  have hs := (trio.step (Band.state X n) (k+1)).2
  exact evaluate_val hs.1 hs.2

theorem no_match (k : Nat) :
    ¬Val (ofL ((bmsAllL 2).step (Extension.raw _ (member_dom X (n+1))) k).1)
      (readTerm (exbOT.step (member X (n+1)) k).1) :=
  fun hv => (h.inc (Nat.lt_succ_self k)).ne (val_unique hv (h.match_step k))



open BMRank (rank)
open Extension (EqualRank)
open Relation

omit h in
theorem ne : (member X (n+1)).1 ≠ .nil := by
  rw [Extension.member_eq];intro h; cases h

omit h in
theorem nonempty : (Band.state X n).1 ≠ [] := by
  intro e
  have hh : live (Band.state X n).1 := Extension.member_live X n
  rw [e] at hh
  exact hh rfl

theorem bounds : Remaining.At (Band.state X n).1 := by
  let a := member X (n+1)
  have ha : a.1 ≠ .nil := ne
  have hd : Hit a (Band.state X n) := Extension.member_hit X _
  have he := OmegaTower.hit_eval hd
  have hot := (read_ot _).mpr a.2.1
  have hn : readTerm a.1 ≠ z := by
    intro e
    apply ha
    rw [← write_read a.1,e];rfl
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

  have ht := (read_le _ _).mpr hp
  rw [read_write] at ht
  let j := max n (k+1)
  refine ⟨j+1,by unfold j;omega,?_⟩
  rw [h.value j]
  exact ⟨ht.trans (h.inc (show n < j+1 by unfold j;omega)).le,
    (source_reach _ _).mp (.single ⟨ha,j+1,rfl⟩)⟩

theorem rank_at
    (hc : ∀ i, ∃ k > i, BMRank.Correct (trio.step (Band.state X n) (k+1))) :
    EqualRank _ (member_dom X (n+1)) := by
  have hh (i : Nat) : ∃ k > i, rank (trio.step (Band.state X n) (k+1)) =
      IsWellFounded.rank exbOT.Rel (exbOT.step (member X (n+1)) (k+1)) := by
    obtain ⟨k,hk,_,he⟩ := hc i
    refine ⟨k,hk,?_⟩
    rw [he,Term.rank_exbOT_eq_val]
    change BMRank.value (evaluate (expand (Band.state X n).1 (k+1))) = _
    rw [h.value,BMRank.value,write_read]
  have hn : (Band.state X n).1 ≠ [] := nonempty
  have hr (k : Nat) : rank (trio.step (Band.state X n) k) < rank (Band.state X n) :=
    BMRank.decrease ⟨hn,k,rfl⟩
  rw [EqualRank,Extension.raw,embed,← bm4_rank]
  change rank (Band.state X n) = Rewrite.rank Term.exbOT_wf (member X (n+1))
  rw [Rewrite.rank_def]
  apply le_antisymm
  · rw [BMRank.eqn _ hn]
    refine Ordinal.iSup_le ?_
    intro i
    obtain ⟨k,hk,he⟩ := hh i
    have hu := BMRank.le (expansion_reach (Band.state X n) (by omega : i ≤ k+1))
    rw [he] at hu
    refine Order.succ_le_of_lt (hu.trans_lt (IsWellFounded.rank_lt_of_rel ?_))
    refine ⟨?_,k+1,rfl⟩
    change (member X (n+1)).1 ≠ .nil
    exact ne
  rw [IsWellFounded.rank_eq]
  refine Ordinal.iSup_le ?_
  rintro ⟨_,_,i,rfl⟩
  obtain ⟨k,hk,he⟩ := hh i
  have hl := rank_lt_of_transGen ((source_reach _ _).mpr (h.inc (by omega : i < k+1)))
  rw [← he] at hl
  exact Order.succ_le_of_lt (hl.trans (hr _))


end Aligned

#print axioms Linked.aligned
#print axioms Aligned.match_step
#print axioms Aligned.no_match
#print axioms Aligned.bounds
#print axioms Aligned.rank_at
end LinkCell
end Ytosk.Inverse.Index
