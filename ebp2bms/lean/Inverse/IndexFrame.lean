import Inverse.IndexMixed

/-! # A limit index expressed by successive nonempty add units -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {k : Nat} {K : List (Mat × T)}

theorem Twin.mixed (hd : Placed 0 L) (hk : Placed 0 K) (a : T) (j n : Nat) :
    Twin (block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j K) j a
      (add a (unit L)) (tower (add a (unit L)) (Om (add a (unit K))) n) := by
  refine ⟨by simp [part_eq,tailBlock],by rw [part_eq];rfl,⟨1,by rw [part_eq];rfl⟩,
    ?_,unit_gt hd a,?_⟩
  · intro i hi hi'
    rw [List.length_append,List.length_append] at hi'
    by_cases hv : i < (block j L ++ rail (j*2+2) (j+1) (n+1)).length
    · rw [← entry_take _ _ hv,List.take_left,show j*2+2 = (j+1)*2 by omega]
      apply (rise_rail hd j n a).later hi
      rwa [show (j+1)*2 = j*2+2 by omega]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hv)
    rw [Blocks.ent_right]
    rw [List.length_append,tailBlock,List.length_cons] at hi'
    cases k with
    | zero => exact Nat.lt_succ_self _
    | succ k => exact Nat.lt_of_succ_lt (band_min (by omega : k < (band (j*2+2) (j+1) K).length))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc,← List.append_assoc] at he
  obtain ⟨r,t,hu⟩ := make_mixed he hd.1 hk.1 hc
  exact hu.value hc hv ha hd hk rfl rfl hg

inductive Frame : Mat → Nat → T → T → Nat → Nat → Mat → Prop
  | last {L : List (Mat × T)} (j : Nat) (a : T) (hd : Placed 0 L) :
      Frame (block j L) j a (add a (unit L)) (j*2+2) (j+1) (tailBlock j L)
  | cons {M Q : Mat} {j d k : Nat} {L : List (Mat × T)} {a s : T} (hd : Placed 0 L) (h : Frame M (j+1) (add a (unit L)) s d k Q) :
      Frame (block j L ++ M) j a s d k Q

theorem Frame.end_col (h : Frame M j a s d k Q) :
    ∃ A r, M = A ++ Q ∧ d = r+1 ∧ 0 < r ∧ 0 < Q.length ∧ col Q 0 = (r,k,1) ∧
      ∀ i, 0 < i → i < Q.length → r < entry Q 0 i := by
  induction h with
  | last j a hd =>
    refine ⟨[(j*2,j,0)],j*2+1,part_eq,rfl,by omega,by simp [tailBlock],rfl,?_⟩
    rintro (_|i) hi hl
    · omega
    exact band_min (Nat.lt_of_succ_lt_succ hl)
  | cons _ _ ih =>
    obtain ⟨A,r,he,h⟩ := ih
    rw [he,← List.append_assoc];exact ⟨_,r,rfl,h⟩

theorem Frame.partial (h : Frame M j a s d k Q) (ha : isOT a = true)
    (hi : 0 < i) (hl : i < Q.length) (n : Nat) :
    ∃ x, z < x ∧ x < s ∧ isOT x = true ∧
      Twin (M ++ rail d k (n+1) ++ Q.take i) j a s (tower s (Om x) n) := by
  induction h with
  | last j a hd =>
    obtain ⟨K,he,hk,hh⟩ := tail_part hd hi hl
    rw [he]
    exact ⟨_,(z_le _).trans_lt (unit_gt hk a),Ytosk.add_lt_add_left _ hh,
      isOT_add ha (single hk).1,Twin.mixed hd hk a j n⟩
  | cons hd _ ih =>
    obtain ⟨x,hx,hx',ho,hh⟩ := ih (isOT_add ha (single hd).1) hl
    exact ⟨_,hx,hx',ho,by simpa only [List.append_assoc] using hh.cons hd⟩

end Ytosk.Inverse.Index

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


open TrioSucc (lastExp)

theorem frames (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, (auState (j*2) r false (j+1) α).2.2.1 = false →
      Frame (ofL (addUnits (j*2) r false (j+1) α)) j a (add a (readTerm α))
        (auState (j*2) r false (j+1) α).1 ((auState (j*2) r false (j+1) α).2.2.2-1)
        (ofL (bodyU (lastExp α) ((auState (j*2) r false (j+1) α).1-1)
          ((auState (j*2) r false (j+1) α).2.2.2-1))) := by
  induction α with
  | nil => contradiction
  | cons x b t _ _ ih =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    intro j r a hs
    have hu := (read_ot _).mpr ho
    have hot := (read_ot t).mp (isOT_psi_iff.mp hu).2.2.1
    by_cases hn : b = .nil
    · subst b
      exact (Bool.noConfusion ((stay (hz.1 rfl) (j*2) (j*2+1) (j+2)).symm.trans hs))
    obtain ⟨hd,he⟩ := body hb ((read_ot b).mp (isOT_psi_iff.mp hu).2.1) hn

    have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil b t)) =
        block j (digits (peelOne b)) ++ ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) t) := by
      rw [addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append]
      congr 1
      · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
        rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega]
        rfl
      rw [show (j+1)*2 = j*2+2 by omega];rfl
    have he' : auState (j*2) r false (j+1) (.cons .nil b t) =
        auState ((j+1)*2) (j*2+1) false (j+2) t := by
      rw [auState,if_neg (mt beq_iff_eq.mp hn),show (j+1)*2 = j*2+2 by omega]
    rw [he'] at hs ⊢
    rw [hm]
    by_cases hnil : t = .nil
    · subst t
      have hh := Frame.last j a hd
      rw [he] at hh
      rw [show ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) .nil) = [] from rfl,List.append_nil]
      rw [lastExp,if_pos (by simp),body_col,auState]
      dsimp only
      rw [show (j+1)*2 = j*2+2 by omega,show j*2+2-1 = j*2+1 by omega]
      exact hh
    have hf := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b)))) hs
    have hh := Frame.cons hd hf
    rw [he,combine hu] at hh
    rw [lastExp,if_neg (mt beq_iff_eq.mp hnil)]
    exact hh



def replayTag (Y : exbE0.State) :=
  ofL (bodyU (lastExp Y.1) (sR Y.1-1) (sI Y.1-1))

theorem frame (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false) :
    Frame (matrix Y) 0 z (readTerm Y.1) (sR Y.1) (sI Y.1-1) (replayTag Y) := by
  simpa only [add_z_left] using frames (allNil_of_state Y) Y.2.1 hn 0 0 z hz

theorem tag_lt (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (hi : 0 < i) (hl : i < (replayTag Y).length) (n : Nat)
    (hs : Principal.standard (matrix Y ++ rail (sR Y.1) (sI Y.1-1) (n+1) ++ (replayTag Y).take i)) :
    evaluate (matrix Y ++ rail (sR Y.1) (sI Y.1-1) (n+1) ++ (replayTag Y).take i)
      < term (readTerm Y.1) (n+1) := by
  obtain ⟨x,hx,hh,ho,ht⟩ := (frame Y hn hz).partial rfl hi hl n
  have hg := gap (s := readTerm Y.1) ((read_ot _).mpr (trioSource Y).2.1)
    ((read_lt _ _).mpr Y.2.2) ho hx hh
  rw [(ht.roots hs.1 (hg.iterate (psi_lt_psi.mpr (.inl hh)) n)).value hs.1 hs.2]
  exact (mid_lt hh _).2

#print axioms tag_lt
end Ytosk.Inverse.Index

