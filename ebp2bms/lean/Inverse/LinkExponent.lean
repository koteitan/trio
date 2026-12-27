import Inverse.LinkShift

/-! # A last exponent of the form c+1 -/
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


def Split (α : Term) := α.dom = Term.t1 ∧ dropLastT α ≠ .nil

theorem drop_eq (h : α.dom = Term.t1) : dropLastT α = α.fs .nil := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    cases t with
    | nil =>
      have hb : b = .nil := by
        by_contra he
        rw [Term.dom] at h
        split_ifs at h <;> simp_all [Term.t1,Term.psi,Term.tw]
      subst b
      rw [Term.dom] at h
      have ha : a = .nil := by
        by_contra he
        split_ifs at h <;> simp_all [Term.t1,Term.psi,Term.tw]
      subst a;rw [Term.fs];rfl
    | cons c d u =>
      rw [dropLastT,if_neg (by simp),Term.fs,ih h]

theorem shorter (h : AllNil α) (ho : α.OT) (hs : Split α) :
    let K := digits (peelOne (dropLastT α))
    Placed 0 K ∧ unit K = psi z (readTerm (α.fs .nil)) z := by
  have h₁ := allNil_dropLastT' _ h
  have h₂ : (dropLastT α).OT := by
    rw [drop_eq hs.1]
    exact Term.OTFS_thm _ _ ho (by rw [hs.1];decide) (by decide)
  have hh := body h₁ h₂ hs.2
  rw [← drop_eq hs.1];exact hh

theorem snip (h : AllNil α) (hs : Split α) (j : Nat) :
    tailBlock j (digits (peelOne α)) =
    tailBlock j (digits (peelOne (dropLastT α))) ++ [(j*2+2,j+1,1)] := by
  rw [tailBlock,tailBlock,← layout (j*2+1),← layout (j*2+1),
    mulUnits_peel_snoc _ _ (Band.last_one h hs.1) hs.2,ofL,List.map_append]
  rfl

theorem rep (α : Term) (k : Nat) :
    readTerm (Term.repeatPrin .nil α k) = mulT (psi z (readTerm α) z) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Term.repeatPrin,readTerm,ih];rfl

theorem read_last (h : AllNil α) (ho : α.OT) (hs : Split α)
    (j r n k : Nat) (ha : isOT a = true)
    (hv : isOT (F 0 (add a (psi z (readTerm α) z))) = true) (hl : add a (psi z (readTerm α) z) < E0) :
    ∃ N, (∀ P, expand (P ++ topAt (.cons .nil α .nil) j r n) (k+1) = P ++ N) ∧
      Twin N j a (add a (psi z (readTerm α) z)) (tower (add a (psi z (readTerm α) z))
        (Om (add a (readTerm (Term.fs (.cons .nil α .nil) (Term.numeral (k+1)))))) n) := by
  have hn : α ≠ .nil := by rintro rfl;exact hs.2 rfl
  obtain ⟨hd,he⟩ := body h ho hn
  obtain ⟨hk,hf⟩ := shorter h ho hs
  have hh : unit (digits (peelOne (dropLastT α))) < unit (digits (peelOne α)) := by
    rw [he,hf]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(read_lt _ _).mpr
      (Term.fs_lt (by rw [hs.1];decide))⟩)
  rw [← he] at hv hl
  have hr := read hd hk hh ha hv hl j n k
  rw [he,Layers.base,hf,← rep,← Term.fs_psi_of_one_numeral hs.1] at hr
  refine ⟨_,?_,hr⟩
  intro P
  have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil α .nil)) =
      block j (digits (peelOne α)) := by
    rw [addUnits_last _ _ _ _ _ _ hn,part_eq,tailBlock,← layout (j*2+1)];rfl
  rw [topAt,hm,auState,if_neg (mt beq_iff_eq.mp hn),auState,lastExp,if_pos (by simp)]
  dsimp only
  rw [show j*2+2-1 = j*2+1 by omega,body_col,
    Nat.add_sub_cancel,← show tailBlock j (digits (peelOne α)) = (j*2+1,j+1,1)::band (j*2+2) (j+1) (digits (peelOne α)) from rfl,snip h hs]
  simpa only [chunk,List.append_assoc] using expand_chunk P hd.1 hk.1 j n (k+1)


theorem all_last {t : Term} (h : AllOne t) : lastExp t = .nil := by
  induction t with
  | nil => rfl
  | cons a b t _ _ ih =>
    rw [lastExp]
    split
    · exact h.1
    exact ih h.2

theorem not_plain (h : AllNil α) (ho : α.OT) (hm : lastExp α ≠ .nil) :
    α.dom = Term.tw ∧ ∀ d r j, (auState d r false j α).2.2.1 = false := by
  induction α with
  | nil => exact (hm rfl).elim
  | cons a b t _ _ ih =>
    have hz := (zeros h ho).1
    have hb : b ≠ .nil := by
      intro he
      have hu := hz he
      subst b
      apply hm
      rw [lastExp]
      split
      · rfl
      exact all_last hu
    constructor
    · cases t with
      | nil =>
        rcases Term.dom_eq_one_or_tw _ (Term.OT_snd ho)
            (Term.lt_trans (small h.2.1) te0_lt_tW) hb with hd|hd
        · exact Term.dom_psi_of_one hd
        exact Term.dom_psi_of_tw hd
      | cons => exact (ih h.2.2 (Term.OT_tail ho) hm).1
    intro d r i
    rw [auState,if_neg (mt beq_iff_eq.mp hb)]
    cases t with
    | nil => rfl
    | cons => exact (ih h.2.2 (Term.OT_tail ho) hm).2 _ _ _

def Linked (α : Term) := (lastExp α).dom = Term.t1

theorem Linked.nonzero (h : Linked α) : lastExp α ≠ .nil := by
  intro e
  unfold Linked at h
  rw [e] at h;contradiction

theorem one_of_short (h : AllNil α) (hs : α.dom = Term.t1) (he : dropLastT α = .nil) :
    α = Term.t1 := by
  have ht := Band.last_one h hs
  cases α with
  | nil => contradiction
  | cons a b t =>
    obtain ⟨rfl,_⟩ := h
    cases t with
    | nil =>
      cases b with
      | nil => rfl
      | cons => contradiction
    | cons => rw [dropLastT,if_neg (by simp)] at he;contradiction

theorem read_units (h : AllNil α) (ho : α.OT) (hs : Linked α) (n k : Nat) :
    ∀ j r a, isOT a = true → isOT (F 0 (add a (readTerm α))) = true → add a (readTerm α) < E0 →
      ∃ N, (∀ P, expand (P ++ topAt α j r n) (k+1) = P ++ N) ∧
        Twin N j a (add a (readTerm α)) (tower (add a (readTerm α))
          (Om (add a (readTerm (α.fs (Term.numeral (k+1)))))) n) := by
  induction α with
  | nil => exact (hs.nonzero rfl).elim
  | cons a b t _ _ ih =>
    intro j r a' ha hv hl
    have hm : lastExp (.cons a b t) ≠ .nil := hs.nonzero
    have hall := h
    obtain ⟨rfl,hb,ht⟩ := h
    cases t with
    | nil =>
      change b.dom = Term.t1 at hs
      by_cases he : dropLastT b = .nil
      · obtain rfl := one_of_short hb hs he
        exact Shifted.read_omega j r n k ha hv hl
      exact read_last hb (Term.OT_snd ho) ⟨hs,he⟩ j r n k ha hv hl
    | cons c d u =>
      have hn : b ≠ .nil := by
        intro he
        have he' := (zeros hall ho).1 he
        subst b
        have ht' := (not_plain hall ho hm).2 (j*2) r (j+1)
        rw [auState,if_pos (by simp)] at ht'
        exact (Bool.noConfusion ((stay he' (j*2) (j*2+1) (j+2)).symm.trans ht'))
      obtain ⟨hd,he⟩ := body hb (Term.OT_snd ho) hn
      have hu := (read_ot _).mpr ho
      have hf := (read_ot _).mpr (Term.OTFS_thm _ (Term.numeral (k+1)) ho (by
        rw [(not_plain hall ho hm).1];exact Term.numeral_lt_tw _) (Term.OT_numeral _))
      rw [Term.fs] at hf ⊢
      obtain ⟨N,he',hh⟩ := ih ht (Term.OT_tail ho) hs (j+1) (j*2+1) (add a' (unit (digits (peelOne b))))
        (isOT_add ha (single hd).1) (by rwa [he,combine hu]) (by rwa [he,combine hu])
      have hh' := hh.cons hd
      rw [he,combine hu,combine hf] at hh'
      refine ⟨_,?_,hh'⟩
      intro P
      have hx : topAt (.cons .nil b (.cons c d u)) j r n =
          block j (digits (peelOne b)) ++ topAt (.cons c d u) (j+1) (j*2+1) n := by
        rw [topAt,topAt,auState,if_neg (mt beq_iff_eq.mp hn),lastExp,if_neg (by simp),
          addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append]
        have hq : List.map (fun l : List Nat => (l[0]?.getD 0,l[1]?.getD 0,l[2]?.getD 0))
            ([j*2,j,0]::bodyU b (j*2+1) (j+1)) = block j (digits (peelOne b)) := by
          rw [part_eq,← show ofL (bodyU b (j*2+1) (j+1)) = tailBlock j (digits (peelOne b)) from
            body_col b (j*2+1) (j+1)]
          rfl
        rw [show (j+1)*2 = j*2+2 by omega]
        simp only [ofL,List.append_assoc]
        exact congrArg (fun z => z ++ _) hq
      rw [hx,← List.append_assoc,he',List.append_assoc]


#print axioms read_units
end LinkCell
end Ytosk.Inverse.Index
