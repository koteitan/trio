import Inverse.BandStep

/-! # The zeroth step of a limit exponent is read by truncation -/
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

namespace Band
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}


theorem last_one (h : AllNil α) (hd : α.dom = Term.t1) : lastOne α = true := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    obtain ⟨rfl,hb,ht⟩ := h
    cases t with
    | nil =>
      cases b with
      | nil => rfl
      | cons =>
        rw [Term.dom] at hd
        split_ifs at hd <;> simp_all [Term.t1,Term.tw,Term.psi]
    | cons => exact ih ht hd

theorem inside_limit (h : AllNil α) (ho : α.OT) (hn : α ≠ .nil)
    (hi : internal (ofL (bodyU α d r))) : α.dom = Term.tw := by
  rcases Term.dom_eq_one_or_tw _ ho (Term.lt_trans (small h) te0_lt_tW) hn with hd|hd
  · have hh := last_one h hd
    by_cases he : dropLastT α = .nil
    · rw [bodyU,peelOne_of_dropLast_nil hh he] at hi
      exact (by simp [internal,ofL,mulUnits,entry,List.getD_eq_getElem?_getD] at hi)
    rw [bodyU,mulUnits_peel_snoc _ _ hh he,← List.cons_append,ofL,List.map_append,internal] at hi
    let A := ofL ([d,r,1]::mulUnits d r (peelOne (dropLastT α)))
    change entry (A ++ [(d+1,r,1)]) 2 ((A ++ [(d+1,r,1)]).length-1) = 0 at hi
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hi
    have hc : col (A ++ [(d+1,r,1)]) A.length = (d+1,r,1) := Blocks.col_right _ _ 0
    rw [e2_of_col hc] at hi;contradiction
  exact hd

theorem pre {β : Type} (A : List β) {B C : List β} (h : B <+: C) : A ++ B <+: A ++ C := by
  obtain ⟨L,rfl⟩ := h
  exact ⟨L,List.append_assoc _ _ _⟩

theorem pre_cons {β : Type} (a : β) {B C : List β} (h : B <+: C) : a::B <+: a::C := pre [a] h

theorem zero_prefix (h : AllNil α) (ho : α.OT) :
    AllNil (α.fs .nil) ∧ (∀ d, unread d (α.fs .nil) <+: unread d α) ∧
    ∀ d r, mulUnits d r (α.fs .nil) <+: mulUnits d r α := by
  induction α with
  | nil => rw [Term.fs];simp [AllNil]
  | cons a b t _ ihb iht =>
    obtain ⟨rfl,hb,ht⟩ := h
    cases t with
    | cons c d u =>
      obtain ⟨ha,h₁,h₂⟩ := iht ht (Term.OT_tail ho)
      rw [Term.fs]
      refine ⟨⟨rfl,hb,ha⟩,?_,?_⟩
      · intro i
        rw [unread_cons,unread_cons]
        exact pre_cons _ (pre _ (h₁ i))
      intro i j
      rw [mulUnits,mulUnits]
      exact pre _ (h₂ i j)
    | nil =>
      by_cases hbn : b = .nil
      · subst b
        rw [Term.fs];simp [AllNil,mulUnits]
      rcases Term.dom_eq_one_or_tw _ (Term.OT_snd ho) (Term.lt_trans (small hb) te0_lt_tW) hbn with hd|hd
      · rw [show Term.fs (.cons .nil b .nil) .nil = .nil from Term.fs_psi_of_one_numeral hd 0]
        exact ⟨trivial,fun _ => List.nil_prefix,fun _ _ => List.nil_prefix⟩
      obtain ⟨ha,h₁,_⟩ := ihb hb (Term.OT_snd ho)
      rw [Term.fs_psi_of_tw hd,Term.psi]
      refine ⟨⟨rfl,ha,trivial⟩,?_,?_⟩
      · intro i
        rw [unread_cons,unread_cons,unread_nil,List.append_nil,List.append_nil]
        exact pre_cons _ (h₁ _)
      intro i j
      rw [mulUnits,mulUnits,mulUnits,mulUnits,List.append_nil,List.append_nil]
      exact pre_cons _ ((h₁ _).map _)

theorem body_prefix (h : AllNil α) (ho : α.OT) (hd : α.dom = Term.tw) (d r : Nat) :
    bodyU (α.fs .nil) d r <+: bodyU α d r := by
  obtain ⟨hn,hl⟩ := lim_of_dom _ h hd
  obtain ⟨R,he⟩ := mulUnits_prefix d r (α.fs .nil)
  rw [bodyU,bodyU,peelOne_of_not_lastOne hn hl]
  exact pre_cons _ (List.IsPrefix.trans ⟨R,he.symm⟩ ((zero_prefix h ho).2.2 _ _))


theorem rise_twin (h : Rise M (j*2) j a s x) : Twin M j a s x :=
  ⟨h.len,h.root,h.next,fun hi hl => h.later hi hl,h.lt,h.value⟩

def trim (b : Term) (d r : Nat) :=
  if b.fs .nil = .nil then [] else ofL (bodyU (b.fs .nil) d r)

theorem trimmed (h : AllNil α) (ho : α.OT) (hn : α ≠ .nil) (n : Nat) :
    ∀ j r a, (auState (j*2) r false (j+1) α).2.2.1 = false →
      let v := auState (j*2) r false (j+1) α
      let Q := ofL (bodyU (lastExp α) (v.1-1) (v.2.2.2-1))
      let R := trim (lastExp α) (v.1-1) (v.2.2.2-1)
      internal Q → R <+: Q ∧
        Twin (ofL (addUnits (j*2) r false (j+1) α) ++ rail v.1 (v.2.2.2-1) (n+1) ++ R)
          j a (add a (readTerm α)) (tower (add a (readTerm α)) (Om (add a (readTerm (α.fs .nil)))) n) := by
  induction α with
  | nil => contradiction
  | cons x b t _ _ ih =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    intro j r a hs
    have hu := (read_ot _).mpr ho
    have hot := (read_ot t).mp (isOT_psi_iff.mp hu).2.2.1
    by_cases hbn : b = .nil
    · subst b
      exact (Bool.noConfusion ((stay (hz.1 rfl) (j*2) (j*2+1) (j+2)).symm.trans hs))
    obtain ⟨hd,he⟩ := body hb ((read_ot b).mp (isOT_psi_iff.mp hu).2.1) hbn

    have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil b t)) =
        block j (digits (peelOne b)) ++ ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) t) := by
      rw [addUnits,if_neg (mt beq_iff_eq.mp hbn),ofL,List.map_append]
      congr 1
      · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
        rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega]
        rfl
      rw [show (j+1)*2 = j*2+2 by omega];rfl
    have he' : auState (j*2) r false (j+1) (.cons .nil b t) =
        auState ((j+1)*2) (j*2+1) false (j+2) t := by
      rw [auState,if_neg (mt beq_iff_eq.mp hbn),show (j+1)*2 = j*2+2 by omega]
    rw [he'] at hs ⊢
    rw [hm]
    dsimp only
    intro hi
    by_cases hnil : t = .nil
    · subst t
      rw [lastExp,if_pos (by simp),auState] at hi ⊢
      dsimp only at hi ⊢
      have hob := Term.OT_snd ho
      have hlim := inside_limit hb hob hbn hi
      rw [show ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) .nil) = [] from rfl,List.append_nil,
        Term.fs_psi_of_tw hlim,Term.psi,readTerm,readTerm,readTerm,← he,trim]
      split
      · rename_i hu
        rw [List.append_nil,hu,readTerm]
        exact ⟨List.nil_prefix,rise_twin (rise_rail hd j n a)⟩
      rename_i hu
      have hb' := (zero_prefix hb hob).1
      have ho' := Term.OTFS_thm _ .nil hob (by rw [hlim];decide) (by decide)
      obtain ⟨hk,he'⟩ := body hb' ho' hu
      refine ⟨(body_prefix hb hob hlim _ _).map _,?_⟩
      rw [show (j+1)*2 = j*2+2 by omega,show j*2+2-1 = j*2+1 by omega,show j+2-1=j+1 by omega,body_col,show readTerm .nil = z from rfl,← he']
      exact Twin.mixed hd hk a j n
    cases t with
    | nil => contradiction
    | cons c d u =>
      rw [lastExp,if_neg (by simp)] at hi ⊢
      obtain ⟨hp,hh⟩ := ih ht hot hnil (j+1) (j*2+1) (add a (unit (digits (peelOne b)))) hs hi
      have hu' := (read_ot _).mpr (Term.OTFS_thm _ .nil ho
        (by
          have hne : Term.dom (.cons .nil b (.cons c d u)) ≠ .nil := by
            rcases Term.dom_eq_one_or_tw _ ho (Term.lt_trans (small ⟨rfl,hb,ht⟩) te0_lt_tW)
              (by simp) with h|h <;> rw [h] <;> decide
          cases hh : Term.dom (.cons .nil b (.cons c d u)) with
          | nil => exact (hne hh).elim
          | cons => exact Term.nil_lt_cons _ _ _) (by decide))
      rw [Term.fs] at hu' ⊢
      have hg := hh.cons hd
      rw [he,combine hu,combine hu'] at hg
      exact ⟨hp,by simpa only [List.append_assoc] using hg⟩


def first (X : exbE0.State) (n : Nat) := rowEnd X n ++ trim (lastExp X.1) (sR X.1-1) (sI X.1-1)

theorem Inside.first_hit (h : Inside X) (n : Nat) : ∃ D, D.1 = first X n ∧
    Hit (exbOT.step (member X (n+1)) 0) D := by
  obtain ⟨hp,ht⟩ := trimmed (allNil_of_state X) X.2.1 h.nonzero n 0 0 z h.limit h.digit
  simp only [add_z_left] at ht
  have hf : first X n <+: (state X n).1 := by rw [h.eq];exact pre _ hp
  obtain ⟨R,he⟩ := hf
  have hs : Principal.standard (first X n) := by
    have hv := (state X n).2
    rw [← he] at hv
    simpa only [List.take_left] using Sibling.take (i := (first X n).length) hv
  let D : trio.State := ⟨first X n,hs⟩
  have ho := (read_ot _).mpr (exbOT.step (member X (n+1)) 0).2.1
  rw [actual h.dom] at ho
  have hr : Stack.Roots (first X n) (midway (readTerm X.1) (readTerm (X.1.fs .nil)) n) := by
    apply ht.roots hs.1
    refine ⟨ho,?_⟩
    cases n <;> exact z_lt_psi _ _ _
  have hv : Found (compareTerm (evaluate (state X n).1)) (state X n).1 :=
    OmegaTower.hit_found (Extension.member_hit X _)
  have hh := hv.before (h.top_line n) (first X n).length
  rw [← he,List.take_left,hr.value hs.1 hs.2] at hh
  refine ⟨D,rfl,?_⟩
  rw [Hit,actual h.dom]
  exact hh

theorem Inside.closed (h : Inside X) (n : Nat) : Locate.Closed (member X (n+1)) (state X n) := by
  constructor
  · rintro _ ⟨_,k,rfl⟩
    cases k with
    | zero =>
      obtain ⟨D,_,hh⟩ := h.first_hit n
      exact ⟨D,hh⟩
    | succ k => exact ⟨_,h.positive_hit n k⟩
  rintro _ ⟨_,k,rfl⟩
  exact h.hit n k

#print axioms Inside.first_hit
#print axioms Inside.closed
end Band
end Ytosk.Inverse.Index
