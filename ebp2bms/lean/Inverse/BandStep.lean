import Inverse.LocateSteps
import Inverse.BandSearch

/-! # Locating actual positive steps inside a repeated marker -/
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


theorem longer (k : Nat) (hn : α ≠ .nil) :
    ∀ d t j, (auState d t false (j+1) α).2.2.1 = false → TrioStd.ZT α →
      let v := auState d t false (j+1) α
      let Q := bodyU (lastExp α) (v.1-1) (v.2.2.2-1)
      1 < Q.length → (addUnits d t false (j+1) α).length <
        (addUnits d t false (j+1) (exT k α)).length + Q.length := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    intro d r j hs hz
    by_cases hb : b = .nil
    · subst b
      rw [auState,if_pos (by simp)] at hs
      exact (Bool.noConfusion ((stay (hz.1 rfl) d (d+1) (j+2)).symm.trans hs))
    rw [auState,if_neg (mt beq_iff_eq.mp hb)] at hs ⊢
    by_cases ht : t = .nil
    · subst t
      rw [lastExp,if_pos (by simp),auState,exT_last _ _ _ hb,addUnits_last _ _ _ _ _ _ hb]
      dsimp only
      rw [show d+2-1=d+1 by omega,show j+1+1-1=j+1 by omega]
      intro hh
      have hg : 1 < (addUnits d r false (j+1)
          (if lastOne b then repT (dropLastT b) (k+1) else .cons a (exT k b) .nil)).length := by
        split
        · rename_i hu
          have hn : dropLastT b ≠ .nil := by
            intro he
            rw [bodyU,peelOne_of_dropLast_nil hu he] at hh
            exact (lt_irrefl 1 hh)
          rw [repT,addUnits,if_neg (mt beq_iff_eq.mp hn)]
          simp [bodyU]
        rename_i hu
        rw [addUnits_last _ _ _ _ _ _ (exT_ne_nil _ hb (by simpa using hu))]
        simp
      simp only [bodyU,List.length_cons] at hg ⊢
      omega
    have hi := ih ht (d+2) (d+1) (j+1) hs hz.2
    rw [lastExp,if_neg (mt beq_iff_eq.mp ht),exT,if_neg (mt beq_iff_eq.mp ht),
      addUnits,if_neg (mt beq_iff_eq.mp hb),addUnits,if_neg (mt beq_iff_eq.mp hb)]
    simp only [List.length_append,List.length_cons]
    intro hh
    specialize hi hh
    omega

theorem Inside.dom (h : Inside X) : Term.dom X.1 = Term.tw := by
  have hd := Locate.Fan.dom_limit ((read_ot _).mpr X.2.1)
    ((read_lt _ _).mpr (Term.lt_trans X.2.2 te0_lt_tW)) (frame X h.nonzero h.limit).limit
  rwa [write_read] at hd

theorem Inside.long (h : Inside X) (he : matrix X = P ++ replayTag X) (k : Nat) :
    P.length < (matrix (exbE0.step X k)).length := by
  have hh : 1 < (replayTag X).length := by
    obtain ⟨_,_,_,_,_,hl,hc,_⟩ := (frame X h.nonzero h.limit).end_col
    have hi := h.digit
    unfold internal at hi
    by_contra! ht
    rw [show (replayTag X).length-1 = 0 by omega,e2_of_col hc] at hi;contradiction
  have hl := congrArg List.length he
  rw [List.length_append] at hl
  suffices (matrix X).length < (matrix (exbE0.step X k)).length + (replayTag X).length by omega
  simp only [matrix,replayTag,ofL,List.length_map] at hh ⊢
  rw [← exT_eq_step]
  exact longer k h.nonzero 0 0 0 h.limit (zeros (allNil_of_state X) X.2.1) hh

theorem tower_step (h : Term.dom α = Term.tw) (k i : Nat) :
    (towerT α (i+1)).dom = Term.tw ∧
    readTerm ((towerT α (i+1)).fs (Term.numeral k)) =
      tower (readTerm α) (Om (readTerm (α.fs (Term.numeral k)))) i := by
  induction i with
  | zero =>
    have hn : α.dom ≠ .nil := by rw [h];decide
    have hs : α.dom ≠ Term.t1 := by rw [h];decide
    change Term.dom (.cons α .nil .nil) = _ ∧ readTerm (Term.fs (.cons α .nil .nil) _) = _
    rw [Term.dom_psi_nil_of_lim hn hs,Term.fs_psi_nil_of_lim hn hs,h];exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [towerT,Term.psi,Term.dom_psi_of_tw ih.1,Term.fs_psi_of_tw ih.1,Term.psi,readTerm,ih.2]
    exact ⟨rfl,rfl⟩

theorem actual (hd : Term.dom X.1 = Term.tw) (n k : Nat) :
    readTerm (exbOT.step (member X (n+1)) k).1 =
      midway (readTerm X.1) (readTerm (X.1.fs (Term.numeral k))) n := by
  have h := tower_step hd k (n+1)
  change readTerm (Term.fs (member X (n+1)).1 (Term.idx (member X (n+1)).1 k)) = _
  rw [Extension.member_eq,Term.psi,Term.idx,Term.dom_psi_of_tw h.1,
    if_neg (by decide),Term.fs_psi_of_tw h.1,Term.psi,readTerm,h.2]
  rfl


def width (X : exbE0.State) (n k : Nat) :=
  (state X n).1.length - (matrix X).length + (matrix (exbE0.step X k)).length

def positive (X : exbE0.State) (n k : Nat) : trio.State :=
  ⟨(expand (state X n).1 (k+2)).take (width X n k),Sibling.take (trio.step (state X n) (k+2)).2⟩

theorem Inside.positive_hit (h : Inside X) (n k : Nat) :
    Hit (exbOT.step (member X (n+1)) (k+1)) (positive X n k) := by
  have hf := h.found n (k+2) (width X n k)
  suffices evaluate (positive X n k).1 = readTerm (exbOT.step (member X (n+1)) (k+1)).1 by
    rw [Hit,← this];exact hf
  obtain ⟨A,B,ha,_,he,ht,hp⟩ := h.along n (k+2)
  have hl := h.long ha k
  let i := (matrix (exbE0.step X k)).length - A.length
  have hi : 0 < i := by unfold i;omega
  have hn : A.length+i = (matrix (exbE0.step X k)).length := by unfold i;omega
  obtain ⟨L,hL⟩ := reverse_step X h.dom k
  have hlen := congrArg List.length (he.symm.trans hL.symm)
  simp only [List.length_append] at hlen
  obtain ⟨x,hx,hr,_⟩ := hp.parts i hi (by omega)
  have h₁ : matrix (exbE0.step X k) = A ++ B.take i := by
    calc
      _ = (A ++ B).take (A.length+i) := by rw [hn,← he,← hL,List.take_left]
      _ = _ := by rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hne : (exbE0.step X k).1 ≠ .nil := by
    intro e
    rw [matrix,e] at hl
    exact Nat.not_lt_zero _ hl
  have heq : x = readTerm (exbE0.step X k).1 := by
    have hv := eval (exbE0.step X k) hne
    rw [h₁,hx] at hv
    change F 0 x = F 0 (readTerm (exbE0.step X k).1) at hv
    exact (show StrictMono (F 0) from fun _ _ => F_lt 0).injective hv
  have hw : width X n k = (rowEnd X n).length + i := by
    have hu : (state X n).1 = rowEnd X n ++ replayTag X := h.eq _
    unfold width
    rw [hu,List.length_append]
    have hq : A.length ≤ (rowEnd X n).length := by simp [rowEnd,ha]
    have hh := congrArg List.length ha
    rw [List.length_append] at hh
    omega
  have hv : (positive X n k).1 = rowEnd X n ++ B.take i := by
    change (expand _ _).take _ = _
    rw [ht,hw,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  rw [← hv] at hr
  rw [hr.value (positive _ _ _).2.1 (positive _ _ _).2.2,heq,actual h.dom]
  change midway _ (readTerm (X.1.fs (X.1.idx (k+1)))) _ = _
  rw [Term.idx,h.dom,if_neg (by decide)]

#print axioms Inside.positive_hit
end Band
end Ytosk.Inverse.Index
