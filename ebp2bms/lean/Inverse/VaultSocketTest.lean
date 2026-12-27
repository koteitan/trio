import Inverse.VaultSocketRead

/-! # Recognizing root diagonals with arbitrary fixed side branches -/
namespace Ytosk.Inverse.Socket
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

namespace Path
variable {a b c s u v t w : T} {π : Nat → Bool}

def spine (M : Mat) (i : Nat) :=
  (List.range M.length).all fun j => decide (i < j → entry M 0 i < entry M 0 j)

def terms (M P : Mat) :=
  match evaluate M, evaluate P with
  | psi z b z, psi z u z =>
      isOT (psi z b z) && decide (cof b = Cof.big z) &&
      isOT (psi z u z) && lt u b && route M P.length (psi z u z) (spine M)
  | _, _ => false

def accepts (M P : Mat) (d : Nat) :=
  decide (M = P ++ [(d+1,1,0)]) && decide (par M 1 P.length = some 0) &&
    (List.range P.length).all (fun i => decide (0 < i → 0 < entry P 0 i)) &&
    terms M P

def found (M : Mat) :=
  let p := M.length-1
  accepts M (M.take p) (entry M 0 p - 1)

theorem sound (h : accepts E.1 P d = true) : Remaining.At E.1 := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨he,hp⟩,ha⟩,ht⟩ := h
  have hd : Incline.Projection.Diag P E d := ⟨he,hp⟩
  have hat : Atomic P := ⟨List.length_pos_iff.mp (par_lt _ _ _ _ hp),fun i hi hl => ha i hl hi⟩
  unfold terms at ht
  split at ht
  · rename_i b u hb hu
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨ho,hc⟩,hs⟩,hl⟩,hr⟩ := ht
    exact covers hd hat (Seed.make hb hu ho hc hs hl) (z_lt_psi _ _ _) hr
  contradiction

theorem found_sound (h : found E.1 = true) : Remaining.At E.1 :=
  sound h

#print axioms found_sound
end Path
end Ytosk.Inverse.Socket

