import Inverse.LinkOmega

/-! # Reading any number of shifted omega cells -/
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
def topAt (α : Term) (j r n : Nat) :=
  let v := auState (j*2) r false (j+1) α
  ofL (addUnits (j*2) r false (j+1) α) ++ rail v.1 (v.2.2.2-1) (n+1) ++
    ofL (bodyU (lastExp α) (v.1-1) (v.2.2.2-1))

namespace Shifted
open OmegaTower (View view cell)
local notation "cells" => OmegaTower.runs
variable {t : Nat} {ρ : Valn}

def argAt (a : T) (n k : Nat) := tower (add a wT) (Om (add a (natT (k+1)))) n
def peak (a : T) (n k : Nat) := psi (add a wT) (argAt a n k) z

theorem lt_add (a : T) : a < add a one := by
  simpa only [show natT 0 = z from rfl,add_z_right] using Ytosk.add_lt_add_left a (z_lt_psi z z z)

theorem lt_omega (a : T) (k : Nat) : add a (natT (k+1)) < add a wT :=
  Ytosk.add_lt_add_left a (Deep.idx_lt k)

theorem shift (a : T) : add (add a one) wT = add a wT := by
  rw [add_assoc',show add one wT = wT from rfl]

theorem shift_arg (a : T) (n k : Nat) : argAt (add a one) n k = argAt a n (k+1) := by
  rw [argAt,argAt,shift,add_assoc',show add one (natT (k+1)) = natT (k+1+1) by
    change add (psi z z z) (psi z z _) = _
    rw [add_psi_psi,if_neg (lt_irrefl' _)]
    rfl]

theorem valid (ha : isOT a = true) (ho : isOT (F 0 (add a wT)) = true) (hl : add a wT < E0)
    (n k : Nat) : Gap (add a wT) (argAt a n k) :=
  (gap ho hl (isOT_add ha (isOT_natT _)) ((z_le a).trans_lt (by
    simpa only [show natT 0 = z from rfl,add_z_right] using Ytosk.add_lt_add_left a (Strip.mono (Nat.succ_pos k))))
    (lt_omega a k)).iterate (psi_lt_psi.mpr (.inl (lt_omega a k))) _

theorem read (he : M = P ++ cells d r n (k+1)) (hc : Cons M ρ)
    (hv : ρ.v P.length = a) (ha : isOT a = true)
    (ho : isOT (F 0 (add a wT)) = true) (hl : add a wT < E0) :
    ρ.o P.length = psi a (peak a n k) z := by
  induction k generalizing d r P a with
  | zero =>
    rw [OmegaTower.runs_next,show cells (d+1) (r+1) n 0 = [] from rfl,List.append_nil] at he
    have v := view (M := M) (P := P) (Q := []) (d := d) (r := r) (n := n)
      (by simpa using he) (by simp)
    have ht := v.track.len
    have hh : (P ++ cell d r n).length = M.length := congrArg List.length he.symm
    have hk := v.kids (by intros;omega)
    rw [if_neg (by omega)] at hk
    have hg := valid ha ho hl n 0
    have ht' : isOT (peak a n 0) = true := (isOT_psi_iff.mp hg.ot).2.1
    have hu : cnt M ρ P.length (P.length+1) = peak a n 0 := count v hc hv ha (by intros;omega) ht'
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_singleton,hu,sumN_single ht']
    exact sf_ot (hg.valid ha)
  | succ k ih =>

    let A := P ++ cell d r n
    let R := cells (d+1) (r+1) n (k+1)
    rw [OmegaTower.runs_next,← List.append_assoc] at he
    change M = A ++ R at he
    have h0 : col R 0 = (d+1,r+1,0) := by unfold R;rw [OmegaTower.runs_next];rfl
    have h1 : col R 1 = (d+2,r+2,1) := by unfold R;rw [OmegaTower.runs_next];rfl
    have ht : A.length+1 < M.length := by rw [he,show (A ++ R).length = A.length + R.length from List.length_append];simp [R,OmegaTower.runs_next,cell]
    have hh : col M A.length = (d+1,r+1,0) := by rw [he];exact (Blocks.col_right A R 0).trans h0
    have hs : entry M 0 (A.length+1) = d+2 := by rw [he,Blocks.ent_right];exact e0_of_col h1
    have v : View M P.length d r n A.length := view he (fun _ => e0_of_col h0)
    have hm := v.track.len
    have hk := v.kids (by
      intro i hi hl
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
      rw [he,show (A ++ R).length = A.length + R.length from List.length_append] at hl
      rw [he,Blocks.ent_right]
      exact OmegaTower.high (by omega) (Nat.lt_of_add_lt_add_left hl))
    rw [if_pos (by omega)] at hk

    have hg := valid ha ho hl n 0
    have hb := valid ha ho hl n (k+1)
    have ht' : isOT (peak a n 0) = true := (isOT_psi_iff.mp hg.ot).2.1
    have hu : cnt M ρ P.length (P.length+1) = peak a n 0 :=
      count v hc hv ha (fun _ => e2_of_col hh) ht'
    have hx := ih he (after v hc hv ha ht hh hs) (isOT_add ha isOT_one) (by rwa [shift]) (by rwa [shift])
    rw [peak,shift,shift_arg] at hx
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_cons,List.map_singleton,
      hu,Lift.clean (e2_of_col hh),hx,← List.singleton_append,sumN_snoc,sumN_single ht',
      sf_ot (isOT_add ht' (hb.valid (isOT_add ha isOT_one)))]
    refine merge ha (isOT_add ha isOT_one) (lt_add _) (lt_omega a 0) hg hb ?_
    exact tower_rise (psi_lt_psi.mpr (.inl (Ytosk.add_lt_add_left a (Strip.mono (by omega : 1 < k+1+1))))) _

theorem read_omega (j r n k : Nat) (ha : isOT a = true)
    (ho : isOT (F 0 (add a wT)) = true) (hl : add a wT < E0) :
    ∃ N, (∀ P, expand (P ++ topAt Term.tw j r n) (k+1) = P ++ N) ∧
      Twin N j a (add a wT) (tower (add a wT)
        (Om (add a (readTerm (Term.fs Term.tw (Term.numeral (k+1)))))) n) := by
  have he : readTerm (Term.fs Term.tw (Term.numeral (k+1))) = natT (k+1) := by
    rw [Term.fs_psi_of_one_numeral (b := Term.t1) (by decide)]
    have e : Term.fs Term.t1 .nil = .nil := by rw [Term.fs]; rfl
    rw [e]
    rw [← Witness.read_num (k+1)]
    rfl
  rw [he]
  refine ⟨cells (j*2) j n (k+1),?_,?_,?_,?_,OmegaTower.high,
    (lt_add _).trans (lt_omega a 0),?_⟩
  · intro P
    have ht : topAt Term.tw j r n = cell (j*2) j n ++ [(j*2+1,j+1,1)] := by
      rw [topAt,auState,if_neg (by decide),auState]
      dsimp only
      rw [show j*2+2-1 = j*2+1 by omega]
      rfl
    rw [ht,← List.append_assoc,expand_cells]
  · simp [OmegaTower.runs_next,cell]
  · rw [OmegaTower.runs_next];rfl
  · exact ⟨1,by rw [OmegaTower.runs_next];rfl⟩
  intro P N ρ e hc hv _ _
  exact read e hc hv ha ho hl

#print axioms read_omega
end LinkCell.Shifted
end Ytosk.Inverse.Index

