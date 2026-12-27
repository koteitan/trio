import Inverse.IndexDigits

/-! # Decoding the complete list of add units -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}

open TrioStd (AllOne)
open TrioCofPsi (psiOmega)

theorem combine (ho : isOT (psi z a b) = true) (s : T) :
    add (add s (psi z a z)) b = add s (psi z a b) := by
  rw [add_assoc',add_eq_app_of_last (isOT_head ho) (isOT_psi_iff.mp ho).2.2.2.1];rfl

theorem plain (h : AllNil α) (ho : Term.OT α) (ht : AllOne α) :
    ∀ d j r a, Reads ((d,j,0)::ofL (addUnits r d true (j+1) (.cons .nil .nil α))) d j a
      (add a (psi z z (readTerm α))) := by
  induction α with
  | nil => exact fun d j _ a => pair d j a
  | cons x y t _ _ ih =>
    obtain ⟨rfl,_,hh⟩ := h
    obtain ⟨rfl,ht⟩ := ht
    intro d j r a
    have hu := (read_ot _).mpr ho
    have hw := ih hh ((read_ot _).mp (isOT_psi_iff.mp hu).2.2.1) ht (d+1) (j+1) r (add a one)
    have hc := Reads.plain (a := a) hw
    have he : add (add a one) (psi z z (readTerm t)) =
        add a (psi z z (readTerm (.cons .nil .nil t))) := by
      apply combine
      exact isOT_psi_iff.mpr ⟨rfl,rfl,hu,le_rfl,by simp [comps]⟩
    rw [he] at hc
    exact hc

theorem read_units (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, Reads (ofL (addUnits (j*2) r false (j+1) α)) (j*2) j a (add a (readTerm α)) := by
  induction α with
  | nil => contradiction
  | cons x b t _ _ ih =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    intro j r a
    have hu := (read_ot _).mpr ho
    have hot := (read_ot t).mp (isOT_psi_iff.mp hu).2.2.1
    by_cases hn : b = .nil
    · subst b
      exact plain ht hot (hz.1 rfl) (j*2) j (j*2) a
    obtain ⟨hd,he⟩ := body hb ((read_ot b).mp (isOT_psi_iff.mp hu).2.1) hn
    have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil b t)) =
        block j (digits (peelOne b)) ++ ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) t) := by
      rw [addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append]
      congr 1
      · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
        rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega]
        rfl
      rw [show (j+1)*2 = j*2+2 by omega];rfl
    rw [hm]
    by_cases hnil : t = .nil
    · subst t
      have hh := alone hd j a
      rw [he] at hh
      rw [show ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) .nil) = [] from rfl,List.append_nil]
      exact hh
    have hf := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b))))
    have hh := Reads.block_cons hf hd
    rw [he,combine hu] at hh
    exact hh

theorem read (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    Reads (ofL (omegaIndexMatrix α)) 0 0 z (readTerm α) := by
  simpa only [add_z_left] using read_units h ho hn 0 0 z

theorem Reads.roots (h : Reads M 0 0 z s) (hs : Std M) (ho : isOT (Markers.F 0 s) = true) :
    Stack.Roots M (Markers.F 0 s) := by
  have ha : Atomic M := ⟨List.length_pos_iff.mp (Nat.zero_lt_of_lt h.len),fun _ hi hl => h.later hi hl⟩
  apply Stack.Roots.atom ⟨ho,_,_,rfl⟩
  intro P ρ r hc _
  have hv : ρ.v P.length = z := by
    have he : col (P++M) P.length = (0,0,0) := (Blocks.col_right P M 0).trans h.root
    rw [(hc _ (by simp;have := h.len;omega : P.length < (P++M).length)).2,vRhs,if_pos (e1_of_col he)]
  rw [ha.roots_eq hs,List.map_singleton,Nat.add_zero,h.value (P := P) rfl hc hv rfl ho]
  rfl

#print axioms read
end Ytosk.Inverse.Index
