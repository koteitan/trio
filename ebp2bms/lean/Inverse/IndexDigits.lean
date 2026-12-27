import Inverse.IndexPrimitive
import Inverse.IndexBlock
import Googology.Trans.ExBuchholz.BMS.Trio.TrioCofPsi

/-! # Identification of the primitive digits and the leading one -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}

open Groups (Placed arg)
open TrioStd (AllOne)

theorem zeros (h : AllNil α) (ho : Term.OT α) : TrioStd.ZT α :=
  (TrioCofPsi.trioStdL_omegaIndexMatrix' ⟨α,ho,small h⟩).1

theorem finite (h : AllOne α) : isFiniteT α = true := by
  induction α with
  | nil => rfl
  | cons a b t _ _ ih => simp [isFiniteT,h.1,ih h.2]

theorem drop (h : AllNil α) (hf : isFiniteT α = true) (hn : α ≠ .nil) :
    α = .cons .nil .nil (dropLastT α) := by
  induction α with
  | nil => contradiction
  | cons a b t _ _ ih =>
    obtain ⟨rfl,_,ht⟩ := h
    simp [isFiniteT] at hf
    obtain ⟨rfl,hf⟩ := hf
    cases t with
    | nil => rfl
    | cons =>
      simpa [dropLastT] using ih ht hf (by simp)

theorem peel (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    AllNil (peelOne α) ∧ readTerm (peelOne α) = sub (readTerm α) one := by
  rw [peelOne]
  split
  · rename_i hf
    have he := drop h hf hn
    have h' := h
    rw [he] at h'
    refine ⟨h'.2.2,?_⟩
    conv_rhs => rw [he,readTerm,readTerm]
    rw [show one = psi z z z by rfl,sub,if_neg (by decide : ¬ lt (psi z z z) (psi z z z) = true)]
    cases readTerm (dropLastT α) <;> rfl
  rename_i hf
  refine ⟨h,?_⟩
  cases α with
  | nil => contradiction
  | cons a b t =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    have hi : b ≠ .nil := by
      intro e
      exact hf (finite ⟨e,hz.1 e⟩)
    have hh : one < psi z (readTerm b) z := by
      apply psi_lt_psi.mpr
      exact .inr (.inl ⟨rfl,by cases b with
        | nil => contradiction
        | cons => exact z_lt_psi _ _ _⟩)
    rw [readTerm,readTerm,show one = psi z z z by rfl,sub,
      if_pos (show lt (psi z z z) (psi z (readTerm b) z) = true from hh)]

def digits : Term → List (Mat × T)
  | .nil => []
  | .cons _ b t => (primitive (unread 0 b),readTerm b)::digits t

theorem layout (d j : Nat) (α : Term) :
    ofL (mulUnits d j α) = Groups.band (d+1) j (digits α) := by
  induction α with
  | nil => rfl
  | cons a b t _ _ ih =>
    have he : ofL (prSS (d+2) b) = TRIO.shiftr01 (d+1+1) 0 (primitive (unread 0 b)) := by
      simp [ofL,prSS,TRIO.shiftr01,primitive,Function.comp_def,List.map_map,
        List.getD_eq_getElem?_getD,Nat.add_comm];intros;omega
    rw [mulUnits,ofL,List.map_append,List.map_cons]
    change ((d+1,j,1)::ofL (prSS (d+2) b)) ++ ofL (mulUnits d j t) = _
    rw [he,ih,digits];rfl

theorem digit_data (h : AllNil α) (ho : Term.OT α) :
    Placed 0 (digits α) ∧ ((digits α).map Prod.snd).map omega = summands (readTerm α) := by
  induction α with
  | nil => exact ⟨⟨by simp [Groups.Sound,digits],by simp [digits]⟩,rfl⟩
  | cons a b t _ _ ih =>
    obtain ⟨rfl,hb,ht⟩ := h
    have hh := isOT_psi_iff.mp ((read_ot _).mpr ho)
    obtain ⟨hd,he⟩ := ih ht ((read_ot t).mp hh.2.2.1)
    have hm := primitive_tree hb ((read_ot b).mp hh.2.1)
    rw [digits]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact hm
      exact hd.1 p h
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact (low hb).trans (by decide : Fan.ceiling < Markers.top 0)
      exact hd.2 p h
    simp only [List.map_cons,he,omega_small (show readTerm b < E0 from (read_lt _ _).mpr (small hb))]
    rfl

theorem body (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    Placed 0 (digits (peelOne α)) ∧ Layers.unit (digits (peelOne α)) = psi z (readTerm α) z := by
  obtain ⟨hp,he⟩ := peel h ho hn
  have ht := (read_ot α).mpr ho
  have h' : isOT (readTerm (peelOne α)) = true := he.symm ▸ isOT_sub_sfx ht one
  obtain ⟨hd,hg⟩ := digit_data hp ((read_ot _).mp h')
  have hz : z < readTerm α := by cases α with
    | nil => contradiction
    | cons => exact z_lt_psi _ _ _
  refine ⟨hd,?_⟩
  rw [Layers.unit,arg,Groups.argument,hg,he,Locate.Fan.sum_digits ht hz]
  exact omega_small ((read_lt _ _).mpr (small h))

#print axioms body
end Ytosk.Inverse.Index
