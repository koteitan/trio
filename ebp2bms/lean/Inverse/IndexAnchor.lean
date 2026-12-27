import Inverse.IndexGoals
import Inverse.IndexLoose

/-! # The extra column before a successor of a limit -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)

open TrioSucc (auState sR sI sZ)

theorem stay (h : TrioStd.AllOne α) (d r i : Nat) :
    (auState d r true i α).2.2.1 = true := by
  induction α generalizing r i with
  | nil => rfl
  | cons a b t _ _ ih =>
    obtain ⟨rfl,h⟩ := h
    exact ih h _ _

theorem loose_units (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, (auState (j*2) r false (j+1) α).2.2.1 = false →
      Loose (ofL (addUnits (j*2) r false (j+1) α) ++
        [((auState (j*2) r false (j+1) α).1,(auState (j*2) r false (j+1) α).2.2.2-1,0)])
        j a (add a (readTerm α)) := by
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
      have hh := base_loose hd j a
      rw [he] at hh
      rw [show ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) .nil) = [] from rfl,List.append_nil]
      exact hh
    have hf := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b)))) hs
    have hh := Loose.cons hf hd
    rw [he,combine hu] at hh
    rw [List.append_assoc];exact hh

theorem loose (hn : X.1 ≠ .nil) (hz : sZ X.1 = false) :
    Loose (matrix X ++ [(sR X.1,sI X.1-1,0)]) 0 z (readTerm X.1) := by
  simpa only [add_z_left] using loose_units (allNil_of_state X) X.2.1 hn 0 0 z hz

open Locate
theorem full_read (hn : X.1 ≠ .nil) : Readable (matrix X) :=
  ⟨standard X,by rw [eval X hn];exact roots X hn⟩

theorem bound (hn : X.1 ≠ .nil) : evaluate (matrix X) < Markers.top 0 := by
  rw [eval X hn,Markers.top_eq]
  exact Markers.F_lt 0 (((read_lt _ _).mpr X.2.2).trans (by decide : readTerm te0 < Om one))

theorem mono (Y : exbE0.State) (h : Y.1 < X.1) :
    evaluate (matrix Y) < evaluate (matrix X) := by
  have hn : X.1 ≠ .nil := fun he => Term.not_lt_nil _ (he ▸ h)
  rw [eval X hn]
  by_cases hy : Y.1 = .nil
  · rw [matrix,hy];exact z_lt_psi _ _ _
  rw [eval Y hy];exact Markers.F_lt 0 ((read_lt _ _).mpr h)

theorem join (Y : exbE0.State) (he : X.1 = Term.addT Y.1 Term.t1)
    (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false) (hl : Line 0 (matrix Y)) :
    Line 0 (matrix X) := by
  have hx : Y.1 < X.1 := by rw [he];exact lt_addT_t1 _
  have hx' : X.1 ≠ .nil := fun h => Term.not_lt_nil _ (h ▸ hx)
  let M := matrix Y ++ [(sR Y.1,sI Y.1-1,0)]
  have hm : matrix X = M ++ [(sR Y.1+1,sI Y.1,0)] := by
    simp [matrix,M,he,TrioSucc.omegaIndexMatrix_succ,hz,ofL,List.getD_eq_getElem?_getD]
  have hs : Principal.standard M := by
    have ht := standard X
    rw [hm] at ht
    simpa using Sibling.take (i := M.length) ht
  obtain ⟨y,hg,hr⟩ := (loose Y hn hz).roots hs.1 ((read_ot _).mpr (trioSource Y).2.1)
    ((read_lt _ _).mpr Y.2.2)
  have hv : evaluate M = psi z (psi (readTerm Y.1) y z) z := hr.value hs.1 hs.2
  have ha : evaluate (matrix Y) < evaluate M := by
    rw [hv,eval Y hn]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi.mpr (.inr (.inl ⟨rfl,hg.pos⟩))⟩))
  have hb : evaluate M < evaluate (matrix X) := by
    rw [hv,eval X hx']
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi.mpr (.inl ((read_lt _ _).mpr hx))⟩))
  have hu := bound X hx'
  have hh : Line 0 M := March.snoc hl ⟨hs,by rw [hv];exact hr⟩ ha (hb.trans hu)
  have hd := full_read X hx'
  rw [hm] at hb hu hd ⊢
  exact March.snoc hh hd hb hu

#print axioms join
end Ytosk.Inverse.Index
