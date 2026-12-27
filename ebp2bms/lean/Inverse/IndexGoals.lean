import Inverse.IndexMatrix
import Googology.Goals.TrioReach

/-! # Exact agreement with Googology.Goals.exbToTrio at every positive index -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)

theorem under : omegaIndexMatrix X.1 < TrioStd.topE0 := by
  obtain ⟨k,hk⟩ := exists_lt_twr _ (allNil_of_state X)
  have inc (n : Nat) : twr n < twr (n+1) := lt_psi_self _ (allNil_twr _) .nil
  have hh := Term.lt_trans hk (Term.lt_trans (inc k) (Term.lt_trans (inc (k+1)) (inc (k+2))))
  have hm := omegaIndexMatrix_strictMono X ⟨twr (k+3),OT_twr _,small (allNil_twr _)⟩ hh
  change omegaIndexMatrix X.1 < omegaIndexMatrix (twr (k+3)) at hm
  rw [TrioStd.omegaIndexMatrix_twr,← TrioStd.expandRL_topE0] at hm
  exact _root_.lt_trans hm (trio_expand_lt TrioCofPsi.trioStdL_topE0 (by decide) k)

theorem descend {D : trio.State} {A : (bmsAllL 2).State}
    (h : TransGen (bmsAllL 2).Rel A (embed D)) : ∃ E, embed E = A := by
  generalize he : embed D = B at h
  induction h using TransGen.head_induction_on generalizing D with
  | single h =>
    subst_vars
    obtain ⟨_,n,rfl⟩ := h
    exact ⟨trio.step D (n+1),expand_bridge D.2.1 n⟩
  | head h _ ih =>
    obtain ⟨E,rfl⟩ := ih he
    obtain ⟨_,n,rfl⟩ := h
    exact ⟨trio.step E (n+1),expand_bridge E.2.1 n⟩

def matrix := ofL (omegaIndexMatrix X.1)

theorem image : ∃ D : trio.State, embed D = exbToTrio (trioSource X) := by
  let B : trio.State := ⟨[(0,0,0),(1,1,1),(2,1,1),(3,0,0),(4,1,0)],Locate.accepts_iff.mp (by decide)⟩
  exact descend (D := B) ((trio_transGen_iff _ _ TrioCofPsi.trioStdL_topE0
    (TrioCofPsi.trioStdL_omegaIndexMatrix X)).mpr (under X))

theorem standard : Principal.standard (matrix X) := by
  obtain ⟨D,he⟩ := image X
  have hh : toL D.1 = omegaIndexMatrix X.1 := congrArg Subtype.val he
  rw [matrix,← hh,ofL_toL];exact D.2

def state : trio.State := ⟨matrix X,standard X⟩

theorem embed_eq : embed (state X) = exbToTrio (trioSource X) := by
  obtain ⟨D,he⟩ := image X
  have hh : toL D.1 = omegaIndexMatrix X.1 := congrArg Subtype.val he
  have ht : state X = D := Subtype.ext (show matrix X = D.1 by rw [matrix,← hh,ofL_toL])
  rw [ht,he]

theorem roots (hn : X.1 ≠ .nil) : Stack.Roots (matrix X) (readTerm (trioSource X).1) :=
  (read (allNil_of_state X) X.2.1 hn).roots (standard X).1 ((read_ot _).mpr (trioSource X).2.1)

theorem eval (hn : X.1 ≠ .nil) : evaluate (matrix X) = readTerm (trioSource X).1 :=
  (roots X hn).value (standard X).1 (standard X).2

theorem val_iff : Val (ofL (exbToTrio (trioSource X)).1) (readTerm (trioSource X).1) ↔ X.1 ≠ .nil := by
  change Val (matrix X) (readTerm (psiOmega X.1)) ↔ _
  constructor
  · intro hv he
    have hh := val_unique (evaluate_val (standard X).1 (standard X).2) hv
    rw [matrix,he] at hh
    exact (by decide : evaluate (ofL (omegaIndexMatrix .nil)) ≠ readTerm (psiOmega .nil)) hh
  intro hn
  have hh := evaluate_val (standard X).1 (standard X).2
  rw [eval X hn] at hh
  exact hh

#print axioms val_iff
#print axioms embed_eq
end Ytosk.Inverse.Index
