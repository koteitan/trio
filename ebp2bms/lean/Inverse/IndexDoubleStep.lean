import Inverse.IndexDouble

/-! # Both closure conditions for an index with at least two trailing ones -/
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

theorem tower_lt (s : T) (n : Nat) : tower s z n < tower s z (n+1) := by
  induction n with
  | zero => exact z_lt_psi _ _ _
  | succ n ih => exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih⟩))

theorem term_lt (s : T) (n : Nat) : term s n < term s (n+1) :=
  psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi.mpr (.inr (.inl ⟨rfl,tower_lt s n⟩))⟩))

theorem term_upper (he : X.1 = Y.1.addT Term.t1) (n : Nat) :
    term (readTerm Y.1) n < evaluate (matrix X) := by
  have hx : Y.1 < X.1 := by rw [he];exact lt_addT_t1 _
  rw [eval X (fun h => Term.not_lt_nil _ (h ▸ hx))]
  exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi.mpr (.inl ((read_lt _ _).mpr hx))⟩))

theorem through_steps (hn : X.1 ≠ .nil) {f : Nat → T}
    (hr : ∀ i, Stack.Roots (expand (matrix X) (i+1)) (f i))
    (hb : Line 0 (expand (matrix X) 1))
    (ha : ∀ i, ∃ c, expand (matrix X) (i+2) = expand (matrix X) (i+1) ++ [c])
    (hl : ∀ i, f i < f (i+1)) (hu : ∀ i, f i < evaluate (matrix X)) (n : Nat) :
    Trace 0 (expand (matrix X) n) := by
  have he (i : Nat) := (hr i).value (.exp _ (standard X).1) (expand_ne_SRO (standard X).1 _)
  have ht (i : Nat) : Line 0 (expand (matrix X) (i+1)) := by
    induction i with
    | zero => exact hb
    | succ i ih =>
      obtain ⟨c,hc⟩ := ha i
      have hs : Readable (expand (matrix X) (i+2)) :=
        ⟨⟨.exp _ (standard X).1,expand_ne_SRO (standard X).1 _⟩,by rw [he];exact hr _⟩
      have hi := (he i).trans_lt ((hl i).trans_eq (he (i+1)).symm)
      have hh := (he (i+1)).trans_lt ((hu _).trans (bound X hn))
      rw [hc] at hs hi hh ⊢
      exact March.snoc ih hs hi hh
  have h1 : Trace 0 (expand (matrix X) 1) := by rw [expand_one];exact (trace X).take _
  match n with
  | 0 =>
    obtain ⟨l,hh⟩ := expansion_prefix (matrix X) (by decide : 0 ≤ 1)
    exact restrict_trace h1 ⟨l,hh.symm⟩
  | 1 => exact h1
  | i+2 =>
    exact (trace X).expandAt (nonempty X hn) (live_of X hn) i (ht (i+1))
      ((he (i+1)).trans_lt (hu _))

theorem double_trace (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true)
    (n : Nat) : Trace 0 (expand (matrix X) n) := by
  refine through_steps X (by rw [he];exact TrioSucc.addT_one_ne_nil _)
    (double_roots X Y he hn hz) ?_ ?_ (term_lt _) (term_upper X Y he) n
  · rw [shape_double X Y he hn hz 0,show rail (sX Y.1+1) (sI Y.1-1) 0 = [] from rfl,List.append_nil]
    exact line Y
  intro i
  rw [shape_double X Y he hn hz (i+1),shape_double X Y he hn hz i,rail_append,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem double_hit (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true)
    (n : Nat) : Hit (exbOT.step (trioSource X) n) (trio.step (state X) (n+1)) := by
  have hv := (double_roots X Y he hn hz n).value (.exp _ (standard X).1) (expand_ne_SRO (standard X).1 _)
  unfold Hit
  rw [step_value X Y he,← hv]
  exact (double_trace X Y he hn hz (n+1)).found

theorem double_closed (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true) :
    Locate.Closed (trioSource X) (state X) := by
  constructor
  · rintro _ ⟨_,n,rfl⟩
    exact ⟨_,double_hit X Y he hn hz n⟩
  rintro _ ⟨_,n,rfl⟩
  exact roundTrip_iff.mp (double_trace X Y he hn hz n).round

theorem double_run (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true)
    (n : Nat) :
    let M := ofL (towerMatrix Y.1 n)
    run (exbOT.step (trioSource X) n).1 (budget M.length) = some M := by
  have hh : ofL (towerMatrix Y.1 n) = expand (matrix X) (n+1) := by
    rw [TrioSucc.towerMatrix_pz hn hz,mapped,he]
  dsimp only
  rw [hh]
  exact Locate.run_iff.mp (double_hit X Y he hn hz n)

#print axioms double_run
#print axioms double_closed
end Ytosk.Inverse.Index
