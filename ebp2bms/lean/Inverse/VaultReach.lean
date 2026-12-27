import Inverse.VaultFork
import Inverse.VaultGap

/-! # Common end points at all heights and the remaining gaps -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Index.Strip (Barrier)

structure Extension (S : Nat → Mat) (v : T) : Prop where
  row : Row S v
  std : standard (Crown.Q ++ S 1)
  mark : ∀ k, standard ((A k).1 ++ panel 1 (S 1))
  ot : isOT (Inlay.Sub.initial.val Inlay.arg v) = true

namespace Extension
variable {S : Nat → Mat} {v : T} (e : Extension S v)
def start (e : Extension S v) : trio.State := ⟨Crown.Q ++ S 1,e.std⟩
def endpoint (e : Extension S v) (k : Nat) : trio.State := ⟨_,e.mark k⟩
def term (_ : Extension S v) (k : Nat) := Inlay.Sub.initial.val (tw one (k+2)) v
def initial (_ : Extension S v) := Inlay.Sub.initial.val Inlay.arg v

theorem known : After.Closed Canopy.roof.1 e.start.1 (Inlay.Sub.initial.arg Inlay.arg v) :=
  Upper.close_row e.row e.std e.ot

theorem start_tree : Tree e.start.1 e.initial := e.known.seed.tree

theorem valid (k : Nat) : isOT (e.term k) = true :=
  transfer e.ot (larger k).le (Markers.top_ot k) (large _ _)

theorem eval (k : Nat) : evaluate (e.endpoint k).1 = e.term k :=
  read_row e.row (e.mark k) (e.valid k)

theorem lower_rank (k : Nat) : rank (A k) < rank (e.endpoint k) :=
  Peel.lex.mpr (TRIO.seqlex_prefix (by simp [panel,fixed,shell,Normal.block] : panel 1 (S 1) ≠ []) _)

theorem before (k : Nat) : rank (e.endpoint k) < rank (A (k+1)) := by
  apply Peel.lex.mpr
  rw [← Locate.whole (k+1),show 1+3*(k+1+1) = 1+3*(k+1)+1+1+1 by omega,
    Mlen,List.range_succ,List.range_succ,List.map_append,List.map_append,
    ← Mlen,Locate.stem,Gaps.stem_eq,List.append_assoc,List.append_assoc]
  change TRIO.seqlex ((A k).1 ++ panel 1 (S 1)) ((A k).1 ++ _)
  rw [TRIO.seqlex_append_cancel]
  exact .inl (by simp [TRIO.collt] : TRIO.collt (1,1,0) (1,1,1))

theorem left (k : Nat) : Markers.top k < e.term k :=
  psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [Low.part] : Low.part (amount v) ≠ z)⟩)

theorem right (k : Nat) : e.term k < Markers.top (k+1) := by
  have ht := Markers.tw_lt (show one < Om one by decide) (k+2)
  rw [Markers.tw_snoc] at ht
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,Nested.app_lt ht
    ((psi_lt_psi.mpr (.inl (show one < wT by decide)) : Low.part (amount v) < Inlay.arg).trans
      (larger (k+1)))⟩)

theorem reaches (ih : Earlier (A k)) :
    After.Closed (A k).1 (e.endpoint k).1 (Inlay.Sub.initial.arg (tw one (k+2)) v) :=
  e.row.outer (base k ih) (larger k).le (e.mark k) (e.valid k)

theorem barrier {B : trio.State} (ht : Tree B.1 x) (ha : Atomic B.1) : Barrier B x := by
  refine ⟨ht.eval,?_,ha,Stack.bounds ht.cut (A:=B) .refl ha.1⟩
  intro C h
  exact (ht.cut.smaller (A:=B) .refl (BMRank.rank_lt_iff.mp h)
    (evaluate_val B.2.1 B.2.2) (evaluate_val C.2.1 C.2.2)).trans_eq ht.eval

theorem lo : Barrier e.start e.initial := barrier e.start_tree e.known.seed.atomic

theorem hi (ih : Earlier (A k)) : Barrier (e.endpoint k) (e.term k) :=
  barrier (e.reaches ih).seed.tree (e.reaches ih).seed.atomic

theorem up_to (ih : Earlier (A k)) (h : rank D ≤ rank (e.endpoint k)) : Correct D := by
  have ht := (e.reaches ih).seed.tree
  apply BMRank.of_tree
  rcases h.eq_or_lt with he|he
  · rw [Common.injective he]; exact ht.path _ rfl .refl
  exact ht.path _ rfl (BMRank.rank_lt_iff.mp he).to_reflTransGen

def Remaining (e : Extension S v) : Prop :=
  Gap e.start e.initial 0 ∧ ∀ k, Gap (e.endpoint k) (e.term k) (k+1)

theorem criterion (h0 : e.initial < Markers.top 0) : Complete ↔ e.Remaining := by
  constructor
  · intro h
    exact ⟨gap_of h e.lo 0,fun k => gap_of h (e.hi (earlier h (A k))) (k+1)⟩
  intro h
  have hstart : rank (Snoc.first 0) < rank e.start := by
    apply Peel.lex.mpr
    change TRIO.seqlex (Snoc.first 0).1 (Crown.Q ++ S 1)
    rw [show (Snoc.first 0).1 = [(0,0,0)] by decide]
    exact .inr ⟨rfl,by intro he;cases he⟩
  have cov (k : Nat) : Earlier (A k) := by
    induction k with
    | zero => exact h.1.cross e.lo (e.lo.tree_iff.mpr e.start_tree) hstart h0
    | succ k ih =>
      exact (h.2 k).cross (e.hi ih)
        ((e.hi ih).tree_iff.mpr (e.reaches ih).seed.tree) (e.lower_rank k) (e.right k)
  apply BMRank.complete_iff.mpr
  intro D
  obtain ⟨k,hk⟩ := unbounded D
  exact e.up_to (cov k) (hk.trans (e.lower_rank k).le)

#print axioms criterion
end Extension
end Ytosk.Inverse.Vault.Replay
