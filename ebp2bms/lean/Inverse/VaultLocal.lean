import Inverse.VaultSequence
import Inverse.VaultPeakCut

/-! # Only immediate expansion bounds on the remaining matrices are needed -/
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

namespace Peak

theorem step_lt (k n : Nat) :
    evaluate (expand (edge.endpoint k).1 n) < evaluate (edge.endpoint k).1 := by
  rw [edge.eval]
  cases n with
  | zero =>
    exact (copy_value (Forest.base _) (A k).2 (Gaps.first_arg k) (standard_at k)
      (edge.valid k) 0).trans_lt (z_lt_psi _ _ _)
  | succ n =>
    rw [step_eval]
    exact (Normal.omega_ot (edge.valid k) (term_seq _ 0).1 n).2

theorem covers (k : Nat) (ho : isOT x = true) (hl : x < evaluate (edge.endpoint k).1) :
    ∃ n, x < evaluate (expand (edge.endpoint k).1 n) := by
  rw [edge.eval] at hl
  obtain ⟨n,hn⟩ := fs_cof_omega _ (edge.valid k) (term_seq _ 0).1 _ ho hl
  exact ⟨n+1,by rw [step_eval];exact hn⟩

theorem bounds (k : Nat) : Remaining.At (edge.endpoint k).1 := by
  refine ⟨by rw [edge.eval];exact edge.valid k,fun n => ⟨n+2,le_rfl,?_,step_lt k _⟩⟩
  rw [step_eval,edge.eval]
  exact (Nested.increasing (term_seq _ 0).1 (Nat.lt_succ_self n)).le

def bottom : Nat → trio.State
  | 0 => roof
  | k+1 => edge.endpoint k

theorem left (k : Nat) : rank (Snoc.first k) < rank (bottom k) := by
  cases k with
  | zero => exact Peel.lex.mpr (Search.lex_iff.mp (by decide))
  | succ k => exact edge.lower_rank k

theorem right (k : Nat) : rank (bottom k) < rank (A k) := by
  cases k with
  | zero => exact Peel.lex.mpr (Search.lex_iff.mp (by decide))
  | succ k => exact edge.before k

def Inside (k : Nat) (M : Mat) := TRIO.seqlex (bottom k).1 M ∧ TRIO.seqlex M (A k).1

theorem index_unique {j : Nat} (h : Inside k M) (g : Inside j M) : k = j := by
  have hs : StrictMono (fun n => rank (Snoc.first n)) :=
    strictMono_nat_of_lt_succ fun n => (left n).trans (right n)
  have go {i l : Nat} (hi : Inside i M) (hl : Inside l M) : l ≤ i := by
    have ht : rank (bottom l) < rank (Snoc.first (i+1)) :=
      Peel.lex.mpr (TRIO.seqlex_trans hl.1 hi.2)
    exact Nat.le_of_lt_succ (hs.lt_iff_lt.mp ((left l).trans ht))
  exact le_antisymm (go g h) (go h g)

theorem has_prefix (hc : Candidate k D) : ∃ N, N ≠ [] ∧ D.1 = (Snoc.first k).1 ++ N := by
  rcases hc.place with ⟨_,_,Q,he,_⟩|⟨W,_,c,Q,he,_⟩
  · exact ⟨_,List.cons_ne_nil _ _,he⟩
  rw [Groups.pack,Groups.chain,Gaps.stem_eq,List.append_assoc,List.append_assoc] at he
  exact ⟨_,by simp,he⟩

theorem length_bound (hc : Candidate k D) : 1+3*k < D.1.length := by
  obtain ⟨N,hn,he⟩ := has_prefix hc
  have h : (Snoc.first k).1 = Mlen (1+3*k) := expand_SRO_eq _
  rw [he,List.length_append,h,Mlen_length]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hn)

def LocalBounds : Prop := ∀ k (D : trio.State), Inside k D.1 → Candidate k D → Remaining.At D.1

theorem complete_by (h : ∀ k (D : trio.State), Inside k D.1 → Candidate k D →
    Earlier D → Correct D) : Complete := by
  have cross (k : Nat) (hs : ∀ D, rank D ≤ rank (bottom k) → Correct D) : Earlier (A k) := by
    apply Index.Shield.localize
    intro B hl ih hp _
    rcases le_or_gt (rank B) (rank (bottom k)) with hd|hd
    · exact hs B hd
    rcases cases_at hp ih ((left _).trans hd) hl with hb|hb
    · exact hb
    exact h _ B ⟨Peel.lex.mp hd,Peel.lex.mp hl⟩ hb ih
  have cov (k : Nat) : Earlier (A k) := by
    induction k with
    | zero => exact cross 0 fun D hd => rank_all D (Criterion.not_lex hd)
    | succ k ih => exact cross (k+1) fun _ => edge.up_to ih
  apply BMRank.complete_iff.mpr
  intro D
  obtain ⟨k,hk⟩ := unbounded D
  exact edge.up_to (cov k) (hk.trans (edge.lower_rank k).le)

theorem complete_iff_local : Complete ↔ LocalBounds := by
  constructor
  · intro h k D hd hc
    have ht := earlier h (A k)
    have ht' := ht D (BMRank.rank_lt_iff.mp (Peel.lex.mpr hd.2))
    exact Stack.bounds ht'.cut (A:=D) .refl hc.regular.atomic.1
  intro h
  apply complete_by
  intro k D hd hc ih
  have hm := h k D hd hc
  apply BMRank.of_tree
  apply Forest.certify ih hc.regular.atomic _ hm
  rw [← Weak.atomic_root hc.regular.atomic D.2.1 D.2.2]
  exact hm.1

#print axioms bounds
#print axioms covers
#print axioms complete_iff_local
end Peak
end Ytosk.Inverse.Vault.Replay
