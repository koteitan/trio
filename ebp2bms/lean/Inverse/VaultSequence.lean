import Inverse.VaultData

/-! # Exact index shift for the 410 diagonal after any admissible prefix -/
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
def core (P : Mat) := P ++ fixed 1 ++ trunk
def inside (x : T) := Low.part (amount (node 1 (node 0 x)))
def atIndex (b : T) := gam z (app b (inside (Om one)))

theorem atIndex_succ (b : T) (n : Nat) :
    atIndex b (n+1) = result b (atIndex b n) := by
  rw [atIndex,gam,fs_app _ (by decide)];rfl

theorem term_seq (b : T) (n : Nat) :
    cof (result b (Om one)) = .omega ∧ fs (result b (Om one)) (natT n) = atIndex b (n+1) := by
  have hc : cof (app b (inside (Om one))) = .big z := by rw [cof_app _ (by decide)];rfl
  have hn : app b (inside (Om one)) ≠ z := fun h =>
    (show inside (Om one) ≠ z by decide) (app_eq_z h).2
  change cof (psi z (app b (inside (Om one))) z) = .omega ∧ _
  refine ⟨?_,fs_psi_diag hn hc (lt_irrefl' _) n⟩
  rw [cof,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl

theorem locate (ha : Atomic P) : Badge.Located (core P) 4 := by
  have h : Badge.Located (P ++ fixed 1) 2 := Inlay.Sub.initial.located ha
  have hp : Badge.Located (P ++ fixed 1 ++ [(2,2,0)]) 3 :=
    h.child (r:=1) (L:=[]) (fun h => by cases h)
  unfold core
  rw [show trunk = [(2,2,0)] ++ [(3,1,0)] from rfl,← List.append_assoc]
  intro N hi ht
  exact hp.child (r:=0) (L:=[]) (fun h => by cases h) hi ht

theorem expand_diagonal (ha : Atomic P) (hs : standard (P ++ tailM)) (n : Nat) :
    expand (P ++ tailM) (n+1) = P ++ put (expand (P ++ tailM) n) := by
  have he : P ++ tailM = cap (core P) 4 := by
    rw [cap,core,List.append_assoc,List.append_assoc];rfl
  rw [he] at hs ⊢
  rw [Badge.Located.cap_step (locate ha) hs,core,List.append_assoc,List.append_assoc];rfl

theorem copies (ha : Atomic P) (hp : standard P) (he : Snoc.arg P = b)
    (hs : standard (P ++ tailM)) (ho : isOT (result b (Om one)) = true) (n : Nat) :
    March.Data (expand (P ++ tailM) n) (atIndex b n) := by
  have std (i : Nat) : standard (expand (P ++ tailM) i) :=
    ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  induction n with
  | zero =>
    refine ⟨std _,?_⟩
    have hd : P ++ tailM = cap (core P) 4 := by
      rw [cap,core,List.append_assoc,List.append_assoc];rfl
    rw [hd] at hs ⊢
    rw [Badge.Located.expand_cap (locate ha) hs]
    exact Normal.empty_tree.data.2.2
  | succ n ih =>
    have hv := (Normal.omega_ot ho (term_seq b n).1 n).1
    rw [(term_seq _ _).2,atIndex_succ] at hv
    have ht := std (n+1)
    rw [expand_diagonal ha hs] at ht ⊢
    rw [atIndex_succ];exact insert ih ha hp he ht hv

theorem copy_value (ha : Atomic P) (hp : standard P) (he : Snoc.arg P = b)
    (hs : standard (P ++ tailM)) (ho : isOT (result b (Om one)) = true) (n : Nat) :
    evaluate (expand (P ++ tailM) n) = atIndex b n := by
  have h := copies ha hp he hs ho n
  exact h.roots.value h.std.1 h.std.2

theorem step_eval (k n : Nat) : evaluate (expand (edge.endpoint k).1 (n+1)) =
    fs (edge.term k) (natT n) :=
  (copy_value (Forest.base _) (A k).2 (Gaps.first_arg k) (standard_at k)
    (edge.valid k) (n+1)).trans (term_seq _ n).2.symm

theorem roof_eval (n : Nat) :
    evaluate (expand roof.1 (n+1)) = fs ceiling (natT n) := by
  have hs : standard (Canopy.roof.1 ++ tailM) := by
    change standard (Canopy.roof.1 ++ (Inlay.fixed ++ columns 1))
    rw [← List.append_assoc];exact edge.std
  have he : roof.1 = Canopy.roof.1 ++ tailM := by
    change Canopy.roof.1 ++ Inlay.fixed ++ columns 1 = _
    rw [List.append_assoc];rfl
  rw [he]
  exact (copy_value Canopy.large.seed.atomic Canopy.roof.2 Canopy.large.eq hs edge.ot
    (n+1)).trans (term_seq _ n).2.symm

theorem exact_indices (ha : Atomic P) (hp : standard P) (he : Snoc.arg P = b)
    (hs : standard (P ++ tailM)) (ho : isOT (result b (Om one)) = true) (i n : Nat) :
    evaluate (expand (P ++ tailM) i) = fs (result b (Om one)) (natT n) ↔ i = n+1 := by
  rw [copy_value ha hp he hs ho]
  cases i with
  | zero =>
    rw [(term_seq _ _).2,atIndex_succ]
    exact iff_of_false (z_lt_psi _ _ _).ne (by omega)
  | succ i =>
    rw [← (term_seq _ _).2,Nat.succ.injEq]
    exact (Nested.increasing (term_seq b 0).1).injective.eq_iff

theorem exact_all (k i n : Nat) :
    evaluate (expand (edge.endpoint k).1 i) = fs (edge.term k) (natT n) ↔ i = n+1 :=
  exact_indices (Forest.base _) (A k).2 (Gaps.first_arg k) (standard_at k) (edge.valid k) i n

#print axioms exact_all
#print axioms step_eval
#print axioms roof_eval
end Peak
end Ytosk.Inverse.Vault.Replay
