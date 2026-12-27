import Inverse.VaultRow

/-! # Extending the marked argument at depth one and in every inner scope -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
namespace Row
variable (h : Row S u)

theorem leaf (d : Nat) : Prefix d [(d,2,0)] (Om two) := by
  refine ⟨?_,?_⟩
  · intro i hi
    change i < 1 at hi
    rw [show i = 0 by omega];exact le_rfl
  intro M x hm ho
  exact Deep.plain_cons (March.empty (d+1)) hm (r:=1) (c:=z) (by decide) ho

def front (h : Row S u) : Front where
  tailM := initial.tailM ++ S 1
  stop := amount u
  floor := Canopy.floor_app initial.floor (h.pre 1).floor
  reading := by
    intro L x ht ho
    rw [amount,app_assoc] at ho ⊢
    rw [List.append_assoc]
    exact initial.reading ((h.pre 1).read ht (isOT_app_right (isOT_arg ho))) ho
  base := by
    intro P b s hb hs ho
    exact h.outer s hb hs ho

theorem strong (h : Row S u) : Strong h.front := by
  refine ⟨le_app_self _ _,?_⟩
  intro x
  change app (app Inlay.stop u) x < _
  rw [app_assoc]
  exact start.2 _

def addLeaf (S : Nat → Mat) (d : Nat) := S d ++ [(d+1,2,0)]
def peak (u : T) := app (amount u) (Om two)

theorem peak_cof (u : T) : cof (peak u) = .big one := by
  rw [peak,cof_app _ (by decide)];rfl

theorem peak_fs (u x : T) : fs (peak u) x = app (amount u) x := by
  rw [peak,fs_app _ (by decide)];rfl

theorem peak_series (u : T) (n : Nat) : gam one (peak u) n = iter u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gam,ih,peak_fs,iter,iter,Function.iterate_succ_apply'];rfl

theorem peak_lim (u : T) (n : Nat) :
    cof (node 0 (peak u)) = .omega ∧ fs (node 0 (peak u)) (natT n) = iter u (n+1) := by
  have hn : peak u ≠ z := fun e => (show Om two ≠ z by decide) (app_eq_z e).2
  have hc := peak_cof u
  constructor
  · rw [node,cof,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl
  rw [node,fs_psi_diag hn hc (by decide),show idx 0 = one from rfl,peak_series,peak_fs,
    iter,iter,Function.iterate_succ_apply'];rfl

theorem front_lim (h : Row S u) (b : T) (n : Nat) :
    cof (h.front.val b (Om two)) = .omega ∧
    fs (h.front.val b (Om two)) (natT n) = h.front.val b (iter u n) := by
  have hc : cof (app b (node 0 (peak u))) = .omega := by
    rw [cof_app _ (by simp [node])];exact (peak_lim u n).1
  refine ⟨(omega_psi z hc n).1,?_⟩
  change fs (psi z (app b (node 0 (peak u))) z) _ = _
  rw [(omega_psi _ hc _).2,fs_app _ (by simp [node]),(peak_lim u n).2,iter,
    Function.iterate_succ_apply'];rfl

include h in
theorem outer_next : Supports (panel 1 (addLeaf S 1)) (amount (app u (Om two))) := by
  intro P b s hb hs ho
  rw [amount,← app_assoc] at ho ⊢
  have hform : panel 1 (addLeaf S 1) = panel 1 (S 1) ++ [(2,2,0)] := by simp [panel,addLeaf]
  rw [hform] at hs ⊢
  let c := Scope.root h.front
  let D : trio.State := ⟨_,hs⟩
  have he : D.1 = P ++ panel 1 (S 1) ++ [(2,2,0)] := (List.append_assoc _ _ _).symm
  have ht : standard (P ++ c.part [(2,2,0)]) := by
    exact hs
  have hr : Roots D.1 (h.front.val b (Om two)) := by
    rw [he,List.append_assoc]
    exact (c.data s (leaf 2) ht ho).2.2
  have hc := (h.front_lim b 0).1
  apply close (c:=c) (leaf 2) s ht
  refine Scheme.solved_seq (D:=D) (by rw [he];simp) hr hc ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot hc (n+1)
  refine ⟨_,?_,hot,(Nested.increasing hc (Nat.lt_succ_self n)).le,hlt⟩
  rw [(h.front_lim b _).2] at hot ⊢
  rw [he,h.expand_panel,h.block_succ,← List.append_assoc]
  have hleft : c.leftM P = P ++ panel 1 (S 1) := by
    change P ++ (h.front.fixed ++ []) = _
    rw [List.append_nil];rfl
  rw [← hleft]
  exact (h.run (firstAt (amount u) (le_app_self _ _)) le_rfl (n+1)).known
    (c:=c) ⟨h.front,h.strong,le_rfl,rfl⟩ s hb hot

#print axioms outer_next
end Row
end Ytosk.Inverse.Vault
