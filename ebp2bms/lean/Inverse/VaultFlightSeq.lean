import Inverse.VaultFlight

/-! # Exact index correspondence for the 421 limit at arbitrary prefixes -/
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

namespace Flight
open Inlay.Sub (initial)

def fragment (n : Nat) := panel 1 ((2,2,0)::Pocket.steps n 2)
def value (b x : T) := initial.val b (node 1 x)
def index (n : Nat) := Low.part (Om (natT n))

theorem step_matrix (P : Mat) (n : Nat) :
    expand (P ++ tailM) n = P ++ fragment n := by
  let B := P ++ fixed 1 ++ [(2,2,0)]
  have he : P ++ tailM = B ++ Pocket.pair 2 := by simp [B,tailM,panel,columns,attach,cell]
  rw [he,Pocket.expand_pair]
  simp [B,fragment,panel]

theorem seq (b : T) (n : Nat) :
    cof (value b Crown.peak) = .omega ∧
    fs (value b Crown.peak) (natT n) = value b (index n) := by
  have hh := Normal.omega_psi (idx 1) (by decide : cof Crown.peak = .omega) n
  have hv := initial.val_lim b (by decide : arg ≠ z) hh.1 n
  have he : fs Crown.peak (natT n) = Low.part (fs Lift.W (natT n)) :=
    (Normal.omega_psi one (by decide : cof Lift.W = .omega) n).2
  rw [he,Mountain.fs_W] at hh
  rw [arg,node,hh.2] at hv
  exact hv

theorem strict (b : T) : StrictMono (value b) := by
  intro x y h
  apply psi_lt_psi_z_iff.mpr
  right
  refine ⟨rfl,(app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩))⟩
  exact (app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩))

structure Zone (P : Mat) (b : T) : Prop where
  atom : Atomic P
  std : standard P
  eq : Snoc.arg P = b
  full : standard (P ++ tailM)
  ot : isOT (value b Crown.peak) = true
  zero : isOT (value b z) = true
  first : isOT (value b (Om one)) = true

theorem zone (ha : Atomic P) (hs : standard P) (he : Snoc.arg P = b)
    (hf : standard (P ++ tailM)) (hb : Inlay.arg ≤ b) (ho : isOT (psi z b z) = true)
    (hl : ∀ x q, q ∈ summands b → Low.part x ≤ q) : Zone P b := by
  have lift (x : T) (hx : isOT (value Inlay.arg x) = true) : isOT (value b x) = true :=
    transfer hx hb ho (hl _)
  exact ⟨ha,hs,he,hf,lift _ edge.ot,lift _ (by decide),lift _ (by decide)⟩

theorem at_level (k : Nat) : Zone (A k).1 (tw one (k+2)) :=
  zone (Forest.base _) (A k).2 (Gaps.first_arg k) (standard_at k) (larger k).le
    (Markers.top_ot k) (large k)

theorem at_start : Zone Canopy.roof.1 Inlay.arg := by
  refine ⟨Canopy.large.seed.atomic,Canopy.roof.2,Canopy.large.eq,?_,edge.ot,by decide,by decide⟩
  change standard (Canopy.roof.1 ++ (Inlay.fixed ++ columns 1))
  rw [← List.append_assoc];exact edge.std

namespace Zone
variable (h : Zone P b)
include h

theorem eval_of (hp : Spire.Prefix 3 M x)
    (hs : standard (P ++ panel 1 ((2,2,0)::M))) (ho : isOT (value b x) = true) :
    evaluate (P ++ panel 1 ((2,2,0)::M)) = value b x := by
  have hr := (Row.panel_pre (Entry.block_pre hp)).read (March.empty 1)
    (by rw [app_z_right];exact isOT_app_right (isOT_arg ho))
  rw [List.append_nil,app_z_right] at hr
  exact read hr.simple h.atom h.std h.eq (by simp [panel,fixed,shell,Normal.block]) hs ho

theorem eval_top : evaluate (P ++ tailM) = value b Crown.peak :=
  h.eval_of (Pocket.read_pair 2) h.full h.ot

theorem step (n : Nat) {x : T} (hp : Spire.Prefix 3 (Pocket.steps n 2) x)
    (ho : isOT (value b x) = true) : evaluate (expand (P ++ tailM) n) = value b x := by
  have hs : standard (expand (P ++ tailM) n) := ⟨.exp _ h.full.1,expand_ne_SRO h.full.1 _⟩
  rw [step_matrix] at hs ⊢
  exact h.eval_of hp hs ho

theorem step_eval (n : Nat) :
    evaluate (expand (P ++ tailM) (n+2)) = fs (evaluate (P ++ tailM)) (natT (n+2)) := by
  have hot := (Normal.omega_ot h.ot (seq b 0).1 (n+2)).1
  rw [h.eval_top]
  rw [(seq _ _).2] at hot ⊢
  obtain ⟨M,x,he,hr,_⟩ := (Normal.stair_piece n).lift 2
  apply h.step _ _ hot
  rw [Pocket.steps,he]
  exact Crown.pre hr.body

theorem before : evaluate (expand (P ++ tailM) 0) < evaluate (expand (P ++ tailM) 1) ∧
    evaluate (expand (P ++ tailM) 1) < fs (evaluate (P ++ tailM)) (natT 0) := by
  have hp : Spire.Prefix 3 (Pocket.steps 1 2) (Om one) := (Entry.empty.pre_next 2)
  rw [h.step 0 (Spire.Prefix.empty 3) h.zero,h.step 1 hp h.first,h.eval_top,(seq _ _).2]
  exact ⟨strict b (by decide),strict b (by decide)⟩

theorem exact_indices (i n : Nat) :
    evaluate (expand (P ++ tailM) i) = fs (evaluate (P ++ tailM)) (natT n) ↔ i = n ∧ 2 ≤ n := by
  have hm : StrictMono fun j => fs (evaluate (P ++ tailM)) (natT j) :=
    Nested.increasing (by rw [h.eval_top];exact (seq _ 0).1)
  have hl := h.before.2.trans_le (hm.monotone (Nat.zero_le n))
  match i with
  | 0 => exact iff_of_false (h.before.1.trans hl).ne (by omega)
  | 1 => exact iff_of_false hl.ne (by omega)
  | i+2 =>
    rw [h.step_eval]
    exact hm.injective.eq_iff.trans (by omega)

theorem bounds : Remaining.At (P ++ tailM) := by
  have hc : cof (evaluate (P ++ tailM)) = .omega := by rw [h.eval_top];exact (seq _ 0).1
  have ho : isOT (evaluate (P ++ tailM)) = true := by rw [h.eval_top];exact h.ot
  refine ⟨ho,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [h.step_eval]
  exact ⟨(Nested.increasing hc (by omega : n < n+2)).le,(Normal.omega_ot ho hc _).2⟩

#print axioms exact_indices
#print axioms bounds
end Zone
end Flight
end Ytosk.Inverse.Vault.Replay

