import Inverse.VaultInfinite

/-! # Passing the dropped argument through the two new enclosing nodes -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels
open Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
variable {U : Nat → Mat}

open Groups (lift_shift)

set_option maxHeartbeats 3500000
namespace Pocket
open Entry (under around join)
variable {V : Nat → Mat}


structure Fall (a y v : T) : Prop where
  cof : Ytosk.cof y = .big z
  tail : Normal.Tail z y
  ot : isOT (psi a v z) = true
  lower : Ramp.Close a y v
  bound : v ≤ fs y one

theorem Fall.up (h : Fall (idx r) y v) (ha : isOT a = true)
    (cond : y ≤ b ∨ idx r < a) (ho : isOT (psi a (app b (node r y)) z) = true) :
    Fall a (app b (node r y)) (app b (node r v)) := by
  have forbid {t : T} (ht : t ≤ y) (hl : b < t) (hh : Om a < node r t) : False := by
    rcases cond with hb|hb
    · exact hl.not_ge (ht.trans hb)
    exact (psi_lt_om_iff.mpr hb : node r t < Om a).not_ge hh.le
  have hr := isOT_arg ho
  have ht := isOT_app_right hr
  have he : feed a b r y = app b (node r y) :=
    step_append ht hr (fun hl hu => (forbid le_rfl hl hu).elim)
  have hf : Frame a b b r y :=
    ⟨ht,by rw [he];exact ho,hr,hr,fun _ hl hu => (forbid le_rfl hl hu).elim,
      fun hz hy hu => (forbid le_rfl (hz.symm ▸ hy) hu).elim⟩
  obtain ⟨hf',hl⟩ := Ramp.close_frame hf ha h.ot h.lower
  have hy : y ≠ z := fun he => not_lt_z _ (he ▸ h.lower.soft.1)
  have hedge : Ramp.Edge a b b r y := by
    refine .inl ⟨?_,.inl hf⟩
    intro he hu
    rcases cond with h|h
    · exact (h.trans_eq he).trans_lt (z_lt_psi _ _ _)
    exact (h.not_ge hu.le).elim
  have hu := hedge.bound h.cof (Hole.idx_pos _) h.tail h.ot h.bound
  have he' : feed a b r v = app b (node r v) :=
    step_append h.ot hf'.ordered (fun hl hu => (forbid h.lower.soft.1.le hl hu).elim)
  have hp := hf'.parent
  have hh := hf.tail h.tail hy (not_succ_of_cof_big h.cof)
  rw [he'] at hp
  rw [he] at hh
  rw [he,he'] at hl hu
  exact ⟨by rw [cof_app _ (by simp [node])];exact cof_psi_pass hy h.cof (Hole.idx_pos _),
    hh,hp,hl,hu⟩

def second (u v y : T) := amount (around u v (node 0 y))
theorem second_eq (u v y : T) : second u v y =
    app (amount u) (node 1 (app v (node 0 y))) := by rw [second,amount,around,← app_assoc];rfl

theorem Fall.twice (h : Fall (idx 0) y w) (hv : v < Lift.W)
    (ho : isOT (node 0 (second u v y)) = true) : Fall (idx 0) (second u v y) (second u v w) := by
  rw [second_eq] at ho ⊢
  rw [second_eq]
  have hl : app v (node 0 y) ≤ amount u := (small_app hv (small_node _ _)).le.trans
    ((show Lift.W ≤ Inlay.stop by decide).trans (le_app_self _ _))
  exact (h.up (a:=idx 1) (isOT_natT _) (.inr (by decide)) (isOT_app_right (isOT_arg ho))).up
    (isOT_natT _) (.inl hl) ho

theorem Fall.drop (h : Fall (idx 0) y w) (hl : y ≤ t) :
    Drop t y w := ⟨.inl hl,h.cof,h.tail,h.ot,h.lower,h.bound⟩

#print axioms Fall.twice
end Pocket
end Ytosk.Inverse.Vault

