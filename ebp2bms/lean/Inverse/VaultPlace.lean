import Inverse.VaultFall

/-! # The two positions where a normalized index-one subtree can occur -/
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


inductive Place : {d : Nat} → Scope d → T → Prop
  | outer {S U : Nat → Mat} {u v x : T} (h : Row S u) (g : Entry U v) (hv : v < Lift.W) :
      Place (under (Scope.root h.front) (g.pre 2)) x
  | inner {S U : Nat → Mat} {u v x : T} {d : Nat} (h : Row S u) (g : Entry U v) (hv : v < Lift.W)
      (a' : Tier d) {c : Scope d} (hc : a'.mem c)
      (hu : amount u ≤ a'.bound) (hl : amount (around u v x) ≤ a'.bound) :
      Place (under ((h.stem a' hu).scope c) (g.pre (d+1))) x

theorem Place.lower (h : Place c x) (hy : y ≤ x) : Place c y := by
  cases h with
  | outer h g hv => exact .outer h g hv
  | @inner S U u v _ d h g hv a' c hc hu hl =>
    refine .inner h g hv a' hc hu ?_
    rcases hy.eq_or_lt with rfl|hy
    · exact hl
    exact ((app_lt_app_left_iff _).mpr (Entry.around_lt u v hy)).le.trans hl

theorem Place.plain (h : Place c x) (hw : Spire.Single d M x) : c.win M x := by
  cases h with
  | outer h g hv => exact Entry.all_indices x hw _ (g.outer_open h _)
  | inner h g hv a' hc hu hl => exact Entry.all_indices x hw _ (g.inner_open h a' hc hu hl)

theorem Place.diagonal (h : Place c x) (hd : DiagAt a y t x) (b w : T) :
    DiagAt a y t (c.val b x) ∧ fsD (c.val b x) w = c.val b (fsD x w) := by
  cases h with
  | @outer S U u v _ h g hv =>
    have hh := hd.append v hd.ne_z
    have hx : DiagAt a y t (node 1 (app v x)) := .arg hh.ne_z hh.not_succ hh
    have he := diag (.root (le_refl h.front.stop)) h.front b hx w
    rw [node,fsD_psi hh.ne_z hh.not_succ,fsD_app _ hd.ne_z] at he
    exact he
  | @inner S U u v _ d h g hv a' c hc hu hl =>
    have hh := hd.append v hd.ne_z
    have hx : DiagAt a y t (node 1 (app v x)) := .arg hh.ne_z hh.not_succ hh
    have hf := hx.append (amount u) hx.ne_z
    have hz : DiagAt a y t (node 0 (app (amount u) (node 1 (app v x)))) := .arg hf.ne_z hf.not_succ hf
    have he := diag (a'.chain hc) c.f b hz w
    rw [node,fsD_psi hf.ne_z hf.not_succ,fsD_app _ hx.ne_z,node,
      fsD_psi hh.ne_z hh.not_succ,fsD_app _ hd.ne_z] at he
    exact he

theorem Place.seed (hp : Place c (node 0 y)) (hb : Inlay.arg ≤ b) (h : Fall (idx 0) y w)
    (ho : isOT (c.val b (node 0 y)) = true) :
    isOT (c.val b (node 0 w)) = true ∧ cof (c.arg b (node 0 y)) = .big z ∧
      SeedOK z (c.arg b (node 0 y)) z (c.val b (node 0 w)) := by
  cases hp with
  | @outer S U u v _ hs g hv =>
    have hl : second u v y ≤ b := by
      rw [second_eq]
      exact ((hs.strong.2 _).le.trans hb)
    have hd := h.twice (u:=u) hv (by rw [second_eq];exact isOT_app_right (isOT_arg ho))
    have hg := hd.up (a:=z) rfl (.inl hl) (by rw [second_eq];exact ho)
    rw [second_eq,second_eq] at hg
    exact ⟨hg.ot,hg.cof,hg.lower.soft.seed ho hg.cof le_rfl hg.ot hg.bound⟩
  | @inner S U u v _ d hs g hv a' c hc hu hl =>
    have H := a'.strong hc
    have hot : isOT (c.F (node 0 (second u v y))) = true := by
      rw [second_eq]
      exact isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho)))
    have hd := (h.twice hv ((a'.chain hc).inner hot)).drop hl
    obtain ⟨q,p,heY,heV,hd'⟩ := carry (a'.chain hc) a'.large hd hot
    rw [second_eq] at heY heV
    change isOT (c.val b (node 0 (app (amount u) (node 1 (app v (node 0 y)))))) = true at ho
    change isOT (c.val b (node 0 (app (amount u) (node 1 (app v (node 0 w)))))) = true ∧
      cof (c.arg b (node 0 (app (amount u) (node 1 (app v (node 0 y)))))) = .big z ∧
      SeedOK z (c.arg b (node 0 (app (amount u) (node 1 (app v (node 0 y)))))) z
        (c.val b (node 0 (app (amount u) (node 1 (app v (node 0 w))))))
    unfold Scope.val at ho ⊢
    unfold Scope.arg
    rw [heY] at ho ⊢
    rw [heV]
    obtain ⟨hc',ht,hot,hl,hb'⟩ := lift_shallow hd'.small le_rfl ((show z < Inlay.stop by decide).trans_le H.1).ne'
      (isOT_app_right (isOT_arg ho)) hd'.cof hd'.tail hd'.ot hd'.close hd'.bound
    obtain ⟨hx,_,hv',hh',hu'⟩ := lift_drop (a:=z) rfl ((H.2 (node 0 q)).le.trans hb)
      ((show z < Inlay.arg by decide).trans_le hb).ne' ho hc' ht hot hl hb'
    exact ⟨hv',hx,hh'.soft.seed ho hx le_rfl hv' hu'⟩

#print axioms Place.seed
#print axioms Place.diagonal
end Pocket
end Ytosk.Inverse.Vault

