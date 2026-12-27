import Inverse.VaultChild

/-! # Closing an arbitrary argument of 220 under a further pair 310 410 -/

namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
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

namespace Entry
open Groups (lift_shift)
variable (g : Entry U v)

def fork (U : Nat → Mat) (d : Nat) := U d ++ [(d+1,1,0),(d+2,1,0)]
def twig (x : T) := node 0 x
def crown := twig (Om one)
include g

theorem pre_fork (d : Nat) : Prefix (d+1) (fork U d) (app v crown) :=
  (g.pre d).join (Spire.all_heights (d+1) 2).toPrefix

theorem fork_diag (c : Scope d) (supply : ∀ {M x}, Tree M x →
    c.win (cell (add U M) d) (node 1 (app v (twig x)))) :
    c.win (cell (fork U) d) (node 1 (app v crown)) := by
  intro P b s hb hs ho
  let A := c.leftM P ++ cell (next U) d
  have he : cap A (d+2) = P ++ c.part (cell (fork U) d) := by
    simp [A,Spire.ctx,cap,cell,next,fork]
  have hl : Badge.Located A (d+2) := by
    intro N hi ht
    have hp : Badge.Located (c.leftM P ++ cell U d) (d+1) := fun h₁ h₂ =>
      Badge.Located.child (A:=c.leftM P) (d:=d) (r:=1) (c.loc s.seed.atomic) (g.pre d).floor h₁ h₂
    have hq : A = c.leftM P ++ cell U d ++ [(d+1,1,0)] := by simp [A,cell,next]
    rw [hq] at ht ⊢
    exact Badge.Located.child (A:=c.leftM P ++ cell U d) (d:=d+1) (r:=0) (L:=[]) hp
      (fun h => by cases h) hi ht
  let t := node 1 (app v crown)
  have hr := (block_pre (g.pre_fork d)).read (March.empty d) (by
    rw [app_z_right];exact Spire.inner_ot c (b:=b) (x:=t) ho)
  rw [List.append_nil,app_z_right] at hr
  have hw := c.read hr (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho))))
  have hn : t ≠ z := by simp [t,node]
  have hu : app v crown ≠ z := fun h => (show crown ≠ z by decide) (app_eq_z h).2
  have hc : cof (app v crown) = .big z := by rw [cof_app _ (by decide)];rfl
  have hx (x : T) := c.big hn (cof_psi_pass hu hc (Hole.idx_pos 1)) x
  rw [← he] at hs ⊢
  refine c.f.diagonal s (c.pos hn) (hx z).1 hw he hl hs ho ?_
  intro M x ht hst hot
  have hq : A ++ liftBy (d+2) M = P ++ c.part (cell (add U M) d) := by
    simp [A,Spire.ctx,cell,next,add,sprig]
  have hf : fs t x = node 1 (app v (twig x)) := by
    rw [show t = psi (idx 1) (app v crown) z from rfl,fs_psi_pass hu hc (Hole.idx_pos 1),
      fs_app _ (by decide)];rfl
  rw [hq] at hst ⊢
  rw [(hx x).2,hf] at hot ⊢
  exact supply ht s hb hst hot

variable (h : Row S u)
include g h in
theorem fork_outer : Supports (panel 1 (attach S (fork U) 1)) (amount (app u (node 1 (app v crown)))) := by
  have hh : (Scope.root h.front).win (cell (fork U) 2) (node 1 (app v crown)) := by
    apply g.fork_diag
    intro M x ht P b s hb hs ho
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    have hv := (grow (D:=D) ht g).insert h
    have he : panel 1 (attach S (add U M) 1) = h.front.fixed ++ cell (add U M) 2 := by
      rw [panel,attach,← List.append_assoc];rfl
    have hi : Supports (h.front.fixed ++ cell (add U M) 2) (app (amount u) (node 1 (app v (twig x)))) := by
      rw [← he,amount,app_assoc]
      exact fun {_ _} s hb hs ho => hv.outer s hb hs ho
    exact hi s hb hs ho
  rw [panel,attach,← List.append_assoc,amount,← app_assoc]
  exact fun {_ _} s hb hs ho => hh s hb hs ho

include g h in
theorem fork_inner (a' : Tier d) (hl : amount (app u (node 1 (app v crown))) ≤ a'.bound) :
    Good a' (panel d (attach S (fork U) d)) (node 0 (amount (app u (node 1 (app v crown))))) := by
  rw [amount,← app_assoc] at hl ⊢
  have hu : amount u ≤ a'.bound := (le_app_self _ _).trans hl
  intro c hc
  let p := h.stem a' hu
  have hh : (p.scope c).win (cell (fork U) (d+1)) (node 1 (app v crown)) := by
    apply g.fork_diag
    intro M x ht
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    have hv := (grow (D:=D) ht g).insert h
    have hlo : amount (app u (node 1 (app v (twig x)))) ≤ a'.bound := by
      rw [amount,← app_assoc]
      exact ((app_lt_app_left_iff _).mpr
        (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,val_lt_Om1 (Tower.val ht)⟩))⟩))).le.trans hl
    have hw : c.win (panel d (attach S (add U M) d)) (node 0 (amount (app u (node 1 (app v (twig x)))))) :=
      hv.base a' hlo c hc
    simp only [Scope.win,Scope.part,Stem.scope,Stem.item,p,Row.stem,amount,panel,attach,cell,
      List.append_assoc,app_assoc] at hw ⊢
    exact fun {_ _} s hb hs ho => hw s hb hs ho
  simp only [Scope.win,Scope.part,Stem.scope,Stem.item,p,Row.stem,panel,attach,
    List.append_assoc,app_assoc] at hh ⊢
  exact fun {_ _} s hb hs ho => hh s hb hs ho


theorem fork_entry : Entry (fork U) (app v crown) := by
  have hs (d : Nat) : liftBy 1 (fork U d) = fork U (d+1) := by
    rw [fork,fork,← g.shift d]
    simp [lift_shift,TRIO.shiftr01]
  refine ⟨g.pre_fork,hs,?_⟩
  intro S u h
  refine ⟨fun d => (h.pre d).join (block_pre (g.pre_fork _)),?_,?_,
    fun a' hl => g.fork_inner h a' hl,g.fork_outer h⟩
  · intro d
    rw [attach,attach,← h.shift d,cell,cell,← hs (d+1)]
    simp [lift_shift,TRIO.shiftr01]
  rw [amount,← app_assoc]
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact h.high q hq
  rw [List.mem_singleton.mp hq];exact high_node _

#print axioms fork_entry
end Entry
end Ytosk.Inverse.Vault
