import Inverse.VaultEntry

/-! # Closing an arbitrary argument of 220 under a further column 310 -/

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

def next (U : Nat → Mat) (d : Nat) := U d ++ [(d+1,1,0)]

include g

theorem pre_next (d : Nat) : Prefix (d+1) (next U d) (app v (Om one)) := by
  have he : Prefix (d+1) [(d+1,1,0)] (Om one) := by
    refine ⟨fun hi => Spire.node_floor (March.empty _).shape.lower 0 hi,?_⟩
    intro M y hm ho
    exact Deep.plain_cons (March.empty _) hm (r:=0) (c:=z) (by decide) ho
  exact (g.pre d).join he

theorem diagonal (c : Scope d) (supply : ∀ {M x}, Tree M x →
    c.win (cell (fill U M) d) (node 1 (app v x))) :
    c.win (cell (next U) d) (node 1 (app v (Om one))) := by
  intro P b s hb hs ho
  let A := c.leftM P ++ cell U d
  have he : cap A (d+1) = P ++ c.part (cell (next U) d) := by
    rw [Spire.ctx,cap,List.append_assoc];rfl
  have hl : Badge.Located A (d+1) := by
    intro N hi ht
    exact Badge.Located.child (A:=c.leftM P) (d:=d) (r:=1) (c.loc s.seed.atomic) (g.pre d).floor hi ht
  let t := node 1 (app v (Om one))
  have hr := (block_pre (g.pre_next d)).read (March.empty d) (by
    rw [app_z_right];exact Spire.inner_ot c (b:=b) (x:=t) ho)
  rw [List.append_nil,app_z_right] at hr
  have hw := c.read hr (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho))))
  have hn : t ≠ z := by simp [t,node]
  have hu : app v (Om one) ≠ z := fun h => (show Om one ≠ z by decide) (app_eq_z h).2
  have hc : cof (app v (Om one)) = .big z := by rw [cof_app _ (by decide)];rfl
  have hx (x : T) := c.big hn (cof_psi_pass hu hc (Hole.idx_pos 1)) x
  rw [← he] at hs ⊢
  refine c.f.diagonal s (c.pos hn) (hx z).1 hw he hl hs ho ?_
  intro M x ht hst hot
  have hq : A ++ liftBy (d+1) M = P ++ c.part (cell (fill U M) d) := by
    rw [Spire.ctx,List.append_assoc];rfl
  have hf : fs t x = node 1 (app v x) := by
    rw [show t = psi (idx 1) (app v (Om one)) z from rfl,fs_psi_pass hu hc (Hole.idx_pos 1),
      fs_app _ (by decide)];rfl
  rw [hq] at hst ⊢
  rw [(hx x).2,hf] at hot ⊢
  exact supply ht s hb hst hot

variable (h : Row S u)
omit g in
theorem high_node (x : T) : Om (succ (idx 0)) ≤ node 1 x := by
  cases x with
  | z => exact le_rfl
  | psi => exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)).le

include g h in
theorem outer_diag : Supports (panel 1 (attach S (next U) 1)) (amount (app u (node 1 (app v (Om one))))) := by
  have hh : (Scope.root h.front).win (cell (next U) 2) (node 1 (app v (Om one))) := by
    apply g.diagonal
    intro M x ht P b s hb hs ho
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    have hv := g.add_tree (D:=D) ht h
    have he : panel 1 (attach S (fill U M) 1) = h.front.fixed ++ cell (fill U M) 2 := by
      rw [panel,attach,← List.append_assoc];rfl
    have hi : Supports (h.front.fixed ++ cell (fill U M) 2) (app (amount u) (node 1 (app v x))) := by
      rw [← he,amount,app_assoc]
      exact fun {_ _} s hb hs ho => hv.outer s hb hs ho
    exact hi s hb hs ho
  rw [panel,attach,← List.append_assoc,amount,← app_assoc]
  exact fun {_ _} s hb hs ho => hh s hb hs ho

include g h in
theorem inner_diag (a' : Tier d) (hl : amount (app u (node 1 (app v (Om one)))) ≤ a'.bound) :
    Good a' (panel d (attach S (next U) d)) (node 0 (amount (app u (node 1 (app v (Om one)))))) := by
  rw [amount,← app_assoc] at hl ⊢
  have hu : amount u ≤ a'.bound := (le_app_self _ _).trans hl
  intro c hc
  let p := h.stem a' hu
  have hh : (p.scope c).win (cell (next U) (d+1)) (node 1 (app v (Om one))) := by
    apply g.diagonal
    intro M x ht
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    have hv := g.add_tree (D:=D) ht h
    have hlo : amount (app u (node 1 (app v x))) ≤ a'.bound := by
      rw [amount,← app_assoc]
      exact ((app_lt_app_left_iff _).mpr
        (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr (val_lt_Om1 (Tower.val ht))⟩))).le.trans hl
    have hw : c.win (panel d (attach S (fill U M) d)) (node 0 (amount (app u (node 1 (app v x))))) :=
      hv.base a' hlo c hc
    simp only [Scope.win,Scope.part,Stem.scope,Stem.item,p,Row.stem,amount,panel,attach,cell,
      List.append_assoc,app_assoc] at hw ⊢
    exact fun {_ _} s hb hs ho => hw s hb hs ho
  simp only [Scope.win,Scope.part,Stem.scope,Stem.item,p,Row.stem,panel,attach,
    List.append_assoc,app_assoc] at hh ⊢
  exact fun {_ _} s hb hs ho => hh s hb hs ho


theorem extend : Entry (next U) (app v (Om one)) := by
  have hs (d : Nat) : liftBy 1 (next U d) = next U (d+1) := by
    rw [next,next,← g.shift d]
    simp [lift_shift,TRIO.shiftr01]
  refine ⟨g.pre_next,hs,?_⟩
  intro S u h
  refine ⟨fun d => (h.pre d).join (block_pre (g.pre_next _)),?_,?_,
    fun a' hl => g.inner_diag h a' hl,g.outer_diag h⟩
  · intro d
    rw [attach,attach,← h.shift d,cell,cell,← hs (d+1)]
    simp [lift_shift,TRIO.shiftr01]
  rw [amount,← app_assoc]
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact h.high q hq
  rw [List.mem_singleton.mp hq];exact high_node _

#print axioms extend
end Entry
end Ytosk.Inverse.Vault
