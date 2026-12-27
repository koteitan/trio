import Inverse.VaultBud

/-! # Stability under arbitrary changes of depth -/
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

open Groups (lift_shift)

namespace Pocket
variable {W : Room}
set_option maxHeartbeats 3500000


inductive Inside (W : Room) (u : T) : {d : Nat} → Scope d → T → Prop
  | mk {d : Nat} {c : Scope d} {x : T} (p : Bud W u) (h : W.mem c (p.item x)) :
    Inside W u (p.scope c) x

theorem Bud.less (p : Bud W u) (h : W.mem c (p.item x)) (hl : y ≤ x) :
    W.mem c (p.item y) := by
  rcases hl.eq_or_lt with rfl|hl
  · exact h
  exact W.lower h (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr hl⟩)).le

theorem Inside.lower (h : Inside W u c x) (hl : y ≤ x) : Inside W u c y := by
  cases h with
  | mk p h => exact .mk p (p.less h hl)

theorem Inside.fill (h : Inside W u c x) (ht : Tree M x) : c.win (liftBy d M) x := by
  cases h with
  | @mk d c x p hc =>
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    have hh : c.win (p.branch d D.1) (p.item x) := p.fill (D:=D) ht d c hc
    simp only [Scope.win,Scope.part,Bud.scope,Bud.branch,List.append_assoc] at hh ⊢
    exact fun {_ _} s hb hs ho => hh s hb hs ho

variable {V : Nat → Mat}
theorem Inside.copies (hp : ∀ i, Prefix i (V i) (node 0 y))
    (hs : ∀ i, liftBy 1 (V i) = V (i+1))
    (hx : ∀ i (c : Scope i), Inside W u c (node 0 y) → c.win (V i) (node 0 y))
    (n : Nat) (hc : Inside W u c (mulT (node 0 y) n)) :
    c.win (many (V d) n) (mulT (node 0 y) n) := by
  induction n generalizing d with
  | zero =>
    have hh : c.win (liftBy d []) z := hc.fill Normal.empty_tree
    rw [lift_nil] at hh
    exact fun {_ _} s hb hs ho => hh s hb hs ho
  | succ n ih =>
    cases hc with
    | @mk d c _ p hc =>
      let q : Bud W u := {
        left := fun i => p.left i ++ V (i+1)
        shift := by
          intro i
          rw [← p.shift i,← hs (i+1)]
          simp [lift_shift,TRIO.shiftr01]
        value := app p.value (node 0 y)
        pre := fun i => (p.pre i).join (hp _)
        low := by
          obtain ⟨w,he,hw⟩ := p.low
          exact ⟨app w (node 0 y),by rw [he,app_assoc],hw.append (low_node _)⟩
        base := by
          intro i g hg
          rw [← app_assoc] at hg
          have hh : (p.scope g).win (V (i+1)) (node 0 y) := hx _ _ (.mk p (c:=g) hg)
          simp only [Scope.win,Scope.part,Bud.scope,Bud.item,List.append_assoc,app_assoc] at hh ⊢
          exact fun {_ _} s hb hs ho => hh s hb hs ho }
      have hh : W.mem c (q.item (mulT (node 0 y) n)) := by
        simp only [Bud.item,q,mulT,app_assoc] at hc ⊢
        exact hc
      have hw : (q.scope c).win (many (V (d+1)) n) (mulT (node 0 y) n) := ih (.mk q hh)
      have he : many (V (d+1)) (n+1) = V (d+1) ++ many (V (d+1)) n := by
        rw [many,many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
        simp
      rw [he,mulT]
      simp only [Scope.win,Scope.part,Bud.scope,Bud.item,q,List.append_assoc,app_assoc] at hw ⊢
      exact fun {_ _} s hb hs ho => hw s hb hs ho

def child (W : Room) (u : T) (hh : High (amount u))
    (ha : ∀ {y}, Shallow (amount u) y → W.allows y) : Room where
  mem := Inside W u
  allows := Shallow (amount u)
  small := fun h => .inl (h.trans (le_app_self _ _))
  lower := Inside.lower
  fill := Inside.fill
  copies := fun {_ _} hp hs hx n {_} _ hc => Inside.copies hp hs hx n hc
  diagonal := by
    intro d c x a y t h hd b w
    cases h with
    | @mk d c _ p hc =>
      have hf := hd.append (app Inlay.stop p.value) hd.ne_z
      have hx : DiagAt a y t (p.item x) := .arg hf.ne_z hf.not_succ hf
      have he := W.diagonal hc hx b w
      rw [Bud.item,node,fsD_psi hf.ne_z hf.not_succ,fsD_app _ hd.ne_z] at he
      exact he
  seed := by
    intro d c y b w h hy hb hd ho
    cases h with
    | @mk d c _ p hc =>
      have hot := Spire.inner_ot c (x:=p.item (node 0 y)) (b:=b) ho
      obtain ⟨l,he,hl⟩ := p.low
      have hv : app Inlay.stop p.value = app (amount u) l := by rw [he,amount,app_assoc]
      have hn : app Inlay.stop p.value ≠ z := fun e => (by decide : Inlay.stop ≠ z) (app_eq_z e).1
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := lift_shallow hy (by rw [hv];exact le_app_self _ _) hn hot
        hd.cof hd.tail hd.ot hd.lower hd.bound
      have hs : Shallow (amount u) (app (app Inlay.stop p.value) (node 0 y)) :=
        .inr ⟨_,app l (node 0 y),le_rfl,hh,by rw [hv,app_assoc],(hl.append (low_node _)).resolve_left
          (fun e => (show node 0 y ≠ z by simp [node]) (app_eq_z e).2)⟩
      exact W.seed hc (ha hs) hb (w:=app (app Inlay.stop p.value) (node 0 w)) ⟨h₁,h₂,h₃,h₄,h₅⟩ ho

#print axioms child
end Pocket
end Ytosk.Inverse.Vault
