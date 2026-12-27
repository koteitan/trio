import Inverse.VaultInside

/-! # Diagonal iteration inside an arbitrary enclosing scope -/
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


variable {S : Nat → Mat}

structure Panel (W : Room) (S : Nat → Mat) (u : T) : Prop where
  row : Row S u
  holds : ∀ d, Holds W d (panel d (S d)) (node 0 (amount u))

theorem initialPanel : Panel W (fun _ => []) z := by
  refine ⟨zero,fun d => ?_⟩
  rw [panel,List.append_nil,amount,app_z_right]
  exact fixed_good

namespace Panel
open Row (panel_pre addLeaf leaf peak peak_lim blockM iter)
def bud (h : Panel W S u) : Bud W u :=
  ⟨S,h.row.shift,u,h.row.pre,⟨z,(app_z_right _).symm,.inl rfl⟩,h.holds⟩

def Stable (S : Nat → Mat) (u : T) := ∀ W : Room, (∀ {y}, Shallow (amount u) y → W.allows y) → Panel W S u

theorem run (h' : Stable S u) (ha : ∀ {y}, Shallow (amount u) y → W.allows y)
    (n : Nat) : Holds W d (blockM S d n) (iter u n) := by
  induction n generalizing W d with
  | zero =>
    intro c hc
    have he : c.win (liftBy d []) z := W.fill hc Normal.empty_tree
    rw [lift_nil] at he
    exact fun {_ _} s hb hs ho => he s hb hs ho
  | succ n ih =>
    have h := h' W ha
    rw [h.row.block_succ,iter,Function.iterate_succ_apply']
    intro c hc
    let W' := child W u h.row.high ha
    have hh : (h.bud.scope c).win (blockM S (d+1) n) (iter u n) :=
      ih (W:=W') (fun h => h) _ (Inside.mk h.bud hc)
    simp only [Scope.win,Scope.part,Bud.scope,Bud.item,bud,List.append_assoc] at hh
    rw [panel,List.append_assoc]
    exact fun {_ _} s hb hs ho => hh s hb hs ho

theorem next (h' : Stable S u) (ha : ∀ {y}, Shallow (amount u) y → W.allows y) :
    Panel W (addLeaf S) (app u (Om two)) := by
  have h := (h' W ha).row
  refine ⟨h.next,fun d => ?_⟩
  have hp := panel_pre ((h.pre d).join (leaf (d+1)))
  have he : amount (app u (Om two)) = peak u := (app_assoc _ _ _).symm
  rw [he] at hp ⊢
  intro c hc P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have hr : Roots D.1 (c.val b (node 0 (peak u))) := (c.data s hp hs ho).2.2
  have hd : D.1 = c.leftM P ++ panel d (S d) ++ [(d+1,2,0)] := by
    rw [List.append_assoc,panel,List.append_assoc]
    exact Spire.ctx _ _ _
  have hv := c.lim b (x:=node 0 (peak u)) (by simp [node]) (Row.peak_lim u 0).1
  apply close hp s hs
  refine Scheme.solved_seq (D:=D) (by rw [hd];simp) hr (hv 0).1 ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot (hv 0).1 (n+1)
  refine ⟨_,?_,hot,(Nested.increasing (hv 0).1 (Nat.lt_succ_self n)).le,hlt⟩
  rw [(hv _).2,(Row.peak_lim _ _).2] at hot ⊢
  rw [hd,h.expand_panel]
  have hh := (omega_ot (Spire.inner_ot c (b:=b) (x:=node 0 (peak u)) hr.ot) (Row.peak_lim u 0).1 (n+1)).2
  rw [(Row.peak_lim _ _).2] at hh
  exact (run h' ha (n+2)).known (W.lower hc hh.le) s hb hot

theorem stable_next (h : Stable S u) : Stable (addLeaf S) (app u (Om two)) := by
  intro W ha
  apply next h
  have hl : amount u ≤ amount (app u (Om two)) := by
    rw [amount,amount,← app_assoc]
    exact le_app_self _ _
  intro y hy
  apply ha
  rcases hy with h|⟨p,t,h,hp,he,ht⟩
  · exact .inl (h.trans hl)
  exact .inr ⟨p,t,h.trans hl,hp,he,ht⟩

theorem first : Stable (addLeaf (fun _ => [])) (app z (Om two)) :=
  stable_next (fun _ _ => initialPanel)

#print axioms first
end Panel
end Pocket
end Ytosk.Inverse.Vault
