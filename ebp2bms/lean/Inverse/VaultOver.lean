import Inverse.VaultSolid

/-! # The same placement condition below any number of paired nodes -/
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

open Groups (lift_shift)

namespace Pocket
variable {W : Room}
set_option maxHeartbeats 3500000


variable {S U : Nat → Mat} {F : T → T}
open Panel (Stable)
open Row (times panel_pre)


open Entry (under around join)
open Normal (small_app small_node)
variable {V : Nat → Mat}


def sub (h : Stable S u) (g : Solid U v) (c : Scope d) :=
  under ((h entrance (fun _ => trivial)).bud.scope c) (g.entry.pre (d+1))

inductive Over : {d : Nat} → Scope d → T → Prop
  | outer {d : Nat} {c : Scope d} {x : T} (h : Place c x) : Over c x
  | inner {S U : Nat → Mat} {u v x : T} {d : Nat} {c : Scope d}
    (h : Stable S u) (g : Solid U v) (hv : v < Lift.W) (W : Room)
    (ha : Admits W (around u v x)) (hc : W.mem c (node 0 (amount (around u v x)))) :
    Over (sub h g c) x

theorem Over.lower (h : Over c x) (hl : y ≤ x) : Over c y := by
  rcases hl.eq_or_lt with rfl|hl
  · exact h
  cases h with
  | outer h => exact .outer (h.lower hl.le)
  | @inner S U u v _ d c h g hv W ha hc =>
    have ht := Entry.around_lt u v hl
    exact .inner h g hv W (ha.lower ht.le) (W.lower hc
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr ht⟩)).le)

theorem under_win (h : Stable S u) (g : Solid U v)
    (hw : c.win (panel d (attach S V d)) (node 0 (amount (around u v x))))
    (he : V (d+1) = U (d+1) ++ M) : (sub h g c).win M x := by
  simp only [Scope.win,Scope.part,sub,under,Bud.scope,Bud.item,Panel.bud,amount,panel,attach,cell,
    he,around,List.cons_append,List.append_assoc,app_assoc] at hw ⊢
  exact fun {_ _} s hb hs ho => hw s hb hs ho

theorem Over.fill (h : Over c x) (ht : Tree M x) : c.win (liftBy d M) x := by
  cases h with
  | outer h => exact fun {_ _} s hb hs ho => entrance.fill h ht s hb hs ho
  | @inner S U u v _ i c h g hv W ha hc =>
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    exact fun {_ _} s hb hs ho => under_win (V:=Entry.fill U M) h g
      ((g.add_tree (D:=D) ht h W ha).holds i c hc) rfl s hb hs ho

def Universal (d : Nat) (M : Mat) (x : T) := ∀ c : Scope d, Over c x → c.win M x

theorem assemble (hp : ∀ i, Prefix (i+1) (V i) x)
    (hs : ∀ i, liftBy 1 (V i) = V (i+1))
    (hx : ∀ i, Universal (i+1) (V i) x) (g : Solid U v) (hv : v < Lift.W) :
    Solid (join U V) (app v x) := by
  have ge := create hp hs (fun i c h => hx i c (.outer h)) g.entry hv
  refine ⟨ge,?_⟩
  intro S u h W ha
  refine ⟨ge.insert h.row,?_⟩
  intro d c hc
  have hw : (sub h g c).win (V (d+1)) x := hx (d+1) _ (.inner h g hv W ha hc)
  simp only [Scope.win,Scope.part,sub,under,Bud.scope,Bud.item,Panel.bud,amount,panel,attach,cell,
    join,List.cons_append,List.append_assoc,app_assoc] at hw ⊢
  exact fun {_ _} s hb hs ho => hw s hb hs ho

theorem Over.copies (hp : ∀ i, Prefix i (V i) (node 0 y))
    (hs : ∀ i, liftBy 1 (V i) = V (i+1))
    (hx : ∀ i, Universal i (V i) (node 0 y))
    (n : Nat) : Universal d (many (V d) n) (mulT (node 0 y) n) := by
  have repeat' (i : Nat) {U v} (g : Solid U v) (hl : v < Lift.W) :
      ∃ H, Solid H (app v (mulT (node 0 y) n)) ∧ H i = U i ++ many (V (i+1)) n := by
    induction n generalizing U v with
    | zero => exact ⟨U,by rw [mulT,app_z_right];exact g,by simp [Normal.many]⟩
    | succ n ih =>
      have hk := assemble (V:=fun i => V (i+1)) (fun _ => hp _) (fun _ => hs _) (fun _ => hx _) g hl
      obtain ⟨W,hw,he⟩ := ih hk (small_app hl (small_node _ _))
      rw [mulT,← app_assoc]
      refine ⟨W,hw,?_⟩
      rw [he,join,Normal.many,Normal.many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp [List.append_assoc]


  intro c hc
  cases hc with
  | outer h =>
    exact fun {_ _} s hb ht ho => repeat_here hp hs (fun i c h => hx i c (.outer h)) n c h s hb ht ho
  | @inner S U u v _ i c h g hv W ha hc =>
    obtain ⟨H,hh,he⟩ := repeat' (i+1) g hv
    exact under_win (V:=H) h g ((hh.insert h W ha).holds i c hc) he

#print axioms Over.fill
#print axioms Over.copies
end Pocket
end Ytosk.Inverse.Vault
