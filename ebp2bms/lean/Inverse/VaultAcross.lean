import Inverse.VaultPlace

/-! # Moving normalized arguments to any depth, and adjoining any number of copies -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels
open Arbor
open Normal (block many omega_ot omega_psi small_app small_node)
variable {g : T}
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


def ValidAt (d : Nat) (M : Mat) (x : T) := ∀ c : Scope d, Place c x → c.win M x

theorem ValidAt.known (h : ValidAt d M x) (hc : Place c x) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (ho : isOT (c.val b x) = true) : Known P (c.leftM P ++ M) (c.val b x) := by
  rw [← Spire.ctx]
  intro hs
  have hh := h c hc s hb hs ho
  exact ⟨hh.seed.tree,hh.range⟩

theorem create (hV : ∀ i, Prefix (i+1) (V i) x)
    (sV : ∀ i, liftBy 1 (V i) = V (i+1)) (hx : ∀ i, ValidAt (i+1) (V i) x) (g : Entry U v) (hv : v < Lift.W) :
    Entry (join U V) (app v x) := by
  have hp (i : Nat) := (g.pre i).join (hV i)
  have hs (i : Nat) : liftBy 1 (join U V i) = join U V (i+1) := by
    rw [join,join,← g.shift i,← sV i]
    simp [lift_shift,TRIO.shiftr01]
  refine ⟨hp,hs,?_⟩
  intro S u h
  refine ⟨fun d => (h.pre d).join (Entry.block_pre (hp _)),?_,?_,?_,?_⟩
  · intro d
    rw [attach,attach,← h.shift d,cell,cell,← hs (d+1)]
    simp [lift_shift,TRIO.shiftr01]
  · rw [amount,← app_assoc]
    intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.high q hq
    rw [List.mem_singleton.mp hq];exact Entry.high_node _
  · intro d a' hl c hc
    have hu : amount u ≤ a'.bound := by
      rw [amount,← app_assoc] at hl
      exact (le_app_self _ _).trans hl
    have hw : (under ((h.stem a' hu).scope c) (g.pre (d+1))).win (V (d+1)) x := hx (d+1) _ (.inner h g hv a' hc hu hl)
    simp only [Scope.win,Scope.part,under,Stem.scope,Stem.item,Row.stem,amount,panel,attach,cell,
      join,List.cons_append,List.append_assoc,app_assoc] at hw ⊢
    exact fun {_ _} s hb hs ho => hw s hb hs ho
  have hw : (under (Scope.root h.front) (g.pre 2)).win (V 2) x := hx 2 _ (.outer h g hv)
  rw [panel,attach,← List.append_assoc,amount,← app_assoc]
  exact fun {_ _} s hb hs ho => hw s hb hs ho


theorem vary (h : Body g a d L y) :
    ∃ V : Nat → Mat, V d = L ∧ (∀ i, Body g a i (V i) y) ∧ ∀ i, liftBy 1 (V i) = V (i+1) := by
  let M := Deep.shift d 0 L
  refine ⟨fun i => liftBy i M,Deep.shift_back h.floor,fun i => (h.move 0).lift i,?_⟩
  intro i
  simp [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc]

theorem attach_here {c : Scope (d+1)} (hc : Place c x)
    (supply : ∀ {U v}, Entry U v → v < Lift.W →
      ∃ V, Entry V (app v x) ∧ V d = U d ++ M) : c.win M x := by
  cases hc with
  | @outer S U u v x h g hv =>
    obtain ⟨V,hV,he⟩ := supply g hv
    have hh := hV.insert h
    have eq : panel 1 (attach S V 1) = h.front.fixed ++ (cell U 2 ++ M) := by
      rw [panel,attach,← List.append_assoc,cell,show V (1+1) = U 2 ++ M from he];rfl
    have hw : Supports (h.front.fixed ++ (cell U 2 ++ M))
        (app (amount u) (node 1 (app v x))) := by
      rw [← eq,amount,app_assoc]
      exact fun {_ _} s hb hs ho => hh.outer s hb hs ho
    exact fun {_ _} s hb hs ho => hw s hb hs ho
  | @inner S U u v x i h g hv a' c hc hu hl =>
    obtain ⟨V,hV,he⟩ := supply g hv
    have hw : c.win (panel i (attach S V i)) (node 0 (amount (around u v x))) :=
      (hV.insert h).base a' hl c hc
    simp only [Scope.win,Scope.part,under,Stem.scope,Stem.item,Row.stem,amount,panel,attach,cell,
      he,around,List.cons_append,List.append_assoc,app_assoc] at hw ⊢
    exact fun {_ _} s hb hs ho => hw s hb hs ho

theorem repeat_here (hp : ∀ i, Prefix i (V i) (node 0 y))
    (hs : ∀ i, liftBy 1 (V i) = V (i+1)) (hx : ∀ i, ValidAt i (V i) (node 0 y))
    (n : Nat) : ValidAt d (many (V d) n) (mulT (node 0 y) n) := by
  intro c hc
  cases d with
  | zero => cases hc
  | succ i =>
    apply attach_here hc
    intro U v g hl
    clear hc
    induction n generalizing U v with
    | zero => exact ⟨U,by rw [mulT,app_z_right];exact g,by simp [Normal.many]⟩
    | succ n ih =>
      have hk := create (V:=fun i => V (i+1)) (fun _ => hp _) (fun _ => hs _) (fun _ => hx _) g hl
      obtain ⟨W,hw,he⟩ := ih hk (small_app hl (small_node _ _))
      rw [mulT,← app_assoc]
      refine ⟨W,hw,?_⟩
      rw [he,join,Normal.many,Normal.many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp [List.append_assoc]

#print axioms repeat_here
end Pocket
end Ytosk.Inverse.Vault

