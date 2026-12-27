import Inverse.VaultAcross

/-! # Closure properties needed to repeat a panel at the next depth -/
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


structure Room where
  mem : {d : Nat} → Scope d → T → Prop
  allows : T → Prop
  small : ∀ {y}, y ≤ Inlay.stop → allows y
  lower : ∀ {d} {c : Scope d} {x y}, mem c x → y ≤ x → mem c y
  fill : ∀ {d} {c : Scope d} {M x}, mem c x → Tree M x → c.win (liftBy d M) x
  copies : ∀ {V : Nat → Mat} {y}, (∀ i, Prefix i (V i) (node 0 y)) →
    (∀ i, liftBy 1 (V i) = V (i+1)) →
    (∀ i c, mem c (node 0 y) → Scope.win (d:=i) c (V i) (node 0 y)) →
    ∀ n {d} c, mem c (mulT (node 0 y) n) → Scope.win (d:=d) c (many (V d) n) (mulT (node 0 y) n)
  diagonal : ∀ {d} {c : Scope d} {x a y t}, mem c x → DiagAt a y t x → ∀ b w,
    DiagAt a y t (c.val b x) ∧ fsD (c.val b x) w = c.val b (fsD x w)
  seed : ∀ {d} {c : Scope d} {y b w}, mem c (node 0 y) → allows y → Inlay.arg ≤ b →
    Fall (idx 0) y w → isOT (c.val b (node 0 y)) = true →
    isOT (c.val b (node 0 w)) = true ∧ cof (c.arg b (node 0 y)) = .big z ∧
      SeedOK z (c.arg b (node 0 y)) z (c.val b (node 0 w))

def entrance : Room where
  mem := Place
  allows _ := True
  small _ := trivial
  lower := Place.lower
  fill := by
    intro d c M x h ht
    cases h with
    | outer h g hv => exact Entry.Open.fill (g.outer_open h _) ht
    | inner h g hv a' hc hu hl => exact Entry.Open.fill (g.inner_open h a' hc hu hl) ht
  copies := fun {_ _} hp hs hx n {_} _ hc => repeat_here hp hs hx n _ hc
  diagonal := Place.diagonal
  seed := fun hp _ => hp.seed

def Holds (W : Room) (d : Nat) (M : Mat) (x : T) := ∀ c : Scope d, W.mem c x → c.win M x
variable {W : Room}

theorem Holds.known (h : Holds W d M x) (hc : W.mem c x) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (ho : isOT (c.val b x) = true) : Known P (c.leftM P ++ M) (c.val b x) := by
  rw [← Spire.ctx]
  intro hs
  have hh := h c hc s hb hs ho
  exact ⟨hh.seed.tree,hh.range⟩

def Across (W : Room) (g y : T) := ∀ {d R}, Body g (idx 0) (d+1) R y →
  Holds W d (block 0 d R) (node 0 y)
def Below (W : Room) (g y : T) := ∀ {v}, isOT (node 0 v) = true → v < y → Across W g v

theorem Across.many (h : Across W g y) (hs : Body g (idx 0) (d+1) L y) (n : Nat) :
    Holds W d (Normal.many (block 0 d L) n) (mulT (node 0 y) n) := by
  obtain ⟨V,rfl,hV,sV⟩ := vary hs
  refine W.copies (V:=fun i => block 0 i (V (i+1))) (fun i => Vault.pre (hV _)) ?_
    (fun i => h (hV _)) n
  intro i
  dsimp only
  rw [← sV (i+1)]
  simp [block,lift_shift,TRIO.shiftr01]

theorem Room.single (W : Room) (hc : W.mem c (Om one)) : c.win [(d,1,0)] (Om one) := by
  intro P b s hb hs ho
  have hr : Deep.Reading d [(d,1,0)] (Om one) :=
    Deep.plain_cons (March.empty (d+1)) (March.empty d) (r:=0) (c:=z) (by decide) (by decide)
  have ht := c.read hr (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho))))
  let A := P ++ (c.f.fixed ++ c.left)
  have he : cap A d = P ++ c.part [(d,1,0)] := by simp [cap,A,Scope.part,List.append_assoc]
  have hn : Om one ≠ z := by decide
  have hu (u : T) := c.big hn (by decide) u
  rw [← he] at hs ⊢
  refine c.f.diagonal s (c.pos hn) (hu z).1 ht he (c.loc s.seed.atomic) hs ho ?_
  intro M x hm hst hot
  have hh : A ++ liftBy d M = P ++ c.part (liftBy d M) := by
    simp [A,Scope.part,List.append_assoc]
  rw [hh] at hst ⊢
  rw [(hu x).2] at hot ⊢
  exact W.fill (W.lower hc (val_lt_Om1 (Tower.val hm)).le) hm s hb hst hot

#print axioms entrance
#print axioms Across.many
end Pocket
end Ytosk.Inverse.Vault

