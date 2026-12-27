import Inverse.VaultFork

/-! # An insertion position under a column of index two -/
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

open Groups (lift_shift)
open Spire (Single Path)
set_option maxHeartbeats 3500000
namespace Entry
variable {V : Nat → Mat}

def under (c : Scope d) (hp : Prefix (d+1) L v) : Scope (d+1) where
  f := c.f
  left := c.left ++ (d,2,0)::L
  F := fun y => c.F (node 1 (app v y))
  loc := by
    intro P ha N hi he
    rw [← List.append_assoc c.f.fixed,← List.append_assoc P] at he ⊢
    exact Badge.Located.child (A:=P++(c.f.fixed++c.left)) (d:=d) (r:=1) (L:=L)
      (c.loc ha) hp.floor hi he
  read := by
    intro M y hm ho
    have hy := c.inner ho
    have hh := Deep.plain_cons (hp.read hm (isOT_arg hy)) (March.empty d) (r:=1)
      (c:=app v y) (sf_ot hy) (by rw [app_z_right];exact hy)
    rw [List.append_nil,app_z_right] at hh
    rw [List.append_assoc]
    exact c.read hh ho
  inner := fun ho => isOT_app_right (isOT_arg (c.inner ho))
  pos := fun _ => c.pos (by simp [node])
  omega := by
    intro y hn hc n
    have hco : cof (app v y) = .omega := by rw [cof_app _ hn,hc]
    have hs := Normal.omega_psi (idx 1) hco n
    rw [fs_app _ hn] at hs
    have hh := c.omega (by simp) hs.1 n
    rw [hs.2] at hh
    exact hh
  big := by
    intro y hn hc t
    have hne : app v y ≠ z := fun e => hn (app_eq_z e).2
    have hco : cof (app v y) = .big z := by rw [cof_app _ hn,hc]
    have hh := c.big (by simp) (cof_psi_pass hne hco (Hole.idx_pos 1)) t
    rw [fs_psi_pass hne hco (Hole.idx_pos 1),fs_app _ hn] at hh
    exact hh

def join (U V : Nat → Mat) (d : Nat) := U d ++ V d
def Insert (V : Nat → Mat) (x : T) := ∀ {S U u v}, Row S u → Entry U v →
    Row (attach S (join U V)) (around u v x)

/-- A position that admits insertion of all smaller rows already constructed. -/
def Open (c : Scope (d+1)) (x : T) :=
  ∀ {V y}, y ≤ x → Insert V y → c.win (V d) y

theorem Open.lower {c : Scope (d+1)} (h : Open c x) (hl : y ≤ x) : Open c y :=
  fun hy hi => h (hy.trans hl) hi

theorem Open.fill {c : Scope (d+1)} (h : Open c x) (ht : Tree M x) :
    c.win (liftBy (d+1) M) x := by
  apply h (V:=fun i => liftBy (i+1) M) le_rfl
  intro S U u v hs g
  let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
  exact g.add_tree (D:=D) ht hs

variable (g : Entry U v) (h : Row S u)

theorem outer_open (x : T) : Open (under (Scope.root h.front) (g.pre 2)) x := by
  intro V y _ hi
  have hh := hi h g
  have he : panel 1 (attach S (join U V) 1) = h.front.fixed ++ (cell U 2 ++ V 2) := by
    rw [panel,attach,← List.append_assoc];rfl
  have hw : Supports (h.front.fixed ++ (cell U 2 ++ V 2))
      (app (amount u) (node 1 (app v y))) := by
    rw [← he,amount,app_assoc]
    exact fun {_ _} s hb hs ho => hh.outer s hb hs ho
  exact fun {_ _} s hb hs ho => hw s hb hs ho

theorem inner_open (a' : Tier d) (hc : a'.mem c) (hu : amount u ≤ a'.bound)
    (hl : amount (around u v x) ≤ a'.bound) :
    Open (under ((h.stem a' hu).scope c) (g.pre (d+1))) x := by
  intro V y hy hi
  have hlo : amount (around u v y) ≤ a'.bound := by
    rcases hy.eq_or_lt with rfl|hy
    · exact hl
    exact ((app_lt_app_left_iff _).mpr (around_lt u v hy)).le.trans hl
  have hw : c.win (panel d (attach S (join U V) d)) (node 0 (amount (around u v y))) := (hi h g).base a' hlo c hc
  simp only [Scope.win,Scope.part,under,Stem.scope,Stem.item,Row.stem,amount,panel,attach,cell,
    around,join,List.cons_append,List.append_assoc,app_assoc] at hw ⊢
  exact fun {_ _} s hb hs ho => hw s hb hs ho

#print axioms inner_open
#print axioms outer_open
end Entry
end Ytosk.Inverse.Vault

