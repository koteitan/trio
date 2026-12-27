import Inverse.VaultOpen

/-! # Moving a single tree between depths and inserting copies -/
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

theorem vary (hw : Word d M x) :
    ∃ V : Nat → Mat, V d = M ∧ (∀ i, Word i (V i) x) ∧ ∀ i, liftBy 1 (V i) = V (i+1) := by
  induction hw with
  | @ground d M x ht =>
    refine ⟨fun i => liftBy i M,rfl,fun _ => .ground ht,?_⟩
    intro i
    simp [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc]
  | @cons r d L R x y _ _ ih ig =>
    obtain ⟨V,hV,hv,sv⟩ := ih
    obtain ⟨W,hW,hw,sw⟩ := ig
    refine ⟨fun i => (i,r+1,0)::(V (i+1) ++ W i),by dsimp only;rw [hV,hW],fun i => .cons (hv _) (hw _),?_⟩
    intro i
    dsimp only
    rw [← sv (i+1),← sw i]
    simp [lift_shift,TRIO.shiftr01]

def Works (d : Nat) (M : Mat) (x : T) := ∀ c : Scope (d+1), Open c x → c.win M x
def All (x : T) := ∀ {d M}, Spire.Single (d+1) M x → Works d M x
def Smaller (x : T) := ∀ {y}, isOT y = true → y < x → All y

theorem create (hV : ∀ i, Prefix (i+1) (V i) x)
    (sV : ∀ i, liftBy 1 (V i) = V (i+1)) (hx : ∀ i, Works i (V i) x) (g : Entry U v) :
    Entry (join U V) (app v x) := by
  have hp (i : Nat) := (g.pre i).join (hV i)
  have hs (i : Nat) : liftBy 1 (join U V i) = join U V (i+1) := by
    rw [join,join,← g.shift i,← sV i]
    simp [lift_shift,TRIO.shiftr01]
  refine ⟨hp,hs,?_⟩
  intro S u h
  refine ⟨fun d => (h.pre d).join (block_pre (hp _)),?_,?_,?_,?_⟩
  · intro d
    rw [attach,attach,← h.shift d,cell,cell,← hs (d+1)]
    simp [lift_shift,TRIO.shiftr01]
  · rw [amount,← app_assoc]
    intro q hq
    rw [summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.high q hq
    rw [List.mem_singleton.mp hq];exact high_node _
  · intro d a' hl c hc
    have hu : amount u ≤ a'.bound := by
      rw [amount,← app_assoc] at hl
      exact (le_app_self _ _).trans hl
    have hw : (under ((h.stem a' hu).scope c) (g.pre (d+1))).win (V (d+1)) x := hx (d+1) _ (g.inner_open h a' hc hu hl)
    simp only [Scope.win,Scope.part,under,Stem.scope,Stem.item,Row.stem,amount,panel,attach,cell,
      join,List.cons_append,List.append_assoc,app_assoc] at hw ⊢
    exact fun {_ _} s hb hs ho => hw s hb hs ho
  have hw : (under (Scope.root h.front) (g.pre 2)).win (V 2) x := hx 2 _ (g.outer_open h x)
  rw [panel,attach,← List.append_assoc,amount,← app_assoc]
  exact fun {_ _} s hb hs ho => hw s hb hs ho

theorem insert_all (hV : ∀ i, Spire.Single (i+1) (V i) x)
    (sV : ∀ i, liftBy 1 (V i) = V (i+1)) (hx : All x) (g : Entry U v) :
    Entry (join U V) (app v x) := by
  exact create (fun i => (hV i).pre) sV (fun i => hx (hV i)) g

theorem family (hs : Spire.Single (d+1) M x) :
    ∃ V : Nat → Mat, V d = M ∧ (∀ i, Spire.Single (i+1) (V i) x) ∧ ∀ i, liftBy 1 (V i) = V (i+1) := by
  cases hs with
  | mk hw =>
    obtain ⟨W,he,hw',hs'⟩ := vary hw
    refine ⟨fun i => (i+1,1,0)::W (i+2),by dsimp only;rw [he],fun i => .mk (hw' _),?_⟩
    intro i
    dsimp only
    rw [← hs' (i+2)]
    simp [lift_shift,TRIO.shiftr01]

theorem many_works (hs : Spire.Single (d+1) M x) (hx : All x) (n : Nat) :
    Works d (many M n) (mulT x n) := by
  obtain ⟨V,rfl,hV,sV⟩ := family hs
  intro c hc
  apply hc (V:=fun i => many (V i) n) le_rfl
  intro S U u v h g
  exact (repeat_add (V:=V) (x:=x) (fun g => insert_all hV sV hx g) g n).insert h

#print axioms many_works
end Entry
end Ytosk.Inverse.Vault

