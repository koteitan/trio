import Inverse.CrownCut

/-! # Normalized nodes containing arbitrary Arbor packets below a fixed outer argument -/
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
def Strong (f : Front) := Inlay.stop ≤ f.stop ∧ ∀ x, f.term x < Inlay.arg
theorem Strong.large {f : Front} (h : Strong f) : Crown.Large f :=
  ⟨(show Lift.W ≤ Inlay.stop by decide).trans h.1,h.2⟩
theorem start : Strong initial := ⟨le_rfl,Crown.initial_large.2⟩

theorem pre (h : Body g (idx r) (d+1) R y) : Prefix d (block r d R) (node r y) := by
  refine ⟨fun hi => Spire.node_floor h.floor r hi,?_⟩
  intro M x hm ho
  obtain ⟨u,hu,hv,he⟩ := h.raw (isOT_app_left ho)
  have hh := normalize r hv
  rw [he] at hh
  exact hu.cons hm hv hh ho

def LowHead (x : T) := x = z ∨ head x < Om (succ (idx 0))
theorem low_node (t : T) : LowHead (node 0 t) :=
  .inr (psi_lt_om_iff.mpr (lt_succ_self _))

theorem LowHead.append (h : LowHead x) (h' : LowHead y) : LowHead (app x y) := by
  cases x with
  | z => exact h'
  | psi => exact .inr (h.resolve_left (by simp))

def High (p : T) := ∀ q ∈ summands p, Om (succ (idx 0)) ≤ q

inductive Chain : (T → T) → T → T → Prop
  | root {x b : T} : x ≤ b → Chain id x b
  | child {F : T → T} {p w x b : T} : Chain F x b → p ≤ x → High p → LowHead w →
      Chain (fun t => F (node 0 (app (app p w) t))) p b

structure Tier (d : Nat) where
  mem : Scope d → Prop
  bound : T
  large : Inlay.stop ≤ bound
  strong : ∀ {c}, mem c → Strong c.f
  chain : ∀ {c}, mem c → Chain c.F bound c.f.stop
  fill : ∀ {c}, mem c → ∀ {M x}, Tree M x → c.win (liftBy d M) x
  grow : ∀ {L x}, Prefix d L x → LowHead x → (∀ c, mem c → c.win L x) →
    ∀ c, mem c → ∃ g, mem g ∧ ∀ {M y}, g.win M y → c.win (L++M) (app x y)

def firstAt (k : T) (hk : Inlay.stop ≤ k) : Tier 2 where
  bound := k
  large := hk
  mem c := ∃ f, Strong f ∧ k ≤ f.stop ∧ c = Scope.root f
  strong := by rintro _ ⟨_,hf,_,rfl⟩;exact hf
  chain := by rintro _ ⟨_,_,hl,rfl⟩;exact .root hl
  fill := by
    rintro _ ⟨f,_,_,rfl⟩ M x ht P b s hb hs ho
    exact f.close (D:=⟨_,hs⟩) s hb ht rfl ho
  grow := by
    rintro L x h _ hw _ ⟨f,hf,hl,rfl⟩
    let g : Front := {
      tailM := f.tailM ++ L
      stop := app f.stop x
      floor := fun hi => Canopy.floor_app f.floor h.floor hi
      reading := by
        intro M y hm ho
        rw [app_assoc] at ho ⊢
        rw [List.append_assoc]
        exact f.reading (h.read hm (isOT_app_right (isOT_arg ho))) ho
      base := by
        intro P b s hb hs ho
        exact hw _ ⟨f,hf,hl,rfl⟩ s hb hs ho }
    have hg : Strong g := by
      refine ⟨hf.1.trans (le_app_self _ _),?_⟩
      intro v
      change app (app f.stop x) v < _
      rw [app_assoc]
      exact hf.2 _
    refine ⟨Scope.root g,⟨g,hg,hl.trans (le_app_self _ _),rfl⟩,?_⟩
    intro M y hu
    simp only [Scope.win,Scope.root,Scope.part,Front.fixed,Front.term,g,List.nil_append,
      List.cons_append,id_eq,List.append_assoc,app_assoc] at hu ⊢
    exact fun {_ _} s hb hs ho => hu s hb hs ho

def first := firstAt Inlay.stop le_rfl

variable {c : Scope d} {a' : Tier d}
def Good (a' : Tier d) (M : Mat) (x : T) := ∀ c, a'.mem c → c.win M x

theorem Good.join (h : Prefix d L x) (hw : Good a' L x) (hl : LowHead x) (hv : Good a' M y) :
    Good a' (L++M) (app x y) := by
  intro c hc
  obtain ⟨e,he,hj⟩ := a'.grow h hl hw c hc
  exact fun {_ _} s hb hs ho => hj (hv e he) s hb hs ho

theorem Good.copies (h : Prefix d L (node 0 x)) (hw : Good a' L (node 0 x)) (n : Nat) :
    Good a' (many L n) (mulT (node 0 x) n) := by
  induction n with
  | zero =>
    intro c hc P b s hb hs ho
    have hu : c.win (liftBy d []) z := a'.fill hc Normal.empty_tree
    rw [lift_nil] at hu
    exact hu s hb hs ho
  | succ n ih =>
    have he : many L (n+1) = L ++ many L n := by
      rw [many,many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp
    rw [he,mulT]
    exact hw.join h (low_node _) ih

theorem Good.known (hw : Good a' M x) (hc : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (ho : isOT (c.val b x) = true) : Known P (c.leftM P ++ M) (c.val b x) := by
  rw [← Spire.ctx]
  intro hs
  have hh := hw c hc s hb hs ho
  exact ⟨hh.seed.tree,hh.range⟩

theorem close (hp : Prefix d M x) (s : After.Base P b) (hs : standard (P ++ c.part M))
    (hh : Scheme.Solved P (Known P) ⟨_,hs⟩ (c.val b x)) :
    After.Closed P (P ++ c.part M) (c.arg b x) := by
  let D : trio.State := ⟨_,hs⟩
  have hseed := c.seed s hp hh.1
  refine ⟨hseed,?_⟩
  intro B hc' hp' hu
  rcases (Criterion.lex_le (A:=B) (B:=D) hu).eq_or_lt with e'|e'
  · rw [Common.injective e']
    exact ⟨by unfold Certified;rw [hh.1.eval];exact hh.1,hseed.seed.argOT⟩
  obtain ⟨C,h₁,_,_,h',_⟩ := hh.2 B hc'.1 hp' e'
  exact (h' C.2).2 B hc' hp' (Criterion.not_lex h₁)


def Below (a' : Tier d) (g y : T) := ∀ {R v}, Body g (idx 0) (d+1) R v → isOT (node 0 v) = true →
  v < y → Good a' (block 0 d R) (node 0 v)

theorem single (hc : a'.mem c) : c.win [(d,1,0)] (Om one) := by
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
  exact a'.fill hc hm s hb hst hot


#print axioms first
#print axioms Good.copies
end Ytosk.Inverse.Vault

