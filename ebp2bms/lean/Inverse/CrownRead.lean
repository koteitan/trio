import Inverse.SpireCut

/-! # Reading a forest with normalized internal nodes at arbitrary depth -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}

theorem run_read (h : Run a d L x b) :
    ∀ {M y}, Deep.Reading d M y → isOT (app x y) = true →
      Deep.Reading d (L++M) (app x y) := by
  induction h with
  | nil => exact fun ht _ => ht
  | @snoc a x b w u v r d L R M hp hg ht ho hf ih ih' =>
    have hh := ih' (Deep.ground ht _) ho
    have hn := normalize r ho
    rw [spArg_app,hg.read.2] at hn
    have hs := sp_fold v u hf.child
    rw [sp_eq_spArg] at hs
    rw [(psi.inj hs).2.1] at hn
    intro N y hm hy
    rw [app_assoc] at hy ⊢
    rw [List.append_assoc,List.cons_append]
    exact ih (Deep.plain_cons hh hm hn (isOT_app_right hy)) hy

theorem pre (h : Body (idx r) (d+1) R y) : Prefix d (block r d R) (node r y) := by
  obtain ⟨_,_,_,_,_,rfl,rfl,hr,ht,hv⟩ := h
  have hh := run_read hr (Deep.ground ht _) hv
  refine ⟨fun hi => Spire.node_floor hh.shape.lower r hi,?_⟩
  intro M x hm ho
  have he := normalize r hv
  rw [spArg_app,hr.read.2] at he
  have hy := sp_fold _ _ (isOT_app_left ho)
  rw [sp_eq_spArg] at hy
  rw [(psi.inj hy).2.1] at he
  exact Deep.plain_cons hh hm he ho

def Large (f : Front) := Lift.W ≤ f.stop ∧ ∀ x, f.term x < Inlay.arg

theorem initial_large : Large initial :=
  ⟨by decide,fun x => psi_lt_psi.mpr (.inr (.inl ⟨rfl,by decide⟩))⟩

def Good (M : Mat) (x : T) := ∀ f, Large f → Supports (f.fixed ++ M) (f.term x)

theorem Good.join (h : Prefix 2 L x) (hw : Good L x) (hv : Good M y) :
    Good (L++M) (app x y) := by
  intro f hf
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
      exact hw f hf s hb hs ho }
  have hg : Large g := by
    refine ⟨hf.1.trans (le_app_self _ _),?_⟩
    intro v
    change app (app f.stop x) v < _
    rw [app_assoc]
    exact hf.2 _
  have hu : Supports (g.fixed ++ M) (g.term y) := hv g hg
  simp only [Front.fixed,Front.term,g,List.cons_append,List.append_assoc,app_assoc] at hu ⊢
  exact fun {_ _} s hb hs ho => hu s hb hs ho

theorem Good.copies (h : Prefix 2 L x) (hw : Good L x) (n : Nat) :
    Good (many L n) (mulT x n) := by
  induction n with
  | zero =>
    intro f _ P b s hb hs ho
    exact Spire.first.empty (c:=Spire.Scope.root f) ⟨f,rfl⟩ s hb hs ho
  | succ n ih =>
    have he : many L (n+1) = L ++ many L n := by
      rw [many,many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp
    rw [he,mulT]
    exact hw.join h ih

#print axioms pre
#print axioms Good.copies
end Ytosk.Inverse.Crown

