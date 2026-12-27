import Inverse.CrownTail

/-! # Finite-index forests following the marker -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}

open Spire (Scope Stage Universal)
namespace Tail
variable (p : Tail)

def scope (f : Front) : Scope 3 where
  f := f
  left := limitM ++ p.left
  F := p.item
  loc := by
    intro P ha N hi he
    rw [← List.append_assoc P] at he ⊢
    exact Badge.Located.child (r:=0) (f.located ha) p.floor hi he
  read := by
    intro M x hm ho
    rw [List.append_assoc]
    exact p.read hm ho
  inner := fun ho => isOT_app_right (isOT_arg ho)
  pos := by simp [item,Low.part]
  omega := by
    intro y hn hc n
    have hco : cof (app (app Lift.W p.value) y) = .omega := by rw [cof_app _ hn,hc]
    have hs := omega_psi one hco n
    rw [fs_app _ hn] at hs
    exact hs
  big := by
    intro y hn hc u
    have hne : app (app Lift.W p.value) y ≠ z := fun e => hn (app_eq_z e).2
    have hco : cof (app (app Lift.W p.value) y) = .big z := by rw [cof_app _ hn,hc]
    refine ⟨cof_psi_pass hne hco (Hole.idx_pos 0),?_⟩
    have he := fs_psi_pass hne hco (Hole.idx_pos 0) (η:=u)
    rw [fs_app _ hn] at he
    exact he

end Tail

def stage : Stage 3 where
  mem c := ∃ (f : Front) (p : Tail), Large f ∧ c = p.scope f
  fill := by
    rintro _ ⟨f,p,hf,rfl⟩ M x ht
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    simp only [Scope.win,Scope.part,Tail.scope,List.append_assoc]
    exact fun {_ _} s hb hs ho => p.fill (D:=D) ht f hf s hb hs ho
  grow := by
    rintro L x h hw _ ⟨f,p,hf,rfl⟩
    let q : Tail := {
      left := p.left ++ L
      value := app p.value x
      pre := p.pre.join h
      base := by
        intro g hg
        have hh : (p.scope g).win L x := hw _ ⟨g,p,hg,rfl⟩
        simp only [Scope.win,Scope.part,Tail.scope,Tail.item,List.append_assoc,app_assoc] at hh
        exact fun {_ _} s hb hs ho => hh s hb hs ho }
    refine ⟨q.scope f,⟨f,q,hf,rfl⟩,?_⟩
    intro M y hm
    simp only [Scope.win,Scope.part,Tail.scope,Tail.item,q,List.append_assoc,app_assoc] at hm ⊢
    exact fun {_ _} s hb hs ho => hm s hb hs ho

theorem extend (h : Universal 3 M x) : Good (limitM ++ M) (Low.part (app Lift.W x)) := by
  intro f hf
  have hh : (start.scope f).win M x := h.win stage _ ⟨f,start,hf,rfl⟩
  simp only [Scope.win,Scope.part,Tail.scope,Tail.item,start,List.append_nil,app_z_right] at hh
  exact fun {_ _} s hb hs ho => hh s hb hs ho

#print axioms stage
#print axioms extend
end Ytosk.Inverse.Crown

