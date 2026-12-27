import Inverse.VaultStem

/-! # Iterating the same construction at the next depth -/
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

namespace Stem
variable (p : Stem a' u)

def scope (c : Scope d) : Scope (d+1) where
  f := c.f
  left := c.left ++ (fixed d ++ p.left)
  F := fun y => c.F (p.item y)
  loc := by
    intro P ha N hi he
    rw [← List.append_assoc c.f.fixed,← List.append_assoc P] at he ⊢
    exact Badge.Located.child (A:=P++(c.f.fixed++c.left)) (d:=d) (r:=0)
      (c.loc ha) p.floor hi he
  read := by
    intro M y hm ho
    rw [List.append_assoc,List.append_assoc]
    exact c.read (p.read hm (c.inner ho)) ho
  inner := fun ho => isOT_app_right (isOT_arg (c.inner ho))
  pos := fun _ => c.pos (by simp [item,node])
  omega := by
    intro y hn hc n
    have hco : cof (app (app Inlay.stop p.value) y) = .omega := by rw [cof_app _ hn,hc]
    have hs := Normal.omega_psi one hco n
    rw [fs_app _ hn] at hs
    have hh := c.omega (by simp) hs.1 n
    rw [hs.2] at hh
    exact hh
  big := by
    intro y hn hc u
    have hne : app (app Inlay.stop p.value) y ≠ z := fun e => hn (app_eq_z e).2
    have hco : cof (app (app Inlay.stop p.value) y) = .big z := by rw [cof_app _ hn,hc]
    have hb : cof (Low.part (app (app Inlay.stop p.value) y)) = .big z := by
      rw [Low.part,cof,if_neg hne,if_neg (by rw [not_succ_of_cof_big hco];decide),hco];rfl
    have hh := c.big (by simp [Low.part]) hb u
    have hf : fs (Low.part (app (app Inlay.stop p.value) y)) u = Low.part (app (app Inlay.stop p.value) (fs y u)) := by
      rw [Low.part,fs,if_neg hne,if_neg (by rw [not_succ_of_cof_big hco];decide),hco]
      simp only [show lt z one = true from rfl,if_true]
      rw [fs_app _ hn];rfl
    rw [hf] at hh
    exact hh

end Stem

def nextTier (a' : Tier d) (u : T) (hl : app Inlay.stop u ≤ a'.bound)
    (ht : High (app Inlay.stop u)) : Tier (d+1) where
  bound := app Inlay.stop u
  large := le_app_self _ _
  mem v := ∃ (c : Scope d) (p : Stem a' u), a'.mem c ∧ v = p.scope c
  strong := by rintro _ ⟨c,p,hc,rfl⟩;exact a'.strong hc
  chain := by
    rintro _ ⟨c,p,hc,rfl⟩
    obtain ⟨w,he,hw⟩ := p.low
    change Chain (fun t => c.F (node 0 (app (app Inlay.stop p.value) t))) _ _
    rw [he,← app_assoc]
    exact Chain.child (a'.chain hc) hl ht hw
  fill := by
    rintro _ ⟨c,p,hc,rfl⟩ M x ht
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    simp only [Scope.win,Scope.part,Stem.scope,List.append_assoc]
    exact fun {_ _} s hb hs ho => p.fill (D:=D) ht c hc s hb hs ho
  grow := by
    rintro L x h hl hw _ ⟨c,p,hc,rfl⟩
    let q : Stem a' u := {
      left := p.left ++ L
      value := app p.value x
      pre := p.pre.join h
      low := by
        obtain ⟨w,he,hw⟩ := p.low
        exact ⟨app w x,by rw [he,app_assoc],hw.append hl⟩
      base := by
        intro g hg
        have hh : (p.scope g).win L x := hw _ ⟨g,p,hg,rfl⟩
        simp only [Scope.win,Scope.part,Stem.scope,Stem.item,List.append_assoc,app_assoc] at hh
        exact fun {_ _} s hb hs ho => hh s hb hs ho }
    refine ⟨q.scope c,⟨c,q,hc,rfl⟩,?_⟩
    intro M y hm
    simp only [Scope.win,Scope.part,Stem.scope,Stem.item,q,List.append_assoc,app_assoc] at hm ⊢
    exact fun {_ _} s hb hs ho => hm s hb hs ho

#print axioms nextTier
end Ytosk.Inverse.Vault
