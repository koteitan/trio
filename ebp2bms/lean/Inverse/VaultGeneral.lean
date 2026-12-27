import Inverse.VaultWall

/-! # All Arbor arguments up to the outer bound -/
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

theorem normalized (h : Body g (idx 0) (d+1) R y) (hl : y ≤ Inlay.stop) :
    Good a' (block 0 d R) (node 0 y) := by
  induction y using WellFounded.induction wf_OT generalizing R with
  | h y ih =>
    intro c hf P b s hb hs ho
    have hy : isOT (node 0 y) = true :=
      Spire.inner_ot c (b:=b) (x:=node 0 y) ho
    have hi : Below a' g y := fun {_ v} hv hot hlt => ih v ⟨isOT_arg hot,isOT_arg hy,hlt⟩ hv (hlt.le.trans hl)
    have hp : Prefix d (block 0 d R) (node 0 y) := pre h
    let D : trio.State := ⟨_,hs⟩
    have hr : Roots D.1 (c.val b (node 0 y)) := (c.data s hp hs ho).2.2
    have hd : D.1 = c.leftM P ++ block 0 d R := Spire.ctx c P _
    have ht : standard (c.leftM P ++ block 0 d R) := hd ▸ D.2
    have he := h.focus (s:=0) (d:=d) ht
    cases he with
    | empty => exact single hf s hb hs ho
    | @branch k e A y h hk =>
      obtain rfl : k = 0 := by omega
      exact close hp s hs (branch (D:=D) hf s hb hr hi hl h hd)
    | active h => exact close hp s hs (active (D:=D) hf s hb hr hi h hd)
    | changing hc ht' hm hz =>
      exact close hp s hs (moving (D:=D) hf s hb hr hi hc ht' hm hz hd)
    | tip h => exact close hp s hs (tip (D:=D) hf s hb hr hi h hd)
    | repeating h => exact close hp s hs (repeat_seq (D:=D) hf s hb hr hi h hd)

    | wall h => exact close hp s hs (span_solved (D:=D) hf s hb hr hi (wall h) hd)
    | ridgeCase => exact close hp s hs (span_solved (D:=D) hf s hb hr hi (ridge _ _ _) hd)
    | tag hh hn =>
      have hw := band (d:=d) (hh.band hn)
      rw [load_eq] at hw
      exact close hp s hs (span_solved (D:=D) hf s hb hr hi hw hd)
    | @initial F y J Q h ht =>
      have hw : Span d g (F (d+1)) y := by
        refine ⟨h.cof,fun n => ?_⟩
        obtain ⟨hj,_,hm⟩ := h.next n
        exact ⟨J n,_,by omega,ht d n,hm d⟩
      exact close hp s hs (span_solved (D:=D) hf s hb hr hi hw hd)

#print axioms normalized
end Ytosk.Inverse.Vault

