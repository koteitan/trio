import Inverse.WeakCopies

/-! # A depth-two child after a diagonal column -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

def summit (P : Mat) := diag P ++ [(2,0,0)]

theorem summit_std (hs : standard P) (hp : Fixed.Regular P) : standard (summit P) := by
  have ht : standard (diag P) := Epsilon.diag_std ⟨⟨P,hs⟩,hp.atomic⟩ hp.free
  apply Copies.grow hp.toLarge ⟨by decide,rfl,by simp;intros;omega⟩ ht
  rintro ⟨Q,he⟩
  apply hp.final
  rw [he,show Q ++ [(1,1,0)] = diag Q from rfl,diag_len,Nat.add_sub_cancel,lastcol]

#print axioms summit_std
end Ytosk.Inverse.Weak
