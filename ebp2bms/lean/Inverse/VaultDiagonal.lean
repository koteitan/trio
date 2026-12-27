import Inverse.VaultPayload
import Inverse.VaultEntryDiag

/-! # The diagonal at 220 310 is itself a repeatable row -/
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

variable {S : Nat → Mat}
namespace Row
variable (h : Row S u)

def pair (d : Nat) : Mat := [(d,2,0),(d+1,1,0)]
def tip := node 1 (Om one)
def diagM (S : Nat → Mat) (d : Nat) := S d ++ pair (d+1)

theorem diag (h : Row S u) : Row (diagM S) (app u tip) :=
  Entry.empty.extend.insert h

theorem many_diag (h : Row S u) (n : Nat) :
    Row (times S (fun d => pair (d+1)) n) (app u (mulT tip n)) :=
  h.iterateRows (fun g => g.diag) n

#print axioms many_diag
end Row
end Ytosk.Inverse.Vault
