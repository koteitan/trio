import Inverse.VaultUpper

/-! # Checking a sequence of expansions under a variable prefix -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
variable {P A M N : Mat} {d r t j n : Nat}
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def advance (M : Mat) (n j : Nat) : Option Mat :=
  if n = 0 then
    match M.reverse with
    | [] => none
    | (d,_,_)::L => some (L.reverse ++ [(d-j,0,0)])
  else if 2 ≤ M.length ∧ (par M (TRIO.srow M (M.length-1)) (M.length-1)).isSome then
    some ((expand M n).take j)
  else none

theorem advance_std (h : standard (graft P M)) (he : advance M n j = some N) :
    standard (graft P N) := by
  unfold advance at he
  split at he
  · cases hm : M.reverse with
    | nil => simp [hm] at he
    | cons c L =>
      obtain ⟨d,r,t⟩ := c
      simp only [hm,Option.some.injEq] at he
      subst N
      have hh : M = L.reverse ++ [(d,r,t)] := by
        simpa using congrArg List.reverse hm
      rw [hh] at h
      simp only [graft,List.map_append,List.map_singleton,← List.append_assoc] at h ⊢
      exact Index.LinkFirst.down (Nat.succ_pos _) (Nat.succ_le_succ (Nat.sub_le d j)) h
  split at he
  · rename_i hgood
    obtain ⟨hl,hp⟩ := hgood
    have hx : Third.Moves M := ⟨hl,Option.isSome_iff_exists.mp hp⟩
    cases he
    have ht : standard (expand (graft P M) n) := ⟨.exp _ h.1,expand_ne_SRO h.1 _⟩
    rw [hx.graft_step.2] at ht
    have hh := Sibling.take (i:=P.length+j) ht
    simpa [graft,List.take_append,List.map_take,List.take_of_length_le (Nat.le_add_right P.length j)] using hh
  contradiction

def follow : Mat → List (Nat × Nat) → Option Mat
  | M, [] => some M
  | M, (n,j)::L => (advance M n j).bind (fun N => follow N L)

theorem follow_std {L} (h : standard (graft P M)) (he : follow M L = some N) :
    standard (graft P N) := by
  induction L generalizing M with
  | nil => cases he;exact h
  | cons c L ih =>
    obtain ⟨n,j⟩ := c
    rw [follow] at he
    cases hx : advance M n j with
    | none => simp [hx] at he
    | some A =>
      rw [hx] at he
      exact ih (advance_std h hx) he

def firstPath : List (Nat × Nat) := [(2, 4), (2, 4), (2, 4), (2, 4), (0, 0), (2, 4), (2, 4)]
def secondPath : List (Nat × Nat) := [(2, 7), (2, 7), (2, 7), (0, 0), (3, 8), (0, 0), (2, 8), (2, 8), (0, 0), (0, 1), (2, 8), (2, 9), (2, 9), (2, 9), (2, 10), (2, 10), (2, 10), (0, 0), (2, 10), (0, 0)]

def headM : Mat := [(1,1,0),(2,2,1),(3,2,1)]
def baseM : Mat := [(1,1,0),(2,2,1),(3,2,0)]
def payload : Mat := [(3,0,0),(4,1,1),(5,1,1)]
def suffix := panel 1 (Row.lastM 1)

theorem first_leg (h : standard (P ++ headM)) :
    standard (P ++ baseM ++ [(3,1,0)]) := by
  rw [List.append_assoc]
  exact follow_std (M:=[(0,1,0),(1,2,1),(2,2,1)]) (N:=[(0,1,0),(1,2,1),(2,2,0),(2,1,0)])
    (P:=P) (L:=firstPath) h (by decide)

theorem second_leg (h : standard (P ++ baseM ++ payload)) : standard (P ++ suffix) := by
  rw [List.append_assoc] at h
  exact follow_std (M:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,1)])
    (N:=[(0,1,0),(1,2,1),(2,2,0),(2,0,0),(3,1,1),(4,1,0),(4,1,0),(1,2,0),(2,1,0),(2,0,0)])
    (P:=P) (L:=secondPath) h (by decide)

#print axioms first_leg
#print axioms second_leg
end Ytosk.Inverse.Vault.Replay
