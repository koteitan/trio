import Inverse.VaultUpper

/-! # The diagonal at Q 220 and its exact expansion indices -/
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

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def top : trio.State := ⟨Crown.Q ++ [(2,2,0)],Locate.accepts_iff.mp (by decide)⟩
def value := initial.val Inlay.arg (Om two)

theorem step_matrix (n : Nat) :
    expand top.1 n = Canopy.roof.1 ++ copies (fixed 1) 1 n := by
  simpa only [Row.blockM,panel,List.append_nil] using zero.expand_panel Canopy.roof.1 1 n

theorem closed_top : After.Closed Canopy.roof.1 top.1 (initial.arg Inlay.arg (Om two)) :=
  Upper.close_row zero.next top.2 (by decide)

theorem top_tree : Tree top.1 value := closed_top.seed.tree
theorem top_range : Low.Range Witness.highM.1 top.1 :=
  Canopy.full_range.trans closed_top.range

theorem step_eval (n : Nat) :
    evaluate (expand top.1 (n+1)) = fs value (natT n) := by
  have hl : fs value (natT n) = initial.val Inlay.arg (Row.iter z n) :=
    (zero.front_lim Inlay.arg n).2
  have ho := (omega_ot top_tree.data.2.2.ot (by decide) n).1
  have hs : standard (expand top.1 (n+1)) := (trio.step top _).2
  have he := zero.expand_panel Canopy.roof.1 1 (n+1)
  change expand top.1 (n+1) = _ at he
  rw [hl] at ho ⊢
  rw [he,zero.block_succ,← List.append_assoc] at hs ⊢
  exact ((zero.run first le_rfl n).known (c:=Scope.root initial)
    ⟨initial,start,le_rfl,rfl⟩ Canopy.large.toBase le_rfl ho hs).1.eval

theorem step_zero : evaluate (expand top.1 0) = Canopy.ceiling := by decide

theorem exact_indices (i n : Nat) :
    evaluate (expand top.1 i) = fs value (natT n) ↔ i = n+1 := by
  have hc : cof value = .omega := by decide
  cases i with
  | zero =>
    have hh : Canopy.ceiling < fs value (natT 0) := by decide
    rw [step_zero]
    exact iff_of_false (hh.trans_le ((Nested.increasing hc).monotone (Nat.zero_le n))).ne (by omega)
  | succ i =>
    rw [step_eval,Nat.succ.injEq]
    exact (Nested.increasing hc).injective.eq_iff

#print axioms top_tree
#print axioms top_range
#print axioms exact_indices
end Ytosk.Inverse.Vault
