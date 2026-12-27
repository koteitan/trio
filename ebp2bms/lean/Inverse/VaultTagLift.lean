import Inverse.VaultLast

/-! # Passing an arbitrary atomic payload through a list of 211 groups -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

variable {x : T}
open Groups (liftBy lift_length)

theorem child (ha : Atomic M) (hs : standard M) : Child (liftBy 2 M) 0 := by
  refine ⟨List.length_pos_iff.mp (by rw [lift_length];exact List.length_pos_iff.mpr ha.1),?_,?_⟩
  · have hh : col M 0 = (0,0,0) := Principal.head (⟨M,hs⟩ : trio.State)
    have h0 : 0 < M.length := List.length_pos_iff.mpr ha.1
    cases M with
    | nil => contradiction
    | cons c l =>
      change c = _ at hh
      subst c;rfl
  intro i hi hl
  rw [lift_length] at hl
  rw [Woods.lift_entry _ hl]
  have := ha.2 i hi hl
  omega

theorem insert (h : Placed 0 L) (ht : March.Data M x) (ha : Atomic M)
    (hs : standard (stem L ++ liftBy 2 M)) (ho : isOT (wrap L x) = true) :
    Atomic (stem L ++ liftBy 2 M) ∧ March.Data (stem L ++ liftBy 2 M) (wrap L x) := by
  let N := stem L ++ liftBy 2 M
  have hc := consistent hs.1 hs.2
  have f := frame h (child ha ht.std) hc
  have hh : Woods.Ground N (stem L) M 1 := by
    have hl : (stem L).length+M.length = N.length := by simp [N,lift_length]
    refine ⟨hl.le,?_,by simp [stem],ht.inv,fun h => (hl.not_lt h).elim⟩
    rw [hl,List.take_length,Groups.slice_shift]
    simp [N,lift_shift]
  have he := March.values hh ht hc
  rw [ha.roots_eq ht.std.1,List.map_singleton,List.map_singleton,Nat.add_zero] at he
  have hv : (valuation N).o (endAt L) = x := by
    have hne : x ≠ z := by intro hz;rw [hz] at he;contradiction
    cases x with
    | z => contradiction
    | psi a b c =>
      rw [summands,List.cons.injEq] at he
      have hz : c = z := by cases c <;> first | rfl | cases he.2
      subst c
      exact he.1
  have he' := f.eval h hs hc hv ho
  rw [Weak.atomic_root f.atom hs.1 hs.2] at he'
  rw [← he']
  exact ⟨f.atom,hs,Forest.atom hc f.atom hs.1 hs.2 (by rw [he'];exact ho)⟩

#print axioms insert
end Tags
end Ytosk.Inverse.Vault
